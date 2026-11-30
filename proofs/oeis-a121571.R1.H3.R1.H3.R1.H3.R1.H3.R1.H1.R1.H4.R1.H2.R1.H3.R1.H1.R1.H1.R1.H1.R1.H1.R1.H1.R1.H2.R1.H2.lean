import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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

private def localWeights : List ℕ := [1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]

namespace R87RankSplit
open FourthQuotientCount

private def mergeRows (x y : List ℕ) : List ℕ :=
  (List.range 7).map (fun k => lookup x k ||| lookup y k)

private def keepRow (xs : List ℕ) (k : ℕ) : List ℕ :=
  (List.range 7).map (fun j => if j = k then lookup xs k else 0)

private def ref (cap : ℕ) (seed : List ℕ) : List ℕ → List ℕ
  | [] => seed
  | w::ws => FourthQuotientCount.advance 6 cap w (ref cap seed ws)

private theorem ref_append (cap : ℕ) (seed xs ys : List ℕ) :
    ref cap seed (xs++ys) = ref cap (ref cap seed ys) xs := by
  induction xs with
  | nil => rfl
  | cons w ws ih => simp only [List.cons_append,ref,ih]

private theorem ref_limited (cap : ℕ) (ws : List ℕ) :
    ref cap [1] ws = FourthPaged.limited 6 cap ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [ref,FourthPaged.limited,ih]

private theorem advanced (cap w : ℕ) (rows : List ℕ) (k : ℕ) (hk : k≤6) :
    lookup (FourthQuotientCount.advance 6 cap w rows) k =
      FourthQuotientCount.newCell cap w rows k := by
  simp [FourthQuotientCount.advance,lookup,List.getElem?_range (show k<7 by omega)]

private theorem merged (x y : List ℕ) (k : ℕ) (hk : k≤6) :
    lookup (mergeRows x y) k = (lookup x k ||| lookup y k) := by
  simp [mergeRows,lookup,List.getElem?_range (show k<7 by omega)]

private theorem kept (rows : List ℕ) (k j : ℕ) (hj : j≤6) :
    lookup (keepRow rows k) j = if j=k then lookup rows k else 0 := by
  simp [keepRow,lookup,List.getElem?_range (show j<7 by omega)]

private theorem ref_congr (cap : ℕ) (left right ws : List ℕ)
    (same : ∀ k≤6, lookup left k = lookup right k) :
    ∀ k≤6, lookup (ref cap left ws) k = lookup (ref cap right ws) k := by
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
    ∀ k≤6, ∀ q≤cap,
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
    (mergeRows (keepRow rows 3) (mergeRows (keepRow rows 4) (mergeRows (keepRow rows 5) (keepRow rows 6))))))

private theorem projected_eq (rows : List ℕ) (k : ℕ) (hk : k≤6) :
    lookup (projected rows) k = lookup rows k := by
  unfold projected
  simp only [merged _ _ _ hk,kept _ _ _ hk]
  interval_cases k <;> simp

private def branch (cap k : ℕ) (lo hi : List ℕ) (q : ℕ) : Bool :=
  (lookup (ref cap (keepRow (ref cap [1] lo) k) hi) 6).testBit q

private theorem split (cap : ℕ) (lo hi : List ℕ) (q : ℕ) (bound : q≤cap) :
    (lookup (ref cap [1] (hi++lo)) 6).testBit q =
      (branch cap 0 lo hi q || branch cap 1 lo hi q || branch cap 2 lo hi q ||
        branch cap 3 lo hi q || branch cap 4 lo hi q || branch cap 5 lo hi q || branch cap 6 lo hi q) := by
  rw [ref_append]
  have agree := ref_congr cap (projected (ref cap [1] lo)) (ref cap [1] lo) hi
    (projected_eq _) 6 (by decide)
  rw [← agree]
  simp only [projected,ref_merge _ _ _ _ 6 (by decide) q bound,branch] <;> ac_rfl

end R87RankSplit
namespace HighBand
open Finset FourthWindow FourthWindowCheckpoint FourthQuotientCount
open FourthExchange FourthExchange.Numeric

private abbrev rank : ℕ := 4
private abbrev ceiling : ℕ := 755499007

private def clip (win : Window) (lo hi : ℕ) : Window :=
  let start := max lo win.offset
  ⟨start,FourthWindow.trim (win.bits >>> (start-win.offset)) (hi-start)⟩

private theorem clip_bit (win : Window) {lo hi q : ℕ} (inside : lo≤q) (under : q<hi) :
    (expanded (clip win lo hi)).testBit q = (expanded win).testBit q := by
  by_cases here : win.offset≤q
  · have reach : max lo win.offset≤q := max_le inside here
    have small : q-max lo win.offset < hi-max lo win.offset := by omega
    simp only [clip,expanded,Nat.testBit_shiftLeft,decide_eq_true reach,decide_eq_true here,
      Bool.true_and,FourthWindow.trim_bit _ _ _ small,Nat.testBit_shiftRight]
    rw [show (max lo win.offset-win.offset)+(q-max lo win.offset)=q-win.offset by omega]
  · have outside : ¬ max lo win.offset≤q := by omega
    simp [clip,expanded,Nat.testBit_shiftLeft,here,outside]

structure Step where
  weight : ℕ
  lo : List ℕ
  hi : List ℕ

private def next (s : Saved) (t : Step) : ℕ → Window
  | 0 => clip (row (unpack s) 0) (limit t.lo 0) (limit t.hi 0)
  | i+1 =>
    union (clip (row (unpack s) (i+1)) (limit t.lo (i+1)) (limit t.hi (i+1)))
      (clip (shift (row (unpack s) i) t.weight) (limit t.lo (i+1)) (limit t.hi (i+1)))

private def runOne (s : Saved) (t : Step) : Saved :=
  forceWindows ((List.range (rank+1)).map (next s t)) [] pack

def run : Saved → List Step → Saved
  | s, [] => s
  | s, t::ts => run (runOne s t) ts

private theorem at_row (s : Saved) (t : Step) (k : ℕ) (hk : k≤rank) :
    row (unpack (runOne s t)) k = next s t k := by
  unfold runOne
  rw [forceWindows_eq]
  simp only [List.reverse_nil,List.nil_append,unpack_pack,row,List.getElem?_map,
    List.getElem?_range (show k<(rank+1) by omega),Option.map_some,Option.getD_some]

private def fitsOne (lo hi : List ℕ) (t : Step) : Bool :=
  (List.range (rank+1)).all fun i => decide (
    (limit t.lo i < limit t.hi i → limit lo i ≤ limit t.lo i ∧ limit t.hi i ≤ limit hi i) ∧
    (i<rank → limit t.lo (i+1) < limit t.hi (i+1) → t.weight < limit t.hi (i+1) →
      limit lo i ≤ limit t.lo (i+1)-t.weight ∧ limit t.hi (i+1)-t.weight ≤ limit hi i))

def fits (lo hi : List ℕ) : List Step → Bool
  | [] => true
  | t::ts => fitsOne lo hi t && fits t.lo t.hi ts

private def weights : List Step → List ℕ
  | [] => []
  | t::ts => weights ts ++ [t.weight]

private def lastLo (lo : List ℕ) : List Step → List ℕ
  | [] => lo
  | t::ts => lastLo t.lo ts

private def lastHi (hi : List ℕ) : List Step → List ℕ
  | [] => hi
  | t::ts => lastHi t.hi ts

private def around (load : ℕ → Window) (t : Step) : ℕ → Window
  | 0 => clip (load 0) (limit t.lo 0) (limit t.hi 0)
  | i+1 =>
    union (clip (load (i+1)) (limit t.lo (i+1)) (limit t.hi (i+1)))
      (clip (shift (load i) t.weight) (limit t.lo (i+1)) (limit t.hi (i+1)))

private def rankAfter (s : Saved) : List Step → ℕ → Window
  | [], k => row (unpack s) k
  | t::ts, k => around (fun i => rankAfter s ts i) t k

private theorem rank_append (s : Saved) (ts : List Step) (t : Step) (k : ℕ) (hk : k≤rank) :
    rankAfter s (ts++[t]) k = rankAfter (runOne s t) ts k := by
  induction ts generalizing k with
  | nil =>
    simp only [List.nil_append, rankAfter, at_row _ _ _ hk] <;> cases k <;> rfl
  | cons head rest ih =>
    cases k with
    | zero => simp only [List.cons_append, rankAfter, around, ih 0 hk]
    | succ k =>
      have prev : k≤rank := by omega
      simp only [List.cons_append, rankAfter, around, ih (k+1) hk, ih k prev]

private theorem rank_match (s : Saved) (ts : List Step) (k : ℕ) (hk : k≤rank) :
    rankAfter s ts.reverse k = row (unpack (run s ts)) k := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    rw [List.reverse_cons, rank_append s ts.reverse t k hk, run]
    exact ih (runOne s t)

private def rankPair (w : Window) : ℕ × ℕ := (w.offset, w.bits)

private theorem unpack_pair (w : Window) : (⟨(rankPair w).1,(rankPair w).2⟩ : Window) = w := by
  cases w
  rfl



private theorem reference_step (w : ℕ) (rows : List ℕ) (k : ℕ) (h : k ≤ rank) :
    lookup (FourthQuotientCount.advance rank ceiling w rows) k =
      FourthQuotientCount.newCell ceiling w rows k := by
  simp [FourthQuotientCount.advance, lookup, List.getElem?_range (show k < rank+1 by omega)]

def Exact (ref lo hi : List ℕ) (s : Saved) : Prop :=
  ∀ k ≤ rank, ∀ q, q ≤ ceiling → limit lo k ≤ q → q < limit hi k →
    (expanded (row (unpack s) k)).testBit q = (lookup ref k).testBit q

private theorem one (ref lo hi : List ℕ) (s : Saved) (t : Step)
    (legal : fitsOne lo hi t = true) (old : Exact ref lo hi s) :
    Exact (FourthQuotientCount.advance rank ceiling t.weight ref) t.lo t.hi (runOne s t) := by
  intro k hk q bound lower upper
  have need (i : ℕ) (hi : i ≤ rank) :=
    of_decide_eq_true (List.all_eq_true.mp legal i (List.mem_range.mpr (by omega)))
  have current := (need k hk).1 (lt_of_le_of_lt lower upper)
  have same := old k hk q bound (current.1.trans lower) (lt_of_lt_of_le upper current.2)
  rw [at_row _ _ _ hk, reference_step _ _ _ hk]
  cases k with
  | zero =>
    rw [next, FourthQuotientCount.newCell, clip_bit _ lower upper, same]
  | succ k =>
    rw [next, expand_union, Nat.testBit_lor, clip_bit _ lower upper, clip_bit _ lower upper,
      same, expand_shift, Nat.testBit_shiftLeft]
    by_cases reachable : t.weight ≤ q
    · have prev := (need k (by omega)).2 (by omega) (lt_of_le_of_lt lower upper) (by omega)
      have pred : limit lo k ≤ q-t.weight := le_trans prev.1 (Nat.sub_le_sub_right lower _)
      have nextBound : q-t.weight < limit hi k := by omega
      have prevBit := old k (by omega) (q-t.weight) (by omega) pred nextBound
      simp only [FourthQuotientCount.newCell, if_pos (show t.weight ≤ ceiling by omega),
        Nat.testBit_lor, Nat.testBit_shiftLeft, decide_eq_true reachable, Bool.true_and,
        FourthQuotientCount.trim_bit _ _ _ (show q-t.weight ≤ ceiling-t.weight by omega), prevBit]
    · by_cases small : t.weight ≤ ceiling
      · simp [FourthQuotientCount.newCell, small, Nat.testBit_shiftLeft, reachable]
      · simp [FourthQuotientCount.newCell, small, reachable]

def referenceRun (base : List ℕ) : List ℕ → List ℕ
  | [] => base
  | w::ws => FourthQuotientCount.advance rank ceiling w (referenceRun base ws)

theorem reference_agrees (cost : ℕ → ℕ) (base ids : List ℕ) :
    referenceRun base (ids.map cost) = Balanced.runRows cost rank ceiling base ids := by
  induction ids with
  | nil => rfl
  | cons i rest ih =>
    rw [List.map_cons, referenceRun, Balanced.runRows, strictRows_eq, ih]

theorem run_exact (steps : List Step) (base ws lo hi : List ℕ) (s : Saved)
    (legal : fits lo hi steps = true) (old : Exact (referenceRun base ws) lo hi s) :
    Exact (referenceRun base (weights steps ++ ws)) (lastLo lo steps) (lastHi hi steps) (run s steps) := by
  induction steps generalizing ws lo hi s with
  | nil => simpa only [weights, List.nil_append, lastLo, lastHi, run] using old
  | cons t ts ih =>
    have both := Bool.and_eq_true_iff.mp legal
    have updated := one _ lo hi s t both.1 old
    simpa only [weights, List.append_assoc, List.singleton_append, lastLo, lastHi, run]
      using ih (t.weight::ws) t.lo t.hi (runOne s t) both.2 updated

theorem init (lo hi : List ℕ) : Exact [1] lo hi seed := by
  intro k hk q h w bound
  cases k with
  | zero => simp [seed, row, unpack, expanded, lookup]
  | succ k => simp [seed, row, unpack, expanded, empty, lookup]

theorem flip (ref lo hi : List ℕ) (s : Saved) (old : Exact ref lo hi s) :
    Exact (Balanced.reverseRows rank ref)
      (BalancedWindows.reverseLimits rank lo) (BalancedWindows.reverseLimits rank hi)
      (reverseSaved rank s) := by
  intro k hk q bound lower upper
  have ix : k < rank+1 := by omega
  simp only [BalancedWindows.reverseLimits, limit, List.getElem?_map, List.getElem?_range ix,
    Option.map_some, Option.getD_some] at lower upper
  have exactBit := old (rank-k) (by omega) q bound lower upper
  have getRow : row (unpack (reverseSaved rank s)) k = row (unpack s) (rank-k) := by
    simp only [reverseSaved, row, unpack, List.getElem?_map, List.getElem?_range ix,
      Option.map_some, Option.getD_some]
    cases s[rank-k]? <;> rfl
  simpa only [getRow, Balanced.reverseRows, lookup, List.getElem?_map, List.getElem?_range ix,
    Option.map_some, Option.getD_some] using exactBit

private theorem transfer_rows {s t : Saved} {ref lo hi : List ℕ}
    (same : ∀ k≤rank, row (unpack s) k = row (unpack t) k)
    (correct : Exact ref lo hi t) : Exact ref lo hi s := by
  intro k hk q bound lower upper
  rw [same k hk]
  exact correct k hk q bound lower upper

private def lowWeights : List ℕ := [69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]
private def highWeights : List ℕ := [757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028]
private def modelMask : ℕ := 0xed2e7a3e237208cfc1516c8438fa5af0521cb2a0ed63c6d294224b0de898b0a9917ff2f16c1abbc252ed783638e5936910250bcd96cc2a66eeb8a7911b2a1907b4459f4b0334f301a150d30029f923cade702d1065d905511e14a55b6444b74d20928f8e39fc7a101d1450ebc08f0d99ed592f2ae6f8653c4342b5590407c22c592def854dadf323cae97e686c0d914f7c6e34159a65cb96e31937a2da27e2703ab980d07de5738334e58b4c24636d4cde0eea1b1838d61a652ba3bd1fee024331c397a8d7f253e9348e0766ee7a44d1d002fbc268c9b4745a00e1a03d14a46bffb492cb42bba721c194b80634078fb33dce2ccff60b69c501e243b99b09de69fb621ac4dd2867f6a03889d10ed3f06978d3874dd3c97912fde71e538be8cf3e6407319f38c74c885269d767c96031a81b2c1abedee2e3d0190e2821221c8cd845a12c4f930fa814a4519a0edb6a4908114e0694c213683d00925f7e8e730cc9c76a6f007605a24f2e7e20980e85e1ebf69744f21b00fc73cc4dc2430b7019da2b94417e0d006fca6f3669b20c1346d23291cc9be0fc9bf6e8d6ee5eb26a25a6b4882ed376773b94460bd4079cf4be6016d0898c969696609a7fd82ef421524d07da52e7b003b16997009a081b64f8c74233b050da44a0376c1d99cc6c422aa40644126ef10d39a17ee56aba92fea492f8feaf83c438c5fc592ad04ff27d4131eb44ca851164cdd14fc19d74e8c2c9e33e416b13d0968aed6db1c2ba434fa5f04429d592f26df1b10ec32ee3f769ee896f45b66fbb8495a6ca7d99795286fd867ca8cf7920acef9fbbda82e61be0c90592c4c2f51decfc87c372ac29bb1f44f8be8d72e788bd5a29a57cb952c2d576f8a8237316a6190ad6b5cd0d27367b86814b9f297d1aa1885147bdfda6ba222885bb6cbbd4b639b041216ebbac8899f9ca432e0319dced2cfced70104b3e2c7dd8118f01eb83f9970bc25b6b1672f26ffec7a15a940c9ca6c31196d0bd04591e1fb140acbefd261fe147c0cd5b49b40f7445c2767b11fbc08da9b81e44dd2184ab3252f88650037069bbfeceb0e4906157cf2669b18f01f63e69663c8b12777833011171884f847733d01d8a6406b9741e78349ab4e75a5c0098b022bc2d8e31e41cf46a9dc3ae83ecdbd137ea95ba5727c7cae90401b7f0a38c219742f92c6c8a8b7505db583426e82d33f8c676ab206ffad9a380668631dfdfdb055854c4a0686ab3153e09847e67844a7b9e63a1bc5f88a1ce2c0b2683a1da6653f0dddcdf42a44a3177b0795c73b99b30c98a04357ba19de907697a84cf108a85b3941154959208c2194057e06e4da062928054e1a653a876e648b7e01a46fcb3c0210f40513f39039ef5761745947249bdcca26049693114d8bc282616c8b412c715482977c875a2297338a436149500ee18c62c491845fabf16e314c6c32de34c40a8602015c26ed3c63d61da7e842465b8468cbd26d1aa1c7eae88954d6507bca93563993f7515f150e192cd86ee940710321d2fc03313b9c921f9159be2d1cafe56f1107388b06d55619e3062dd8934c9e07b84aea60832c89e1e0df3186d39272438a5158e25dfd0774831ff0587180153c4dd27cc3686d6dfd03077c90b60801712f0db72c1e8ea1eb8fe19e36ce79e99863a408d28ebb86d0f654051cbe4490fd8f64abf00a002c96b8b5bb494480c715ef8c60ec1ff39884b266f777e0c85b2c18229039990d7702889e241624d816eaed78f40c368e20378e3062e3624439e848e017b4edb55c31d248490fd94739e55db8058c35460187ba4a30dba4322fff8a7f72c0bc8deb674678460a5b38e487608340aee084e018904cc2955dd7dda887de2359b089d24258f9a4b87fda3b532ed907f820c30fb26b29d20cae325f824cca4e1cc79045e0a868a31397c95a55c1f632178d6c8936abb2978b7f277833c6f9d67f775f218918e9374b9a88f9ff674d893621097e0570365f65b4083798b4ff596107118164fa9f74ecb0649ed3ed1d233c092014930f099660c10663cb196eb93bcc7b09d1d984207c2170085a35f96a8962244b2c618df9ce04579333131c33c6bd3f591bcd5c95d0395b6c81ce65b63049b9cae77b2608110f64ef3fd133244c77a771533c89ce5cd3f43da34442b0749d976948e31c232079c94c7e5a83ec00647c327bb8d38e99c4118930449214663352996a4ec1618018ee68413431d02cd9d6d0d718ecc2a66320075c2ad85d98348fb04988355b1a01ac932433610dd8ba644f73649c35cf0e364e5946dbfe27698179528c2acead00084e24b9e672d868e2f11e2d29e602915623e1df799a35a179dd8f93ce9240be4ac0fa4240170048859c2c8777d538530d0697a5366c86e3b8256a49d8f4ca7a03e9a15b7cb2327b4d7cb0dda2b07ca514603cb9ffd91fef4f575bbb4a05e032fa32ab0ca36a91271eb9465c6f3633839cd7e342d7804dc0d0116135178330f1012b80fcfe4b92a01932d425e8e4ab2c9d835905c4fac7a97f01509df584f2ec76601545903ea903f5a95106cb3572337a6c61b4354ad424ca7267604349948e983c5fe05944fe6008daad4c48d6edc3356a5616f2767b4dda76cb15d889ca4627ba6fd0adcd26dc6e33b49cb2d937e9ae79d336173209ba28e5ee75ab5e4ad00521f1537cdf8ecd16619c167f4923039096c892eae101f0837128d411a91ab7ece3c3ed99bcae46c132ffb35586fc5637770170ce6d10af9cae8dfd92f2b234640e473cfa44768613a76929b7616f51ae1932269d2e3d77bcd9d2b4da8003a81e4ced5b20190b9c965f5d1f4127a81047db46e93d66616dc29bb2167f3135ab2ecea5653419848b92ec409b3981fd157016411c261427b2fbfa10cf86fda701c6eb26c7872b5f018d0b267083dcfeefb0912b5be737c500ed8795629871b7d3d28c38bafdd99ae41553ee9142c249a0ed427561c40c4c1aee20d95c1d63224510085fbc80322aa188d5042a661986e8418407fd1a00d27ee02113d7f44468f61ab2ac0d0e743389ea45b4da9ad13a1b176bf314571c5549c6797b1346881b462d0a94eb263c093777cd3546a003d5c58f104538002ffda3f4b12c73ac8162a623ecf1d8ecf0e0b0d7a04a16110b3cf1fcfa443b66bcb1debdd622011adf0c0ab3a3c3c8dfe2ce752b5bc395ed06564b9a852d721d248e9c1a4e727f9869984e493dfd65515c3d65fd91106d966e72beb9cf93a6f7bd8b98f38627577d0d645d8b6284046e5d233e3072aa431c2a577c8389b150b2dfd7a9c578a4d8e3065c1d56c1465181884ed9e2795213bf31fc23905005ac37c1329e01590ae82b5193147a513c73f5a27797ff8e51d1191547736f58aa5c8e9f6edd186f9c330cf42bbe99826c935e30082085047633ab76e5b7d7e3064188b652e571b3b5e64df3ca3ec6ecd67e21c59efdda3e8f50f3555b2ec8e7eb2ca704d37531ef01adf9636d15cf8d920c9ba001f7b058c370cb68efc464b23ae0cc1c44e463ba463d5bb492622c6c944ce11ec12cebcb27338425c4dbce08be5f0d73c021a698078d5835650787688e606cd1f5a5958699437961f16b8cf86210ab009866f653a538be2e6a44200d8c4b0ea0265bf6c57b4526ea3086b066c528c69af0a9d02635f2efb487484f8bfd5523f18eb4ab08fa0c818a0c002e101712d4b18d8c5faa1813d003d0a3837ad89ad0e65b63d03884a27e2bad8c8ac50c03b23c5015254f3ca995cf44fc88788a2883c2ece316cc8bbca487c30cb7ce38712820bec2d6b0e49c1ebcdcb21cf53689d01c418a3e87b24a457343c8975b93e740d11728782cc0912bdeccea5a22bd80843f9d3c79f038052c6b607451f605bacb1231d001f14d63979a2417442792214c92a3fc9f705fe21064de2e9cbc44f08e997326c7c1a6c03b222be9443d3166c92d4dc12f25c29f53857f69faa6c835c41833501bf8959160299b284100c7af52ae176b17d31642462f85be225988c39749c2f4d388e9bc5f4124ff9ac48932360ff2c968bd3a501b8bd8f2307e4dd1196a7e31ec3bee8eafc038c82a74f4dcaeaad30c2a4f7047c130ae41065bd19b66d23db21abe611ac22c9b770db44888e436c3380f5f317b085302b2677a3626cc0e600616a09901483e5226733259d2df60e93ac584b50da69b44d1e487d318b641829cc66434a7138dcfb19b8f28d66cf6306b8f64c69cee5579dd95cfa19a89788eabf213508594ec2ca27c919dac20ae41fbac2bce26e29b41d1e80e3aa70029df85222cfa1caccaea74ae191812a24ebd930b9054930430b93a019e8a861907093f269ec438a51744fe122711f8fc81a834ca97c9cb8cf51923e8bece5811575309fc0e406697b1d903b4e7b1b7b2fc0e59272e381cc48f7b2db367741e55625312fce24231653c49df8792370f943e8b12770cad4cfeacf9802ac9b9706f27e4bf13ce24a2fef78079f62632bf23b4a74da932ef386fce6d0f4cfb3ed301426d9bfe9d33621e573f13f9ac721202c0fe61e40b5997a8190d45dd16748b62cebc04edaf809a63b951346ec27644a15ec1597f49b309a879ff21b605fa86dc2fa41bc100fbd44a2db05981f336432b2b412c8c1f5fe93a099a92e207a36c10c26cf0ac095a78708bff95e04385ba277d0bc8c70c6925787951c7de6a6a94935d1b476083347318e0273d835cf2ee166695f18664ee2229242fd41534832bea0f705c132921ceda24d63493b04c1c610ae133c9c24335b63c75d15ad134101f61546857c88990e0cbc285522c2d1a3eb49b43b5f20d71221e020c80a078b818e51897eae6f94aea037b511e19b740e6d777aa834d15e6aa6307c98a2ace90a8ef25e05df32ef9d40c41bdc5af3f41da3ad334279aa786835d401b79ec42e162065bd9122678b92e31ff447aa218388609eb4eab3d4048aef45f5f88098079a390870617a2a06689f87366ad04f19805e13caa3737c31a775fa708ea858a9282308c3cc1da6d759d954c354ad753e8c3a70c5b2868f004fe0760af71145c967701287a4458e5950106986a90c60f1e024cdecd119e30d3eeb03086603c026c147ace238325f870637dbfdcc205c66f81b9f444784598430fde0825958086ccb067928817c788e5967258103927ac23d8f3014cc185fa79b24e86e514711d21dfa0c67c6f2374934237d1945b869c8b363fc9118ecb36bc6510f00bbc6d8bb4868c6297384da9bfbba97524bb2c9541bbf236e5d23ee726b2a40d4e822f6d9480210c0c1489d161884262738aecd226369e34ef7d466c33a018e75cc76b6c03a7adc63c431133881c16203ccbb01b25651461dd33de26e3cee14e1bfa481d94bb475ff01e780b3807cc2666cb75cce3a5f1900fe9ce35f99260fb22ceb8832c04bee9939e03c61d8f8c237628973d15c77997fbf870031ffa794965dc03e4c9b7dc3fd5588170ef3eeb859d4cc974c14cc302612c5841e2c503222b08dd3aa1614ae6cca38700a23122ce74633805d9da811e66b9b3c41c0282ec899829f65c33204104f764dbbd16c23048db356890635826a3511b18ccc464c9418191fa4e137ecc268ed0673d291f81490ee7933f823be74b73ca39a5126643b4793672c82ac371301ccc4a7bb448f85e841a23f1830aed28e7653fb5e9461c32a7bb02c84393721d73e184e89f510201f2e669c65ca13e02e533eeb908d82221f8939c68c65a05192d47b01fbc41819004dcdc4329fb0ddd7621540b138a2254d07388e9eb9c992bd98a58cb5057a9338fc0daa610f7a99524613722ebb6b4c4634033bc65b96e6081f66dd12df1130a09f9cd6a1b2cd599ad6a52902b6c5a34eb4325a79ad63d52b7ca71dc2087f32c1fedcaee97b877adf2062c6334494b691b2765c073ccc3fa2e79eb24d30f7a529b309e00da78dab9842fcff47b4912fa88f08dd0d2553bc7903fc7e29661e74285bbe4cd0aa322919d97004d2104dbd614c8a9e017515dfeb165c9ba0f1d36e5521084e3b8d99b648f914c5ab7b8b2760c8a3e4cbc3301bc1fdd31cd4ce14e932d69bc34ac15286f18450dec073853347be6ede08cfbc4cb48372765510ee9374030f670e5864762b9a910d818b10c5d80048021096818c49f64e8285140d9a6fd3370436f91c5a3f1d2a0a380ce0a11f1d84514132e49d31d16e138632458ac18803a6e89ca829c9308f39292f5c116d9f2862aa6ac831328f026311270781f6555abe01a40c665d137f3399702d9a1ae19ecfaa8b7fb19b90cce83bb69d94ee0f1760e19aecc843c426b89c634f4cb900d82660a761aa82a8c211cc3061084d7266d83c0bb522c5d8348b956a8ce04648abfa65b77fd7715ada10c36301af32ce91688031c1185d1c7f6f87e2950e19916c3998c30c5052cdd2e874c18920220bba6cf10730a44d41e03cb75abedc37e3afa052da836db2c2fb28bfe4abe7079e7d84f04b4537d898a530232d893d4451af60935ad81544fc8dd7cdf261f23036ed843f2b639e3ca1492d1a738d3ce8b7d0ea15265c0245b8b19ceb051c83ce93897c62f8311830c75a221555c25c4514d397b331021ced07e22822ac450285133fb09b06c1785b941d3a0097e5f52f5fe399479f70c536fa0522d60cb74e576a2ff36e63c817c21a7fc8eb85b9b56959c66cf74c38a7b88720624b6ac611fa4a7122c0ac2d415bacca982587960507736e43cea702b9f2c6509f48e7af630e49231f3400a486e271dedcc7aca65a090cb990cc760111df1e4fbe7621b4a5e732e713ce4cd893614e64eb1522cb7e6d9db54c26b345c176442d69b598398498c19a764451dd2cc91801122078d0744239680923061e7345a1c66d202447c8100910751c310d90b61a3a41619e0254c51d7f54c4ce8077463919a596d6593ae20f726bf7ab95ca10d4662043233dba687fdd62cf6061a2edd1da9a19106709fd37c50f3469b885ca04e1b0f82af96e40282aa30f3b0ee549006808b95d3673b20d985263109ae14cc64eb65b88ce94605b5d87a0842d1c9588739ddf242143b4902f8ac296171a3e4c2eee27139e593f741b294842644dfe35d7104451252949bf7f4b6694d11db7a4e665120813e0cc63e36650a38e8efca39a67faef1693b2d54c48cc4823b80114511eb6f118289c436900bccc96c4a6603a999da4812370113f09d90fd5f6d6b0d5ad7092ad5d31c1ad616f1316ecc65b11831dc05e345b4e67ce7a043d7ec1dd16beca6a1c811f8be0760815e5a4720e23ef99b23c8055fcf099f6aa50f65e1146df06b6e6b12f87b34c7476bef1febc6d830d7754018d63b22fd5f0267639b030aa4dadc1058704f994e80b4af38c800f6d4fd9f38cc8e234d493c41935f3502bc42fe660f7814b8d3f51997c73d6275c70b7dd39cd895e24df11e9de176fa6271c6a1508624f0175cd906021117945b46b0cda57dc8e395a0521d90ce783c520293a1e206fd9a59610b269833147003dc621636d11c459a5c17fdae1617b650848f9d8d3ca30771023d08e602a8895abbc7d8ab277347e2c49b328bbce588491d537be5f13d70011d701933cd1dc55413c696b3b811d7ebe77444263cc751e35c2181b84c52590e697601a93eb31413709ff63c5f3f171491f50392dca28e68714759a091f09e46a0261fd908d51366cf128d56fb269ba6647a1f310025862860655c0d3813d25933c4f99cd8d2ccb10e29ee01ee87f34ad8d44c93b2a8b7096b49b2fb17c0cd3d4224e38459e34ec6b29f32a40ed5b7ef24ecb1bc02dd2a25d4a9eb9713d8303bdc13fd7f94aa73f5b4fb12f982feaeb1facbdee581b205592d1c9978c2133965346e4071ad2cfaefa9761787986582f3c04bee0364673122af8da680fe107c1fa4fd15c1052f021f62c6a927fc982e23f0a9c59c2ed2250b353bc8eb77656d8429c4b32cf9388d513625aebf197f8c13153389cc83b9e710d24c09276a570131cc32688ae78e5ea46ce4e30173881877b0a318020cf67414e249583cca12688b0b0aa27601c158da80739518472ef285fbc63b0790e7e9e3e0964425246e1926637141289fdcbdcff2ac7fe348a107b6073fa06e3ec3174fbbc37cd8eb8b3220fc557a50a565f284f1e37a6ae0114c09070227ee851ea3d77148e83cc4790e1c93cf1d06b587a3bc836a435340c85a21c0f82c30f99c9b825632310ada254c3be6390d6c3fea3cdafcccafebde8733a8d8218b7728fc858eb2d04dbf0cda6294b189829be8b42df28c69c08ec35871a45fd25fd2cb992e50a3032946f073c653b721c0bce68d212f9717cc624e92915d8a9466477f21b949ad2abcc1c6aad252a50bf278eedde6a78a3e149446672920d09d53cf0eb2387c88676ce8036589d76c94b83a9f61d67be491f0ae48a6b2883e2cd6a9f6aeeb0cd9f20eb5241f95f9a5e329df57631924652a590c68cef9729f1139b3cd23439915c7a06bac4b66190a0512b929c944c29f3b0cfec6512b674de9ae9566e21a11f95ce690976db119d6dd65073bba18c73293362274c642402702089fce499371da2cc90ec77b16c43d51585126ba7d813cd724f19286ca7c73c4f2482a6e4734fa5c7f528595a27d200e812248834b08d4325cc3bece7c5863adea9ba1e479b331793c7acd80689bf2c748d26cb3ad62a6736b0c3cd91de7ac374019dbd9edc07861f4baa3cce2c1535c900e3c26cca06dd2c246b2b68ce63dc61b99c82d77e837abba17a1c1c7518bff5fa4f021732f88a247519f86fdce68ec7f619e2c5358353ff027dda6b55bac8d0b14928b004b99a4c13802758227f4ea4b873a24de31ddb641eb4387ecc36e1ba86d9219ae1c11a992c73b758739f858f12671c144c9dba09ba87881c3262cab9eb3434e8106dddc08404c23cd49e5ce2774777470e426d71336b9dd998e5166b13b18e3c75e9d82e3dfea53fc3b9dbcc72a7eccd9473f676b56872b856f6e0951e78b815ef51c9531ce671721e91cb5c822c49038b05917fe1b7880c067ce8a329a9aaf88df267dc76ce1655748e72c3dd28f250898d05e9da5ca00004fae7cfe7d118cf505447325b1029cf10860331ddb34c4ea13cdca9e8177fcd88cb8e0e525c312a12aafcf6b33626b0b68cb197a8e2a5e1b60d852f41e875719a26c077d878b24369a6e057b2d18d28ca52220b30dd5aea1c4ab66ce866ea9b7bd76ac69229e4ba5b448265788b288d4e61ee1fe63cf007c16649f44a4ea72c3a4b60cd9261961428457a4c915bdad13e5f97b4e112cf8f41fbc9864563e21ff738d0c8256c23ebec0a749973b279b66cf034b4e28ac6a95c90a5721893e4b9077d493dd5173bd75abadce27507b1bfec90a6036ff15cc8c413d7843c4dde67351ebb74dba06a8ba08d9a488ca26f1df28cf3e7418d9fafb875cf7b83addb23a44030a3bb49c6a96111b05b20bc2b32bc04963fb0f649f27541a72a4932c4e7a0e53b6fe7ee21d1e11e4fc4dea63627bd90eedf2aad501f68ff7fd3ff0f081bf34d39cefa114cdab62b5b8ab886f0a3f6f8abc76e99b78b100fc00c92a71b8ceb9a66542dbdc8860c3585671e22e5897e44ebaeac22e604bf0add6e49fb0d4cf93ed43a648e40c6bac227b9d7509c2e4460b94df90618f69fb2fbead1b2dbfdc4434f740925a0cd396817b0a80b9a6cc356259e7d603f5e3a39059d32c37785fa458845bbe1d8d0e60013229930cf16cc70cb30dfd6750df665b8fb17cc3220418e9a56784184e0d3866e849208d9d164545471c3af2111728b39244ca682f04794581a63e3340119b2c790678f75ae25f39f39928dfe5667e34bd905ce9b70e457c6d85ba2750badcb1cafc0be3bdd680e89363987dc005b04319b5dc684201471b19ba264a22480edd48d0374db115c1b23e419a765f8440e619ae47e90e71a228347aa15e784a166abc63232b27844b8e8d137de2d16ae49f1aa361589e3446a19360142ada669264130dde670499d38c77836519b9f0be21ed5ea0c9364684e75f57dac8d1e84b9111d1b3f00305c6ecaf9fb2df49c3e9c5997a8f987196610f18efaa6f4e03b09471cb7498392c08a8842ff64c435a09937ce03177ad9028917a63fa919cd9b6adf7886e4e62491b261e0a71314615a56a06d398b8b16542b652da304f899b2bb94a694b84c95e65fd51f79eb04c9b077c8e1c5ab79c94d165857e6df8e1e722bde4fd3ae49e0c265b114d08148200fe08c1c8431f11213c55e736b6b3e8ad17ee3065e13b864d0be0d31bb7643fa316cacd9d55d523a030e90679387250bc25fc532219f763d641399f3feba68eb20e58e9b028ada773c0bebb5c03499e7d4fb1e35de366fcb1dad1b87d46218bca3511967c9a3d43b1611493369940002efcf5e5f4440190ce2822bdb6b8bb935430ba938c9222ce2277184769ab8270bf05e1b235658ebfd3350d3e332d293544c22f0190e0a79f3ba5038e41207559fffd8ef26812c9a0b3486eb9a651246d37c010e094d8e24a60455b5c3745643600d2f5fd075af2996008a6795f319604c40b0b325ef00e6439562e90c6c6fb047cfbd87bcf332724b4ac18f07ab15f72fe9e8a1ebb367cf20d693dcb8b358eee335db9385f6f333685fcc93e662de3a359b29eb0670c08a48a72c6271ef0cf20109d2be51987851a8f5acc4ce1a1384dcbd3b2b46d4116d7d2af55441bccc146ccdb25ab855efbd2549bfaa44be64eb7234d6269c5b269ba8af4ac005dc7ced91b62aeb921add243d0e52c88c77fc37ec3bfd5c2de220cf1c6935343f687f1e4fbc323f699ea714b6557f5f21da3cb1e8859e4be169e5f233c2adc8e2a913b934a266684ba201f2267be859eccaf8f33f77fd29cf86d205492358c2cf94bb9b49accae0b10c5095c655da7d93b7830951bd86ccacb6fe2575966bb96b774bc186208a82eb799fa1b86348621d19d896bf537bc7a3a546c24d9d3806cfeea562034a9cc4484d8a8c79c572abb4b3204eec9af605640f3344325bb1a8427c5bf3789b1c4a4ebff1bd07d976c65f57c9d9924945f1e19f18ce5f7c6be55c8f3ad7e03e18963cc0f149913c42c933a33a31a71417c7f31ed5d468652066f6bb47f30540d25e38e2dc61913dd938693d198449b46536ae70338a2d8d6cefbc86ee2107ccf6e1980c67b389d415234a93e13ee58e1992ba75e8edb62c73b61de9b9c38b328ab88bfa7a10d4382fe286372f1796990e7c27d0d2110065c326795c69e01dcac5ba66f3852ff53611d126ef9771bdb77258677f9046cf90d7f3866a49f0e66c036cccd8c6540398d30672eeb24988680586e67a2ad419321b2b1e0d5d1c486d2e6c1b678f43e993e7b3bb90a56336bbf2261e383295f0efa70707413e93913411a67a985b405d3454da8b5c62c0332b52efe3662d7e3ec4856442a7763b153a92dfe7d968c44e6907212cf8e78b1b1519d7f4468000594749b059644d190d5b0a86112ff7dc64629a296470f6caba6cfbb7d0c43ccb0239049645533d4ac9fd00d03acc7ab2351ae1bf13654c704586601e18f17f930623d77ae6baa35a3aad50a7c671edbc5df2e5a27bd528f48462fbbae33986ee75c8bd3faa608b180ef9337e99661057a6126b47c98f725a9ffe0d21238cdd2cf17453f8dfe5da23e19c310c2f1618f79ce5d4fac73ce0aedecdd0a0ddd4dec88f14faad18c2446bed5ce81d22cf13cc92edf49abb6ac14042d16c4f6876cb1a060b02ac328584cb1a54de94ce665011cc7479364eb98cc9f42c69aa60c93f279ad18d40d34de7042c82aff9aa89dd2f79cfc18df9b37ed10c0dc10e0908e3a14d3f4bf429484420fe43608384e6ef1b651ae504932e9ae42926c7c0017383ec49c96a3bda7050b3cb68456a1e4d4ed19555d792c194b56c5b0f2f8d6666737ea4c12d6e9856b0bbaefd6218fba0faef6640cbb068dbe92354803cdbe731e2730c37900f17f0980430e25313578bc30680f37c4139fc4c12568b0954a04b345f8ab984964d9d1fc0b077f7d37f374d8f25d2022312cbc2e15bb3252c8d479a18185adc4a8c1630390887360f2c52ad1126fc93200fc73947116c28b2f485f74e6a709dd2cdacee7e3b16677491b48b2f752ee28c2b0f88547ce2ec01c03c2c993eb7cd80ccf87f65e12c444413249830cb2a0a02e02e18eef000642f800ca6f03f58950c983a143713a491e49a0fb05506e8ce7b261a7ab012cf30951654fc27ce3995dcf6947c1a29f3c6ce02a3248a310b7af2091fc8035681fa9a91950f04a4346c36c1c76742f2a18c41aa6bd587b143451510b682b8e499a106b3b28dd32c28442a6cb4629c37c77892be40727f8320da84370f198eacb78f13779ed88268e4108597048372761719c6c840c60976f453342dd0fd4cf8e4cfa246bb160987a6a8315aee19e4b839e5ac20ef1ce2168084c0636c4180110b9d27c0bec26c2fa6f8360d415cd2cb4b57b2eaf952c7c06d0601ac71e3324bd0c1c28476e6a25c5a2318d50e69db6ce4e464a90be67f12ddd10604ce2e2079b14b9a63c93ab1a1bff215e7ac718bf90316b88bfadf64e096723e59a6241347589e75848873e432527803d576800c136af807641c02c063d3ef196c4ac9b64dc3501cde2ec90a21c50f4c0493a1b8ade26e837883be4982640300be8fd70dd3fa0869c418cd42711ca2161e845f53fd44856c030b4982146c978a09f06ecd18030b1a096ca643a7402f8c62fc03a3b6b19a042024a7ded9103f76c25a80f00ee83a8119ee66d95697d70eeecce00a99b19dd4ce8fb75998826cc30bcf9e65c022b76f3b6d96239ed402884b5062397c157580af0a758a923ec2b69b1ea292de7a8c72013927ea32d7cbaa0cc4455d5ea111d2eae97e3d3c69ce8a8bc74b8b0cffdd52e11730e8664cb2809a91569dc6ce53a88752382a9bb18cd2c707e12e598c46204840a08549cea034699000e0fbabcb300994ac26112502daa62aa35cbd8865c87882d551b9154d2a61b43db27d8d5f1f155cc4b6778130ddee887d70e338c01208b2bbe0dad2ca72e5bc01ef09c39eb12664d6a6bbd0582582e66ffc87881f8e683621ca0a990761ce116e88a04e25dd1513464d297813f27082dc27a07cb6988acc01aa9bb636472131bf65c35c2f6c3a145c33551ccd30410c0df6b126e1c5209b236ca30245eee6b0115acbb675412dc473a06ef154db8d9828be22b6b95f0da54712673a69c60037b4f8ac97a499590dbbd5917e0265be60f6669bb94cf99c25c9260eab86c94946714708cc0748833135d6575612f239bef856803479df66fe123a2c3ab6291278500aec8116673261cd8ac9f87bbd49b9ccceae6ee29663196ce996e4d8545253b261dd1e15c32c8e383acd376c033729b536a0b12a5159e4764a72eed9a2ecd772c0ebd269c459c03053d4585b282635bb498a8774f2d2885306eb16729518c8260a625b475dd216327254258367801feff8bd688d2509b3e6e84565558de7eca69a5f0b425b6ade247f0b139d64089fd013358cefcab961c8289aea1e7cd01224588120dd32ac411f4ce183365a2f41be46428d50441dcd928fe4010a24ffd0c49a27546af9cd80eca1431b32a601f406e0865aed69239edb745c2edf72a9fb5a8372bb10011e873638a61d930d7eb76deb0dcb8944f05a4c1d6edc34930c3a2eccdaa7b860bdc3eb43f8bd9f554a284647879392e2186953d0e0183327bf225f819f5acb0409c0b985da075402640075c0d9221d90201782298d28e88973b8d9a23828b7451e246bc907661ac5dc8da0465704cbc3d8272044593444d02f1261c788b17d4966d0612f27e53915992cdfcc7b16c5871b8e3b43fad9aa409be1c30b9c1e2b60426196d9dcf6e33cb5e4b8e6e87bc55bb34b74701a8b2aa0c82373ded188db1e833256ba0d5063664ba367e4aac5f89bd481440025a1b2ea64445652579e46962c22049fadd2f620c35964aeeae0b81054b11becc678ebb68a67405680624cd83c96b3940ccb435c24ebbe2c58cf237a1c3d8f20e7134308c16d869232a1a53c3418a76133c4d9c020b676dfd6c6585a26bf1ae0966d76198658438e43bf324ec627579009b8f8cc28a7231b2c58e7b52409314e06ec5dd48848aa4ea32cf1d34d6338149c196cdcf8639bbf6a2b0effc2b51bcd57be87579b392d83e89ad11140c8f4f2bd2a8bb854cf525e959a5cc8a0a95daac4de627007b43cf27c963e4920ac34e292b101959c9283add0edecaa4eda311a79c0ce07e08e2d8a4d64d5b8930e9a3e08b52c01b521e426603f29cf80d34c098c0fd23c5b5431cfbc47cfeac2bc294e0ad649b1d25bcb233f0d759982e69c89ac4d9c6f9338e895d481e6c00dde6f7d5dd875301975b4ef0f39b72cb40f958b1de3ca050a54e91e78b32f7e306b991fc458e701838ddb643739156ae0ae4c1ff079caffec91245909b58c8042e7914f4025f4798374190ec507a5d112036f16270f694e85188c290ac9cd5ed5deb96ccc8900305638d686faae50b11a4b6f642238a0d821667fa1e9a02b4cabb1d19500be214f343640491501493e1d897dab033783bc61cdfba2497c8a1afc7e1b1e71680258b296c150547e833679384da37d21f2c13b5e05c8fd0c7da7826997bec74dda4767502745d8f44e8a2718086c19c32673de8de378b0931b4afd61cc1a1698d9fce43fa99101e8a610f49882c04764592821a4bcea9e3f2d9a5bce32934cfb4c58d2ac75b8b98bb5a63759fd89720fe2c691b7354eb6bfe7401758577dd5aba58cc63da37c199cc217122319321e0060926074e3fd12f5d33203b86208c1261f2e8ec0706f86b6e91778460d2ee9884dd3314f2f056079046c9c94e307c2bf530318a064896527250f950f348001ed84f3335aa2c81abb515614021900773b04b110a02c67148cb152d302bdc6665ca8c26c268f9052757c1a75eb81f097e9ebb9364e596e51011107c3fae3ed23c619d6f91dcd0aca10efdd3380105186ec1aa4099d4d408a6f1b361628ae18833aa82d210809abf498a45da10461a414db9be80417c08490afa93589f076f0f5c8b91024192e58ab76c18923af116c89864812f1cd4b92cf9eae0997489eb624e59ac81e1e83b09f90880653ba4bd2169c43a6d03c7bec8636c7b1033ab2c989af59e34ee22374220121f52ca5bc94801d545c0a6c46973c4caf66cdbc94cc26e743ac05d5de2410eb0acf407e81e90d05c68ce337038446d63425f85c0b964705bb49230d0443b348ac4209c7199737d494964a35513dc59c6cc8387b9832c4a8654b2c42889187fb61bf939e6113248af069269db7597e0456e905e5a54aa85d8472aca06d2ee08b28598a6107b160cf63a4f324d8119608a006caa431c9ade09e60c61a01c42c4c5861b43b0cbb363ab950d85ff0c6df38c60fe0327299c1d520e3b1ee939bc4adb0499856e4e3b633156a93905a4f33b30cd71e51b317b204e4fd04219f10c5bd659a97ad59c3ac2300ff7a44719174cab5f994373219162c7b2fd8011f7cfb2480b0a44c30078896ccdb8ae8c52c3ba33609c025cb368d8edf9ac23200a23e730660d79a671f32fea5842e64e39f0508cce04201b8cd49a2cd23d60c69aa8a9983038e2c8f61c053eabf4996fedb55331930eb1474d390591a4e80d47355391f9113d242bb40d13ad71679ee9dd348ea7c72842aa1d97d9316a7845c6308430225f7f244ed4db8630f14e061738e9ed2c621fb4dc29052da4bd6adc778332512875cce2def9b18c3aad4d1f164186766009630d886dcea27eb9330f22b8bdc9472df830e5a5215919ce9457829e22000003071a2ad9b2f71633c866a4120b165be0a0000b7121386ce99360b9e30ce1c2c7c38cba3e01c28fe8991ac2dc14ac193fda9644619390805da3f450f1c304cc01226e4d92d902e83164f30ccb49a5b229d12c4e023c801a15c21664a0b506d9b2b4d10038d7acb6047a4ba0cddfb1c7339acd9d2788b35c357a32a532bf9944d10c136e35ec3f8279538b18c1ae5288937a07c29f610778c560f1f62c6432a18c36e139de141686fbc371a98e8d9f794a40ba6f8c4704f69569cde222c16795686c846b1c9d3bd9e8fa2b893c09b8f7c5b26e33ee142d86659040486834442124c5a1e52b19ba4a5754712e81a39549e6330d9851d86d47930b062806edd5975c90f2c89b229e9b4cdae819c320f9fa7d540f9dfa81f448a9a61c867c69e31c1b32dc02b9230426fcbe0233ef9bb3ced7656ad18a9cf869ea2ef376dbe30c83c090c5a443c17c1990fd41f9071fa01c92d645badc52ca748cd8f9de053685a6dcb9162f94a7799eb2a5b026ca612b88f8c502bc62fe1c7b8521b4b223cf9165fb303e0918bc4626c5df5e40aec4cabbe252350291ce90c3106d3174c6186e07a8953869180e3c0968d1389a22c23440dbb21778936179c4815721b1b441aa04640670430cd226d35a11931246ef104830cccb92809045ba4ff27183669b967c76b4224d1b64e8f056015e74d00e102266929d7788018e0045c6c67af65ba4aaca51c6d5ea09d6f7652108511b50f547e2800ccdbdccad69002ffe7ceb4e19538d43813fd4e40bfd395e13939d82c702b3b4699a02c3a5efdd87c09b0a2439b8a8874a19a8d3cab2d5dc5449117f1db37333cb078caf65d62931fc2ae928b6a89d8e9ef73413186be16f63f1f1d8f9a32c193e33f30e48b2e787cc54cb567481e2dde3f4674b5a0d8e9dcb157373d9e6cf3b506abbf05e71bf16b09ea547557b0ba9c2cf63166838c487ea7b45630544f77ef9fe3e81692cd743d98bb00c0733cb76c483eece6942317730c79551fe98cdce90f8ba85976c164db43c9d9ca2eb1a25a0aac702761d81a654e1164ab466d807d64888af4d6cc8434079820d5401301d58c8ec4b3c139128d3307c596962ce0de832f4cf2dedf8d1fd19f1496a2827b3242670c6076f0bc50f04a097610db488ce637f322709324369894cf382ca411e567704909602d9909eb127189126b887aeeb16349ca9c0112370a184ce41046bf11afc9a648d23258c2b06caa56dc284360be471bb243cca6c17419312473ca2361452cc2e867269d1aca343403a03088e427dd3322daf40ae802958ec6fc85619e37f799b21cb3e193cd0e0ec63649bd55042621db2d1e58d0c67148f04d94c105218c3afe1e9a1401f699d23c2da29c88cc73c15a23b4e697d9276959bf280b6429a631ec512493556e8d0c4d00f6c5be18ceac3e7bab86df32e2825875c094fd7bd6308c5a1f38824939d18ae75a31db1ea34c491f44deacee0fb2801f47cca24260dd66dca43e332e7051a635d85d48177003e515788e06fd3472c8d90549f7469fb2d03918ebb573dfa07aaef30c5560cd532f09e3f3f5eb79edb3408637dab2027f13149eeff2681c1094dde6fc7fcc0e4532ebc2521379ad4632531b74aec563e9c248c5ca4d071007d07f86ac47a1400e5c822c7cbc998745a2956e51d969f4f5f4304bcee0f4710150c1df6355b9b1907d42f8158afd47caed176f8e84dd2666152b4b0d95ee8b571980dd27bfb3a01e288ca4c71911344bd70c83781188f50750f20938c090c137110d8bd0ec03d819283fc86c2702ec264a8bbf0797b401027b134c7384107e203239738830c772e8971c8678270e91c49c62dec5d1f69b4406b234802c43c92a4a6ef2a8b50ee13f0adca51c69e7e5d232ce1787aa3b884d8572c14c58d19dee4cb84bbbd6f4108047934cc1b0d74293240d1e7a910886f86c2dc160acdc92a17ca8cc23c0d1c241f382a0df6f792ae3ac58c8be1b6e7f42ffd0f51ef386a59066c332061817b4ec6445f51dd8cf03249a0cd5a36b0b925ec3b5524b667e31c8c764a2713eab99220150918c6914241318290e64c51122e0abeaf1e71669b349964e6b511b4296cefe2f2c2bb589ef9e6819ccb0244d6d32308d8ae05a011995df3977ae65958d516c575cb1aacdac04074fbc54bc6a773e8b39e3567ec20296ccd8c484f3390f5c42ce2f7799b1eed82c26d1b38826669fa5b2a494664ff70580fc8ce876b2cb3d986a6a6739f5549c6672834e4bc53641ae310810c1ab22481b2ed8b3c88938ba8186286a6ad11c24cc854b1b8304134d47a2367d8143d3904d82d5eabf169cdd65ecea6eb18870ef1c6198791aa90a34b1925bf3fb42d2bae9734b8df5c7710356a5c3c9812925dee95162224232b711a8fc53e35dc3a44a1a08ff353cd0134f848aba49947c4a18658f5b8c3b788853ee602659988e4be736842845c68366f9a334df812cbbc102b5bc0782688f208e5ece4b1247cd31e4015638a8b916cf7c693049fa04f2566a4960fe3c57f45eccb64b40b15d2a218472673db69e7d2ad0c03eea580ec4abb6aa938575b20f090ad4ef666a61b14cd9a7c1290731c6074001a28b9ee05e296b73212541ca4436b90bc2324a60248c80100496e92080f1833627a3704d89cbf9224b5198246326889a2d476de1d2b6eff801b6f25ab5dd99fd500133045cc897130f51d481604c30bb18e1b4c85931c25ab23c30ceade9bc913224319618c2e7696c5218860f8bf009d3e271eb9ec5b9248aa75a491adc5d06ec8771bc4e8440d62445327445d1877c1310850661b9222c0d11ce9764ce02658e860599baccd32cc3912fea887ade6b843115a211a601abb25412705bdc94aca54a1e32894966fc813c8cba568b13061f3305c8e7cbfa947459bb9845ae91dda71e98565360de418824f311f2b189c06375a5d1cafe832432f0fb260965cd206d502576733621d2ecefd6d8f02f708b00f83b2587a2461d32ce51cce8ce19352cbeca1f64893826c1f01fc9d668e9cd6c7be0a181530e11cda4668e516661b1b8cdb44a0d5fe293874589661198dec1f5c56a8766d9c47f769b688da75cf05f0bcb360ec8fa4b14419da5df881a3d013fd74361708ba0d804ef0d9c841e4a9883891608aa52930ac295e799b3edfccc0c75526db381ee8e4dad11ae0c0b7a33fc0d52f549e774298d5db7a0d6a93219ada259821531d2a27a7ab01b39c23aa4539a26af924668f10dc0de0e9d21435160c20374bef3c54cca270420f45057fb955c9a88a42c44b712658ca1f13fc12225c466005e4fbd6b62e1aa30d788568fd46d48b27c288302415ed14794cd2729cfd8b24a12c3da85ecb122d453a2de92e48d0c77d64e8c05699961deeec1fcb17a74d11a06debb0e1d27565bd468c4056d9170791de6817caa8bfc04ed26c8561dbe9124ce01618d789ebf621671645cd0a7a78034e8d4b558d1842865d520731b97a180ed7b460da58cc5670c871a29de25337457d758c43990ecb281595678f3c7286186c592d5e7ccdad62a60ba3d0f9baa40b0441ada6ecb35a7d01046155b0933ac0827354d1068549f62cd352384e264992a350874e1c537f999819ab666c4fd223992749610f9fc660d937619616c9ad30761924e533702b029133810cf27892f6310ce29e1a53559046ed55e68bfb34c0666a8e36ec1e683551f0c2bf5c200be8898618ba31cbecffc1df636eb98f5c1f4c3282f947c766757261a1cecc63e019ea98480a32c1da409020631a29feaff6fee72cabcd546d3b6e3934ce3f6977dd2f04f71475cf9b835946feb3def9d49e43e856ebd4398c76e23026dbf86b367bac58db00d06160b6bbc011c23eadfc7802761f253dce52c1256e5b97cde6bbe6583928aec7590f2621c6accc9217d4957d1f3b7899168fd3d83d783242a6cca7891acc46b5f307658a01f59e7284ffc79e03aa4ba8698fd21dbf34772019dafec6c47d4fda6b2af1ac619fa46b866f511ce1cc24e3c9348f726751f87741db20e26c51f8bb4ce9a7b40b76d627696091b69d20f17f91004da6bc61341a2284a76072c718440c37c4fb3b482f043d9b51e9dcd0ccc133d9920c91d0d27bb6e1ca7cab3f8ee48a332d2f15bbc201b284389e3c45a66a07e814c45a0e5082584a75244c2ee094790df0209b2a2c18639eb39e9923426712fc90f41a8b6f91507b2fd8f7b4de26d44509749928ddebf068a7070af82882d27492b3da280ce2151ab8e55cd387ac9f1ae903eb938f705892cf41f23f77927ce3369328bdc79232c511cc8dd76c7e85bd9d006c033c4c5f62ed834a1102d5c19f29102b2ac81a4212ad8c9c42d96bca1684da07362f8a880d2471be41385a9a7fd9b71b52fdaa2c72221f76792d4310348cdd1f8d1320ba49628233534d3ecc526785f5429dc16f6d630acbb820c4072538910462221019580ae58ce6d72a0cbaff987583fbaa53cfbee01a0ae03c275501c18c8adc74673bd394466b5ccd5c83a2ebd413bc0ddba66680220c87ce5695e5853d52e9be6279dc1d0338cfd6a28bbaa89472da70098e2e1961bd0cf09860071a150e108531f3cfa46d21c3a6cfb24b850bb5298925fedb0573ab28fb526a88f555d08e68e1e859b2cc8d975ab10e099252685a913a09e4ba037041bf2ae21434db39e12c4c21c1eaa9ea0fb00619d828472e65e07feeaee74e1597fc60946cdf2073cfc80cd964a990f1857e91b110cdd565533717a2dccd99310b39e645ae82209e20df867dd7b0a19fc30eb78209deaeb1c49371b347ce3fd108bf36cb612e266b0d80b476d772476356c8718e319270f7596f821cf0ef64a4336588a9db4db36fb19f4a3da413d918c81b44d97d095ede54af56659c5ae00f665a4dd89197a983ce2e65b163db32ef9075ef0061dcfdc67c5f8f719215d500f41f3d2a1809295ee115da5cd146dc6d3ac58e6dadb282bf5146cb9eecd3256afa15c3996c690cce78c02f11ce075b1ac9db8fd76d3650122d550f2b4da380496c708161730cb1eeb6690a70e602422f5aa2dad9ad9b9fc89f1d606c02e8b953adaf835dd91220b06049d11a5d916ca3b4c07ec64da032e01311e9647f01106de7e7dc575434d7b473c46dd910878965165ab00c6d0ffa072294aca5bfbd7aca84ce42b46f13bef9e2491d4ef2a5da7c093b3120e306b21fe1b9dd88fd2362796e252c671f155aac51085f6e4abae88abe26447828d8e6f5d58534d11ec072603d7fe8b8da79158815ac7f397f17489d06c7ded1c23bb621933c1120da4026708f318f12eb0ff6864df61e007617157c5e5e31202a806f23c41e3100c0864c9f154015148e4105915d0730e216e8560da3b5e41a08b639c5e413469a0c88eb8032cfca29bffd0f8cbf3860729b275bb30c02f3a07412c7da7af2c259f4c89c5d8f751d2989e4a63011bcc3942bc0dae77f570c19c717b555a2e6b2f5baee5da5b975c91e3dc73963caf14518477972bb7849b66203649f0cc5f212ed03f0450e760f8d78c1212cc610e74c7c52c887a119cd9445e0d19b384ca9cd1a2b8d21cb9c6137d9f408823ebb1f3d85c8406cb78be8cf66ed363afb147860923d19f04c236a3230b395cf8ffb4419e48e644216a8bd85cc627a232147f18650ae0c4be99a984867133a0f7ba64fdbbad8ea26d28172dd50c519d13e10b7dc03428806a20cf69c44bd30ddaa4fc57b5db03f00772319ba2bb70027960b3fbbaf17962848f54c5b81486d39dc5a302e91964ce22e39473de59fda881fc0d1b1c6220f3635b34c415ae3cb7ceb89c7c430c592055ce90e40dfadebec1d7312f6993f7e10a5acf5ce28c93a097e0fce3a6f0f2c29e97f045707a0c89567b27bfb246d17986499dbb84fff3ad9d545c3cdc164729c97821c7318eb877b06b48d59206a85c4b71dde0cba246376f17051bc0e38fa76c2c62e1b50f1285f80193d140951dd2f58d20d02c701d8897997888a74601a9c451c7a8cb016dfc4a6aec724452c0f066b24107760315e4ab24fdb0d1189b7e4fb2442ba61b099ec48c391371037c348e6f9608e94f08dfdea09b4d5a16e907b1331842e4287776b06c288f30e3312e944b8ae97bcc1a0c559728b98d3ad8c437db996c010e657b9079b20981301980cdeeca3b4a18e90f53f75e30be9dc678b21a8f09b4663ae609528e8c7f52a8c9f007b2691d19a0ffe26cab48695642400662581b45f1fb025482a8c388814e1c21c82417243929228c0bf33c31ae88c2efa717eb88782f92779f985174e366215f0ea5162a4119e148c64ea6110d28c42f93a0019866e63522b829d7bc75a11c0b4ad7a350076f0029d6bc6889b925b945e27d39544d9aa0e03f47c84b0eb5151cf91c6ac2e0621530d4126c0d9ca6f45b8b403600e14462e90cf6b9044b4e69ba9208f106c436802a08dc3f98cb13111639b205cfb679d732f30f08c64c66c6b325bba5eef1ba6d8fd8ee4a75a71c3a8cda2c333a99102e54c18169bb5cf56e19d44ab499876b32e06ec3b1b7cb794db6c5e7d1cbbd520df87d4437ab24f852c3b27499f1967633e9af786ce624150330c7185ed3111fdb76a5649219a948fa5aa12050e4ef72a923b274c0c230e7509ba025cb580e293d44f877a55bb168d5a2f0b602ebdc652c909b8d340cf2d222a533758a28c91cf2bc99c67c87107f2b08e3a5310e1ddda141ff313c14900e2275898147e18c56823965b46effb23b8e0945ecbf0613095241926558f05e63003de0963d9162a5b741c41294ab35661d57857dc205cb10648679de2b608eb904c3f6d9abee356d16e187194504c962d9919e034d513490171eb0d25a5d90ccac000d030718d08745230933172bce382b07e5bcc4426c5fc449c22427c873e8858100a64f18055d40e37ca7bdaefef29929e50f07e41ca1ca0dd0245e7cdd807cc4e6c11b19247867dd38238c8f2b9c37e16d108655b7dc096a05228130789580b4e6e1b77961180c5d88a13bc2d00ef10d98b04d906483a80a3fb226c7b613e41c872d25c0220c62a3979c010cf58c467b2b1bd9688d5e2f4f2203fee07a07b50ecf46d1b30b15a1a60831773318bc207a6883f6620b6b0cb047cc22669a121897ae70ce324b9e1dc06fd29e21088cc7f4ae220488bcccd71253b83f04ba8600f44c90e3ebf29b808da5183b029abbb83b0ab20bfe04b26faf79a196b26fc5671f7dc58a1b57680391ccdf795e93625838e75b66e26b845ea2be99c2fa037d4458148d91224ff413ec5fac21322803e8dc28e04d18229a4af91e0bbb83ce64e775e90101be2832e0288074279f6c1e414b32ed916303d882ac672f78a5b507fb3048ba2388410a43369341bee893303b8e5a47e0630b70847dfb3453f1619006239c39d9cba6ef1ee41ad6d84ebb7a0d4dc6d2eea930034836d4a03118fb9fe9ff316d5629684e46a8192b08af5d934f6a49c4441ab61372ddcc9b627da327d13f2eb3aab89ca84d12704fc0de82d5721094f8c764e93d2acbc416d93c00d56594949e38a405c14e72460aa28b7d25b04a5ca9283307a41800e4cc7467a88344efc388b10129858479df2b0bb80086af6e39a33cd5a80b50303189d1c039cb00b589c53520d217444ad42e1930fc3fcf00202bdde146832f3f9a0c630c32e3e9119502e63ad2078ce0641380a9de631b72c6d9d90cd0628739ba184baec1625964fe64cc97a8be8d98f89546f310ced7740381b64c8c4331334cf1866c76a644b7e290d7491e006e1100e4209af9852c4ed82a3c93669a8727549bac612f02fa9c28891352be3fd463e88ca764395cab847e67202d84b964f751e49ed8ad731888930c130a4a1791e08bd2e339e73cecc2f4e40cf2b0f8ee05891cb24e583657d49f0c578eeda325491e7023113e003ae716e6d7c1af4565146b716bc4c7b4592639139ae4cef5e21c54df5c6cb3619659bdc43c1e604b14682e24cd1842d823c871e2464c166d81b0420fd26fb17aa71cacc05000f83e70e33a6bba00c009a0de744a18942e60843da7c9ee9c810055b88193e522369fd54748e52b619f904d9cc3ff175e5a825c036a28a2b051897741d248ccfb9770b2dcdbe7c0f7b9dcdc405244799c33e2f54316b885744264539e794a13fc88755b9013d5262339dbc5cd32256e2640a8b33685f49969f065db7c61bb44a669660a3d4418d4b6f00718ed81e0471c9f085a4287e518e353d3c9220d2d950a72c03629aad79e89409fe34caecf2166b7f416892c2730274da367e7c608cb10c99e2775594eed3ec29d47016b0ec6e9b98880307898259880c93bec92a8924ce1a4413a6e919546ccb4491ce46467c27c8314bb0c267d30f1bcf0a630271948fcb0631ad1b5ccaf3f7cdabc9b8e850c9b960820d4ef8970f3c3ca84e2d1abe78d5924c1f080d179611d127f99599458b75c1b0e48af60f1040daeb0e6deb25e10d55cc916958188a62eb65619641ca24d1d6667088728336819e0bd808129473101982603d19c6adbac43d11b81026026e26400b6dcd7e0548138b89ab1ddb8a3419af63b0b8743298e4c987599b7a722c41810ebb46aeb9900689bed4044326018a79e224a3a7bdd07228402163398287330751bb9ea01652d4931e9b0cc335a21e2ffd7b2398f58b83d23a27519a6d9843815040594ebef887688f9526354de511684dc7bc7159184f7025a732c28719265163ba9fa0226625e33032ed9a401a6136b9172ce38e2af9b904c98077322685efc3f581858bb2bb167572ce55bf12f18d7acff056fae21f3d8574f17f398f3141fd379838ec58416205b92ea906305e30135560059322d9e359e86b3cd0bb64ea342f3235ec59c3cd6033482532d0ec750c1a6544f8daf98708f88a592618475412dc607bb840515517c049860c87e79c6630c88865c8719a50b3c49cf6d3bb06d986b6cdb14c87196029b24e90924b531f018a65c5870d40d354e148513b8544c6a5c87f209e80d2d6e2e60ab0dcd149bde6b06581458e3f59f8ea042e87c1b2009cad3a7a1f625c2fa38860ec00519f22f71b2b92c75f36001b2ffa06c6755cac0c365c7bbcb74802e1b073fad804a0e7e18587cce750c32f01455be448bbc33d49e57512481a7ad361262570b99a6b63b472f012894dfb1f24484c9b2ab01a90e20fd6252cc5f434f2e89efded3d01ee3bb039f385fe4528b5131d594acdf164d6330ed6e33ce1983ec46c7ba71aadf25e7032e290ac047b37899fa8d87dd0e73ed2db06f613a3ef194a741186b12c5a8f9bdbe5318c060320b98cf587b45096398b5d713c47351df2de80d639dd9d257715c7327b989bcbd825529cc54a96cc3759e90d09b7057d8a89c52a694209919ececf81f082608ae3e1aeb35055173ca5394002bdcf2b748ef1cc39a714cb72281b2cc92854f1b60a4f3169938ad4e3cd484bb00f0c663599bb0fec45f9b7b1914c42e513699214d4c37a340a46c8f4ac64bcf8d85c551e30b19f48983c5fb1a9a4c984dce92763c4206e0120b8c0c4bea97633a0ffc76e675e313e1cf438b0bd3d5f84f0126cefd8809e6f3c2069ccfc00b931abd5f88fc13288a56d80f07d5dbe0cdac6661e92579612b3b7659794f3b6ea1a11a5549086218230a1126ec742e38a7bc22c47d4fbcfdc0e7040a38bcd3af055943b3ce00e856e295b1f018c224d194184d4ad33375259d431e710e988584c103678f069a86d287516cc51487f8673ef4b228b3756b1dfda5446448b82dd2e6dffd6bdaeb0e3c5d60b50c67af917ea986c58ac63dc752e4a865cfbd56b11dde4eb31173a53262ce2d4b6c948f492bb07f41bfb1e3374b9984f35028f83a64c86c0b7fa35cf8d6713658e3aa086e1a74029b24b8f3478dc3648abc4272a139b9d3e441cd18a64923e76a43a0899a316030c88caef5593784ba56c319b380cf74e83e415abd45fab66c319af806086716da4ea0e8fe72a5c0f7ac57f628bb190fd41af69e31fd802883f88c9304d980f8a0cefbe87c66839bcde0460e6a94f09c31dda364a71be47cd2ec38728e9de48ac89cadb723550bf40061c40a0dd2db58c8a582f712e2b80cb03c2ff6b1fe586c020555b42581a6c1bb53dc7edefda10d5b8768f1a0f0ccb04589235c70262d580cf3ac45133ccecb9fe333edc2afb011908a5d24ecbf70179c958ff1341438cc3862f8e19c0aa50679f14ad72486cc752a04707c1d4e2b1bb44c13ccb71213c8585cc5e55a0543846001c19d795f9cd72923ff79514ef17c19c396aea52dd92c7590d8c7283f70f3e6d14f95f11cfed137050744d22b867025ba898674e96e6650fb78cc252caf4ea4a32a084945c70f49c4ec5688214c85732b418228b19ef9bf1c47bc5745112ac9674f33fad84b74438b3f492c928ed967cfa41ff94e3a897ec396544cb1129daf24ecd1a431d57fa171343aaef632e75e17fc50a2b2c12f55bb64325291651e68c73f00b90305c300ffc2302920f44c7927083a0c9063a2909348d31021b835ca5b8f0f230c3da0364a727a899c78c0e62379809fba6288730ff95f55ce12e1d948e83ce0c81ea819f47852aa81a7140a5a329dbdfd9bd13e30137cd9067073fbaccd5efd124b1843a42c5a7443c015c6f23185bd498037f6239a5c7c32cb3729939a4b2c38f2a9a27e30be4aaa2b09d4c0a37767967bd311c68a31a4c32645710059850ce102561b2e58bdb3c611b78a907c0193386a8b84c7bf0090f0cd1cdb66930c76bd16a76a524b30b5107ea28dd92690063192f4435582af79f49db89b93830e1b7204710e2b0b76e29c5259904fd8b211539278e08bf0de81e41e602495217d03e43f2abff9a0e9dbf75375659d2265fbb292d28ee306732bdf98bd04c533a1bb0c6a5eb7a83779a40bb90087347ada513ed0b04ad806d3cf37e44364ddb66a5910425de748036d557537eec5b30da8e7251f8619602e2aa6781b7e6fef44d39f320d12dc2a945f478e2562f4988c6982ce25253bf5ad93c07988840780c21273dc3512d4d3061daec5e0b60ce078218867c8768e9f1b3421775fb392e8135647fd74ac9af4577383aafe3d2966b1793cc68171b5bcdf9854e77363b85d8425e368d70b680dd3f49430658c5fb591938cd01f281769c8dd4440c356a19a994716189f4877afef2e1024aeda755122dd69070b461c309b2c4c6cd76213c2d337563b6631ac1e4c45500d18530ddb465fa7afaabf321900fecd26c718679703f491f26de19a6ccb7d973d93270d4bc8fd5c78e845f73eeca3507697737eb9abee1d6e50335ad3f1659a229a9d7c430c0618d79fdccd743f1a24e836fb3af7f028f006226512d35c85b4f3d13f458a688d7a64ce684e9a3a5bb11f90ecb9ff2a32ccb47082ee674994b6f10499d11eed0677f5a19bde6ef5933b58f9855e19806a8f9c4e71af9f3d838628f35936cd9c3e89a43cb09b86db38e4f951c26a6f64f9bc9eee444d15b496d746557709918a8bb23b3d1803d367d93719754ce25a6b5c091ddbe6e07c91300e9e7da7089188c98f17b106178ec6c381762f00cf18a620bc6b1fe946411bbfb0802640c0f9f9425463e2718b24d18e3cae12fa8c14c63fcc097106889b1ccbc8358aa977c818c1d06b6d26b9df6fd4231455dcf9fa0f5b0d91b45eaca350f0b850bb37c57228a8eef79e77603b04cd721635cb51cb9459a674e5a8a2b95933495b49a35b32c01084082067af05ec811fc9119acec45e4feaf1dff8ce03ab54929644fbca63b792ebd9769c136cd829bc489e6c11386caf298195632d50ca9c6e99b3c47dcc1a617e0dd1b0f0abaf5c25e60c173c00d2947312770bbbf30e721b73979cc7577cf80d108b32e5b3e914fb8548fa7e0182fa615df1191a6dbe6dcb277b1467a08664801988d9ae7016fb7cb94bb203680fdb0721e50535fc32c5d834a999a8b6452efbfd14e394f998e4b9486bb2a8fe938e8533c20bc730c45fa562fbbe9dda4e1c6e366312cdc6ce4c91fe3ea77fdc288556c2cc5d66219f868ce2b849bd697020f1797b7caf2e223f950d6cc9821d561130a422c105a11d6df96e1289efcd1d0f6a8bcc13648df3e6af13e050826117aa888e2e4f76f9a1d6032cd4945d5da8fc3d2b469fd22e32f6833759cfc44a63740fb50d8a2975499264cae739f4871a9a77c756609c284c4cec562385595666655926c1fc46e152195a3a06b29354ba14b7c6461750575dbc5f90b12b21cc185e3e774184ea285f5adbcf88e66a77c944d72c734369f70da21ea1250939fb8a2c24f9dc56da73217af9cd8c0e653740e93f84c4a26c43a35592205d514c07d02e8177253674e14612f22f15fd73a4e607baf2924187ab175de04fc5678b99cee1a4067a03187fa4c3a3cbf49c6e5c6220b0c26aeb272c197ad455603590ab88230d553c07088334ca16a9a124e8ffe68745349bd3d7b3630d09322291363b24d79cb61ec191c4d7ec997d3dd43214f935809eb484807213798458d23fe781380e93450ebf2a9da0f65db7795d04c84dc37f06aaffa0600af818854fa40382899cce946807e9a106dd47006419bc9b84f213529809bc7c32e45df81d617e28393acdc134c73521fe5946736f34bf06cc43ff6799b89f467b2522607a916e07d8bdc52f0d04074e5c444ba9c23f731dcdd668732bed2d682f80f9c93cc8847a007106b5b56c865e34d49447a9bb0fb8c4fc3ed827f51c8f1e24e383468aa265106f0c9197850b61419355cea14666832abca23465f63182d3144b54c37af59c7f6318aa0095ece378123193577eb5179db6c883174e9abf5da326839724c9b0260ee959bbef8651062c9725f527f9670181dc70e4f581bcffb4456fe95986afccfdcf101089c4165f790d307f3c2c13704ba61718f2242dee4cf460a85b9810980e59b6a3865dd429aa0978a40ba7c44b5b7045827492a318acd30f932243ac5062d73cd538c68063c85d38ce7592c40730bc1634e6706daa33878a6fa961686cce8ee3126a97b01651b32c9b63c8e208718b58e3a4324501f8c812a22980d9d91256502a951b54adf4e2be83049ce2e6d20c3b69fcae83cd68d84e8e300e327386594751e43201137ce21c74949de6134f26a94ec987cf67f228e5993c8bb85a505afcff576b884de904205a1862990b2cd6e62c81b5958336db98629ab083d8360618828162ae588ba2753bfdae797545b20ee9a55239ec2e2b9b00d06a5333259d3d4c6ea2e1b08c84153869f482f7e46e91b16dcff69cf577093e1df06e0f65bfd73a66d25d1097550677ee3008a78b4601f2993ed7c0b0699b1758ca2a452e2bc81607dc31615124c493a63a238c33e8358e934ba1cd6f36764b136dc379bb891e72ce2a603213b30cd7448d45398b674ffc7219940f00d66d53038b106e633f30e98e942fb3330cc1b5c4eb34dbebca26e8217c7653de8cc81783bbaade7b56b8f995388ce8eff109d9c1d97be2fdc5ce50e36fed9848649427dfbbec9ff7d49b2fa5def8e9d2161b9b6b04b7f551a7bcbadd756cb441ff38eb388fdb15c74caeefc309e8ccd4e85ab9ddbd6e4a367929aa5e49cf619c4d46e23a7319270c13441e01c30ae62a17453b5e7dcdec7d086b579eeb34f18f31fbbf90af10a1763eaac6d6791e1f71d669d938d4b3a46ff69e019dcb75ba8e918654ae3c61da38e60ee79abb5d6f899e50c7bb3194f5e237cf9784cc1c08d1d3fc898601f3be709c62d826645b07bf3aa3bd9110bbcaf87b297b2a7f684d110289dbde62abb091dcbd87ae17dd2088a1581be784d13daba124d159c725ef50cc556041866b9ebe64d33c605af3ed11c03e4f781bea11c51800cb8480c663c82fd988f724bca346fbe60b8cae60ca7badd7e94e41ec9c910be3b79a949c841d14efbac788e2e21124f4219964c4205be454cefef3191b9434fcaa712209af2963798dfc8ac0f1356f9ef086b7bca211804de27f777336b972649973ef8ffc2aa22bb19020f6346246b396bf54f43a1508c343c5be46a19b165c3a2801841cdd8602fc97f85af4c65e640bb55659a32e0b90cf867e23da2662d3d12b736a9a81cd0356459340e53240b859105f205d9c288deb884d576dc1762406cce7012bcaf43ecbd18f6496f87dc420de7f6c45d27108601edb8e139bdd75c27c6bbe66d15d0cdc062a3b90d8ab23e59fd33680eaeb78ff9ec8e605f380fdab2e2b07d15b6068268f3b0608fbc641f632a4e6a86fb2efdbd1cd20b60ee9906cc066c3a33cb41cc7d8331a10a45c68c71deb80acd6fbd2534e6ffbc689301d4649f4f87c250524f6faf5568bbd5ba66c61ad32872c71c29d90b9fe93390e0d774dd07fd8e307eadccc3cb15899397b2ae3341baeede0f2d19e3027e5bc1af70e48e971796e13c9aecb858b4833b6497fec935efe0286019136c19b6893b9527a7f6ac86d007b6dbd3dace24b707764c6ac324fbab0cc4a665940388bc967473ac5843f445fa7149dcef20e9b651f1dcfa3714c6a02c2b22ec6a31800b8456a21fab230ce32dc3ce2dcf6e2cdef4d9103538981bec3584a0974157f0d89f51c2fb619c60da6cc12463bcde4b70a53cfe8f01ac04230832e58fc1cf78a299d09eb7665d100be582adc4f1a9da2678bec1bd50e479374c3b04dc541ed23a138a13c82c261d8df2257b0609b8de4a839271b9ecd6646fd91c865b6675d385358d5c4af03469f24a04a60c771f4bdedccb106fe39ae66eb0e518635c6462ec1be0c8f656e789138dff4f513e4ab1bc327b015085f9e01fce9398565de56ef2102dce90e7ed62cb8e6acc7ba51380aced9742132df0b5b4d7352b9fc10b6cf6871b384660acc59543c8c82987c5eed01a0ced2af5bb1adc2a03637e70dc8366a5f71b809a64c076379ebfc3e466093b152b66d99d18078c04c1177d3188f6bee3f3906eb8e2673ed855c0cfefdb26b9cc3f46b9675199abcad69291b5b0594a6645e1891dfcac0276b1c79df64823481968dd0ab66f62e4c8e2211ae0e6855a4c9652b121cdf6b94e181401caa60b1e8aad2857fe6364b0025dbfa57c9d00680067ea1e97988a24a3328d32d5095a125da5c2a1f10a8872d29de6862042790f885310270343c8fd226099cb85d18601960b328e22e71a430f9ce800f4bfdbe0b486c803da92a6796011221bab65146b225df26c909d6931192d20a7ed406659a86671a31ec9e8092db062c7b86d79a605f9ad8005ae4e1eb0cb95003a156b01d24c4aeca3e152c504208ff82bdc878c54460b9b12610110770179cbe0602b43244dd72e202d58df887ec6746bb8aa1e3ee17bff3c8a06eccba8c38ddb8eb06659b04fc46f60519e0fc26ddde1334df9cf9021424faccc701534e8e0efbe24e998fb14aaac19fc09ba86108b25992b40e736559951129d31de136b448b9825ce3789c3cec1f8cf3451add33f6e212691dfad7631209a9a2c226734a3a15db76a4014584deb6a043907bac4af738350ae6858ab82b31531d4ffbe83672c6ae8050f3c092a0820cc75a40a8dd1272767a9488a226e97b8f193266d08d42bb58c630230aa1ab3adc26d2c5dcf3bbe4d62ecf8ddf9e6846d11988f5c451c738f4805dfbbbe13c44430765cdbfa4dc9679a3db76b62e14c52b68706ea6e5c675942cd85779044be3cdf52769c046c18a31b012d3be49ae24724f3a1ad0c6282c9cd9bb58648f299b5c8613737058f698eb637f491cd09c66cdb2078067e3fd038e994dc8076233b370cfcde537118abf8b1ec16d3586be43fa31718957d8e2de4845acd40771a32323d65e6f557b4aa06d3aa11012f198c90c4b7f63b43d0fca64ef32b41aa0fb604bc06dae7003bb3099b2cef37208fb0d88c22afb1b66c8a061527388ea76049d70fc17b314c422caa55491fdc761960ccd2c649f5fa8dde4e81243fbf1c025da64c9224a6320e79f43499246ef680fb496c668362063787f8904ad1197ce378fdb234703d8792f6df8d3e086f73d2dc94a0830cc7e3115e2c8651b698c84c8410646d2f3ddd0a417833ae16879ebd027895ccebd3f2cbb0a4fce41e12830ca8af646f09f88b62cabb705c314262066ad9946057b0e10053c68474df760abe63d76556b54ab05982d15d31704d752409e326c01c548234fd8434a66dee98b96c994299860a108100f9cf747b77f60ffde41b022d896975a33801ff71743d8f8c1924fc600c1f2d25c78cc09b24d50b9ead0316c87500a3a311e0aeea9072eeb00c06d40cf8074669e43a8216edcebca6b072f9709e300f782905015cfa6f5c33faba07e4b7a1d492146106cda3567c8e68333beba39722073fcb96d717e93c43d31ad233c37e29ad68e40f2dde114ad20ca189943ad82cb2c4aa99fc86265cd9e529bee8ea32054c17861e23b2190e498f772705b949006661a55fd8777effb76d99068e12bb66990c9fcef6334bf449dc168a7689ea728f09af013185dc634109216950e2bc4821dec8661e6f250b981d83c3305bbd25cc2ed74609995786699346c5a989e7a4d13387d83fd51572cb2cc6ef7e4345a3ecc5e676d4bda20ca9437a0358d736249338d96c0191342fded01c49e76da11f09c075e3e9fbb76b225a36887a168cb4936c5b11dd9f79a3fa46dddbcb19e218ca4e2273c4e51b3c5514d4b661f042c2ce11436a4b706f1021555e7dd0eaae37a6848ac4a5dc08e4958af01e369e50d916b30478828c43f4a953735d98be813004badf04711c350318d88ce6b190b2dc005e13eb0a91162cd11447e21402a41579338bddffa05130bc8db68e0163431cb63bab0e1c20b9d927d0c43099db246d1f81d0de46fcba91f031d2e33c6514c87c00605603fdd0be37a030b8b4f926ae3347b5255e1f4ab10309a1e46c27320e8e2cf706f2013a4020225ea17271672079a61bcad9a08f00014157daf54804813cc286564ec962961aca99218647cd2568bb497e70eac4634a5a7c9da7ef22d09e7e9fd43a735820a1d7776b5e0d0df9ae2e8f18e0846ac7d4e2fb5c867cbc3415767dc72cbce8adff3a646fbc5359b21aa9179b521891b24be912d272b16852b2f04f8b8de37e49bd79c43c22d1f7ad59e64c710b7c1b386f9261c13341ccd12e3bc67dc1bcb746af41f1e10aba4e7ef86c1c5700d59cacc7d6680926a636fb3470cb8dca7ea79549ad5d4fb047202561fa28d1b15a5cd99abc071a56aa72530a1f84c8cedca911315141d260433c98d08227927ba2efe44dc1e358d178d9d0245b3f82d426aed83212f30c00a21ef1365bb90aae98021c1df4460356a4c32a2794a3629c658a5aee76785cc166232a11da8526882269b823c6a0276880c251d400a3a23303f26394bd003cab2ebd1408cac5acde34f09110b936f2b9e2580943460366d5a41b090505cfb1a78ae99c3901fcc03ea1023409c2f274326c18b16c4f9adcf11204854707301f8438ac059a0aa0875cd714f2527c1114e29b38980cc144d96d4035d5e0ec82cf0d0d882380724b425ddc40f768f184b0eec92319668791e891e39811886c3a3a10c49c639f0548f6be4a574e392b84c78f22a62c6800834e23204cb2c9a0ccc6271f0797ab4076232f8ad66094294f280a447614a75632d2d786bc1104c39e9cab19338e35c973efdcb0e4adfa6ddd14fc5a2f6712b80ddcf3a952c83988ac6578e8e51cc8f76910b9ed9c2c6c5bf6ebadc774a3a22189596f3c73dde91a7de7107de83dbb276b9368e5e17c1e323999200ca66795567489a864e2725c409da1327e1cb0ae1c4ea2c9a2dc95dbee0755f809cc646a6ae9672ee4c924fd3ae79d2a26cca3385ce571f77c2aa70a4ae97c4f91cd22adbeba9be5d834c787da98d7fdab27285185106b0cb0866e4fe6476179af8a5a66c23498bb58374d77f3b105c44ab92e9364d54d56c6638e9b80f564068da2e6cb151239194d1a20d60c8b7a8a2862396011cdccda53b403a55a221dd16a37c084494c73e7926706e8ba00ce26bba650e7e774ef3687f5d302d1e67a42b44d14692e5522583a8c988784619550a94c7916509f3acc4e203489d45de9752b43840dce54451aa3bf00d111d763d9a2cde292319736c486a6b147de54f32475d763f048ff5f309c9100dc36d0a905142986ea0619bfe646ca127e8902cfa1a09cc187ea5246c1c53f9dca42d953a4d14f9817aa24df02e92eff62fa95cc2c2e8b252d0f963df77e139f78d9a8e7f788b839c3b821002957904c16a0ca00bf83a1869292b4baf6f99e1ec28e225293211845c81c823f9b707dc72227d5659d5044ccf18fbde59474709cf18dea551d1e51380d97c617b4c215da4ddb68e484cda393f3221124ac89c4130926b4244cad62b239ffece17215c34de226c6c33411833d531e9f9d36440e9709eda63d866074bd09cca4e21738822b9be97b5afdf35f362d73039ef9a96f55781fbf810adc830c849560bc305289faac16e334a1a828907cc1aa138f98ee7a204f89c4f61e2a898909d68f573fa4628fbd2fe123a891cf85396b71fa498a24e66a9d52d88525d37459539264be71469040c9fb2a39df18ce2ce1c2b1a380384e4fb0cfd3d82ca45601fcad409cbffe37cd744608f20dd9e158a16a583f5deabfd0b314d85e664cbb27a8954827a276b86beac02e7af802895c22652b8a304a30409926d95ad28dbb2019301d8c3334a346f5b04e8b1a70c911ca796be8218dfa64257bb9d4ce97261165894031e5e0b229fb78858117d294324466ad734fdc49867053c4e9486c0f0c6809796bb2041fc02931ecc147babf5d1c4aca0be52d77f44ea27a09964885f60f3a0027f34e83b70150aec1d00f3fb86b4b12323531a7cdf32d874393040cef9833da12399aa3476a8b4ce8e66bfffed1c42871d6721d90ef1c666203a01cc4b14b991aeadb3aa233c73f26cc40973b9125ee5e22d933d699270609d61e4cea40470be50c358e3b0fc3f1165b7ecc724fdc83e4c58410c00fe0cf87ad49221daa3f0715a313977fd33447b4d5f45907039fa9e56546b092a4fc85498e310d0f4a04e1df0ab1188db8bec116a89c914947a71099864c0375441d986fd87d5bb502088256d1922dd30cb1d51a8c3c459d12595be33c43a66632c0a9f6501f1cfef90b9f217090aa4b4da932e5066059a88bbc87e139a2a481e43f953ac522546b0f31dc6d5e70b906f16e4a375ea4df834cb2c31ceb5641e39513261da75eb18762cf5c46be3925ddc86cf4461c93a660f2127610234e39485d66baf0c962d76299954d268967ed7c25aacf4550a9f8eb146a93f59326b29c122705a4dce3553897100fb827c12133a11b5ccae3093999cd6fe47181fca64c23e7a2990aef0e392828a70e65e43fc6947cbed6ce2f274eed56799fb5a982a7ce3469083460030e684bb3038aa0dd63237e3d747633fc1b23ae0d543ba3202bcf2c055b50c2f8a73b7d2cb8ba17f724b39fc56637e6766ba09c4749d48fff9b1c2fcc36283d654cbea228b3a8da1f4c811dab8b07c33b1d7119623471be35213c867c81dc730850668232d358d64c4fd221bec05526514aab25ddb0ccd4a1c9b3edec827e09fc0c8a0d64f99e454f23f032aa258b966726e8a7b9e36f330b91158e4fe779a18a05d837147a149c51e4b9575eb39df8615471aa19c5ca4ddee20a69aa41a7b712510ac1bf35a6166b6a69b21f771a9c84fd37a8818d11462262723a0f43b06ee90f47de2e61ca208c93fadce2b418660457823329e48946320f29c6db405fbc335bccb7fd374ba0b81876aa677c1ea57d8009712abeba1b686e3f07f483d4f38e38a51de8a485fc7e6b1525ec17298862b81492290d467dd71c094d0256928cca568953e40ab43e409720e02635e71a089d8bdcb5a27a91c86a4294cfae0c04bca6f831249c2ee5511639fa02ef3e31cb00c8c9133119d2187b425695c2c59a258c4ae93c15c6be03d35acd3cd7f3a32b62984e20d1438c02a66e61d461031dae5470f6ba268d2680beb11a799c6c227de50ef0ee3352d3a0cbaae5b6410ca0921cf3d055b29910e26bd2b147d434b73d513443df704312af4e01cf11ab3b7284e8d770637ea472db451780d469049cb76549e3664692b45938db30b007519a09b26e25f032b1de0ad0b6684d75ed67e34cdba9d84ae0f90a310d8cd4c876833cc32766a628ecb4d75461769ce8f851cf94c43f099ef6e736bda255062537753984882713b1b908a1644b46ab2992eeef73243524dd440b3bdebb94e376911406198012d827407196c29698c18abaceb9663770bdfbd85ec624ad1a1ce4a0a31f90e1cc76df331b4c19a468b62473c5b9c766421c314c70e327330588f7acc12449841d664cf2f1d7c4660a3ed8ff36fcc6385b310e9ed4ae01a682df4fb40323c7aa57401942147980db83e41104195b95d882f6869023cc752f2b6b0ccaaf9ddf0c916944d697ee9b9dfa4d117c1953dcba3c06bf04c8457759d197b281b36b6239b72c5c3a63653a55163aee0de149e8fe24f104f17dc169781e6a7b0d7ee6383787f9d1d4491c285b64801c276d19340eb79a3bf3d9c98d3ec9be5b99105c4b234db5c289cd57b18a7c1f87e667e19e1f960577660aec9d4919b0690b91d1f236ec1285ae027e3f639196f2ef19e70b706a12b344410e5cd92ccbe96a447d86884725d1c388c9a3488a82d9cf74115a5019fa4fd96d4af19a1ecd5a35cf2486ca3f900b9e5c82f62ba13ac4321c7270c92a160e0180587611a8e4764f1be251608c2aa2ae40ae31622d53a6ffc624461ff86dd76582118e4aa3e84fb20dde08d28a7e6b806414f4a541347b5b417c9c77619558d2b19715308cca3e8ca6863c844620f6230f3ecc1f32471bf6ced14821433ed1cbc9a65847c9f90660e16cf8b20eca24a5be34cfb6f22b3a22f0d7e4a52222dc354c1812a01e15cf97e0f4a3b0d189733214900cc3f5f38319d0ccb1a407e1de088426afa6a0aa0c75dc33ddb94ca835e336eb9c6c82fa4768219e8cc4e2578f7adfc1cb34d0c124e601ef2d06ad5897fc977859c60c4a7a68c6285dc6b526f89290e8f7171f39bdd5640e33629721760c333d09341dc58ff225de4f2a66e17f032d71454d36d7b92c59aac266536694648f1ac7fd49c925c1170999e98492b370a729888f52bab4d989167495615b93f094212e48a84c8225bcb958909766e3b3019abcaf7c652d914e4d2bc0514a7ac4ffee87c71a4f9ae468364ba5c64aea5741fbab982fde781b94b386617d320acc90a6106f5ab30d1af614759a8d826e4aeb59d40f68ef17ff77f10a5068760f83dcc65c4353039df89a723386b28a46bc6f6515818ee4f71f2a427f8ccc552b99df3c59a365c9aa018139dcb0f3ccbbde75785694ae16893376ba13d04de3069b8449839fc39ab87aee4653760ab8db44e946b5ef74b1ddf0f6d1a45992660afffdcb820c9136379e93864cb908c714df3c07678b8f81a075b06b37b8fb4f37434d3e5ccfabb96a3512d455492262ad0b956c56f095fff014a16dbebcbc42e5d56d8699da2c07142bf81cd0a832c1f345c847568df4208b4e5d33b8e8a83a63817610bccd71ec2e8371298844e40f05f58f068dc4a4da893a9686243510ef987cc7b0e74ad8a3d1968eb1bc0ddd90608b6dde3ba7b2302f99906663100e0393458d0bcb85ff90686b31739eccfeb5e13cb1a9954d64a5910956d0ff0aa070bca356f7577cec3ee44126935c8ca2af66e1be80649e605731f04bd6ee3b251d78e74cd02e0e1668cc92abcd9b8ea906e28109a85f84514fb2698cca5fea7379720cebac267d96c5a42954121f54930801ab7aff73792a8ce85521c45ee63592021d93ee868649868de799200098a18e28e11f947851c6f304ca5c927c74fbef5db2f4b0c2dbe40c444ab965f2b22354d6b9352488ce4d6725be9738288c3c148e37d93a4db1808df9846843b0d0d91ce114c37a05ba30028da31f6d8df465c3a60119cb01e326d9071daaab35b73ec25d60ee37249d94997d873681f8b0630c630033ede045613998b4826a247337ab00c4124136b6300da3ee10034b99c48df33399f296c1e2639e398df18542a58a32d3a4ec1eb2cc1c5d5f48e61885a082e678d81a1958772a1e55d39f2eedb309f42e69deb0e77ba1f5bd7127a0aa185f8b47231183fce76a733d20175d675bdd4d694f8f162b3a758441eb152bea308fdce33cf7972c892da89a31d4fa403f336c1a6f961fd57407309492b28f38b580d80f43562d484d97c3de689b49d58e4f143bae5a6666a36094d5326f3f769cf187ec5a0dc853669900ca3f5ab4372612976a9c8faec1662403c441cf28cbf6fa68386d9bac8dbda77047bb4a930d912e00759a64ef9eed8d09198996c793751858528176c528302ebcc7cae2457fc3dbeb39549b00fd6656e21971dca25877c270b5d46241ab2f3c1ec7afe65697a04d16de7d9b345f585e4d222d9c3884e17331098da593247a1026ec7764792f9ced9a4dbf23fdff1b66952511f3cd94fa2c01271fc9d6b34670063dc4d807a08ad5da259177ae40d3bf6aa7a26d841a6f0b66143856e46ab2cc212014236218221c8c8cf451965851d64cdb208510458671e5418b10c1e458c61268f9084330259cd1240e423cf1b60f462fa30abe0888601b4b8b9135440f57658b8a704012081364deb2ed55ab7b57360c7e54e9f63acd7cdb9cae0c990db67f88a09f8aa32a70a135df6ea02995d450e05867a998cdb87f4c1dfb08edcced2755f986da8aa0779b32c7ab230c9145781432d902db818c6aea2eefd605fb2afe91eb9098cc6621702e1e222fa0ed1ad34d5d6617e1d23dda0281bf919f9d05ffe36239470c79f564981efd177c4859b6b13e4e4d969900ff4480e3591b66841d236f7bb6c08f251508baa3cb2424205aeca6c0d0861d1318b36f997334b9da55e987ec8871449e4ac1bdbe2fa3cc115fa9cd2266da6a9ba050481f3369b4b6c3367442a87029a36224e15d43f969821fca124d59890f57fcec0ce7800babb8af30e69e6c877dfbcf67371b2a35622923d39e41be52912b0bec9fcf141322794309ee5e0bfa006c91418de89f91fe6ec03a3e7a4c354a36d95e3fc823521a130109a25ea3219b4a72c6f1219b108f92f4a1d15511d646803e1c918ce69c23ec6b358d6e4760cb568797680039a28e52c7a27319db52b0625047fd80ddfc274eba295c3a6c67929a0af2648321c9180b78514697b7c45faee463e4cd0d2667eba1f9a9c238e708db0a44d0171739f677d34ee4337d164f8ae4dfa0af1eb103464f9b348682605a7b627db36e731602ae5c59b8058b74f2084767410f11cb2ce39fa1cb9fdd4ca1a4ab52fcc18631bade6ddd676127c2ee03666cff6c9a44e3f54864f03e848b64ff143e40f358b38201749ddbd01943f842cf75ef0904ed57a47482b479be485ea43e8c065c626d20a9c6c19672c539b00b5e8d0c31879a349cf14ee9c130cf7319a5102249a3ae99375c7d9caccd8a0bbff3eb4323d798a88fea286b472a5d2dfe2156611889bee3f6a8d718952e39fd9b999800dc1bef3c300ca66936d3665d9f7429612bcebca44971523bbba5b9a6088fdc69ad9251905fc9206568601d699b7da518748428e756f91d3b869a34c0e73612d9e42607c1632163e6c7035b001dcce4031312089a6e494504a4973639137cf51e3dd6fd75d6eb5deae14528c100a26ba2d65eb3b8cd9762819835f759cc9db38a39dbfd9109fb8d090e1b670db2cf6be27f3193d9da1e6a9c07b8bc5798732fd94d7cf54e209f286ddeaa42f932cbaa47896229712579c5d243b869e944f0ded344dca64dabc1f0e29c6514d05e9a52e2632da8d347991eeee731e68db544bb655b53a54b4324c1f76df018696a234db90460beac94242f5d0a11d9a480421b0a950ecce28d2a68c149effaa5a8c38d6e6c3e33fbb296c89e46c11bfc6da47d1261d90cf00e293ddcbc0dc97f70313e5f9e0ac796317771eac4f2c5d3907c2776daefe06c9f6e1f720cf1924ccaf731c264fd5e2249918cca90a73c804a693e5c830a178ad4e2a1330c12ee1852b5e19dc7c3bcd8fe1ba0da89fe1b74b87a12610e5fb610178427a7e6aaa9f9242c35955078f0c0b6d419e4ca1c84d493e4a996ee13293064746635ee0da27bcef07788b54498974131fd215f68516e618d382245267c49a7bccade572752fdfcf70eb6b124ad4fefa251c3c8e36763dc9fe2b4a56c59d3c481820c92ae909ef2af983708fbac78375a302f20c72768bdb0efe8ecef49e721d588e3b703e5b2449e63ab306b1d06a61a167ab5e429db44630b7003906d32be458ee78d736761a86cc1c57193b6fa0d74944d913eca86e41384332d765df7d8c8af6874dfdce3960df0ee655679a65f60f13dc973fef6f55320213cee869460bd5b8b302d11b409e9669edb6267e140cc82b78cfbf71db314b1861de0107c85662998f5c1c72d61984cf39cc8810f2828646f48c1bc0c0859d11751213da6290e1a252fbd6549b21a1dcd4ee1e4751288196ee88f989c0f925411b17c8fae960a0a65304bec4a37ca91ec1045aa0bc474c01264ff64871dc7deb91953a40bc7e3a9587409b86d601cd19cdbeb181236d38dd40a3371586158e8e6386f99d883764b1619201af94fa349b80fb78508a03bded802fb036658ac32ef48479ac4b8c86f5ff5b512efc9217613db311c4ca6065829ae7fadfb1b929dceac893697d9bd760c008cf007afe1a6f8928a976bf14c21a4d3820ed035b92a364f1bf1dd18c4092f847eb62d98a658c71eb8cae18a4f2396f10a2adb44021c5046183880329edd667a70c6909aa9490db5338092266553aa454cc68b917547592c49f320ea73fc9f04522536b875c3627d1f314c346f7332e7238bce517f5905dcf30e7375b513942487721fa49e40be8690f95e964b1171933e4f0c6e1bf083b856b663b602f82e895911e7196c8216463983ace5b2f00b844cda26ac80f7cd31624e8a5fd185069825511d61cd77e7d8336e4dc5d8e32324c1b8893286cb2b4289898c30380c98395ab1f7833e69ac78e7bd954e0bd25eb3f6adfcd0441666e38013b9d3efa6b7b5d1d3013a148a9e246123c3b3b18328f76e9ba039d28ce5e381cca446423ec9fcd71cd30e4c9119d80a20ad21341f22ed9b3c3845177e113e9587ff076124e9794e80469cf9b12461bec31f76c9d4fb08bb2a1bb070888650c53ab9b8befbd5e1be4326f823a1c9be9b0528279304ef12355d31a70d6315a9e439a210e0c600e15e65ae84a07ca21cdfc1608354abe12cc4914d194e09bd542559bc75e81fd408a43854c478137a7f73cee15665297159804492b92aca1d048fdcca19a069d116cd9f39cb7ad4f90dc56d86ce3b6d3af00940f6b2110df7d891784dd27cd0a657d6083ddf55c62a758e0dee6e25a75dba5c260f1321bd7c106f2b20ce147ab5c9e36dc1944d0e712b91a8bd818c95a471f8876c673051b79de2bc90c99d3d932820606d8c6c2820a6aded0d061ad31e73645ba3565283382d26439e33e4dc7996894f2c17a0bce560c991205d3d3c3b70d79c9914422695ab1c6aaa35e3a6cdc6e6eabdbab488ea2197050a98f64303649b6b6e44641c714286de24461ba28074870c3128c91258edf7240a3c398e68c3d0ab8e4b445f444e7884e1613652c3b0df14a51ed90c94e52e81379abe0a65184807a84bd4f92299c27ed186e7db22edd925e6b2c28d537bf9e73431006d076f4677f8e8de6c9c3a11fe52d3e73ef09b06dc0236361a844642ee3e611f03f0ccd113d36a5c449c884dd0e4d672f86d8520cf1c75730b8714e614032d5ddadfc798318e198bcc44a7b1779c6da467fb04f19924557dfc8532d033f699012eded727b2c61b7b481bca73d733c8d62df77105e4e93f0c93291a8f92f2906fa868db38d535d9328bf8a2601c73813a05ea11b7bda58aa945ed8723bd9649df3cc80efa5cf3330af186c7e832cd83435b3707e50b62b1524bf1eeeb959eef85790bbad5c67827d9e81d387bf18372d2e8f4dd6ee21993cd6d58da1fcc398b7a5366371fdb66cb6a34cf5860c2b2299ffd008e410e3da088a36546201e101e2d6b3141950996bde486860d98674c3ac2eade74e192a5980daf1da7325b210dd96a798b7ba94f03c31937fbb79400b24cb466602518e957108da9c14732f30d4c1e63617f2456063e74e51324ac6eee2989b86236bcdb3d9d0bc887b6e0406ee9a0794cf1e264a32eddfa4c76cb1bca134d3eff85a62b6053324ce27c66b8714eeceb4be501d95e84452221d1a8d82cdf3653ac1fc606f386cdc3da4fa63659e8cfc48c82a8974c587225969bf01f52aa83719353cedb403e70f20fd523b3d3316cb4eed17eb20985002a41b327257bedd07b6f308fc6ce1b46990a2e18c365395e75a7587e79624f3d3ff8032838e28e4af6021dd8f24e51621b941a2ae490d826033523771d159059e56b3bf7914ae572c68808a25cfaaa18a81e1db346890e39000cc24821ca9587baef7739679caf666135147fdc0c67be22bd35a408c75c71bac1817ab1c313ea1926f9b12c99c8a5737af4d71a199ecdb569a94d7e13db7f58b29aa265130f3866863679084387f2004e3241798a7927157901b32f00e7e31ea368c89cac7158581b34ee36bc1dc0c9954eb703985c63c97d80709122881935881eaf4e590a4581b0fb27b63236249d227532f20e73ce03d3bb8f020887d82f59f14d8bd1730396adf854485373ad10f46e926f48487f827e20881c40df207d5fd695df2da8faf5b384194e51b12d4297a02e16e2cf2040f4f12e2b1221c70a5ee856e59432e033f5703126254272cc89a5c9b15ec1d4ce2044ef93e215e1e5c1a6a560f4d09e5e20b1e1980470c20d1f9fd96cdf39b39cb8a13a2350f159418712c91a22e9da70b8b30c9882ccfae47cd77d4ed87461725cd3c12094b30f926e46d341e1152609d241a99fe868072a8988f8ca2c27838968bd0468684f959c7ed43209fc8cf0061b559310c476e83a8bac1102751357751444afa32085ddedd88747e5b348db0fcf1664c81be256812c11238c117f1f6101059e28d9148d0091da2f22adebade0fd080599242e4efe20293d0b568c915e8931044257a265f97104057e35a319d5861996a0b78d60c1d12ea81a48568d209a1bfceb2ee3e45115454e6e773ab12c4f8ea22f43918ca6787d20b389984fddbadd90ca6041365111aed18063f8832fb92e0c9dc7a9c62e46e37709a2cece0960b4d66c90ee21d30e0089caec337401caed1793969b347cce2ce397661c9e72d033a77c1206297e6d9a4ea48f5127443878a2e6b6e21fa4c761ca3c53b9cdc15cef9e2e7defcf366ef1f3f502611c659fdb487e04ad1db3e9517f24bd7aa9b934e31662dda9060ca7ad0026d8aab0b19268498886ada0ca0322001dd63b30e0ccc33b4018d549ab842db30b5d462c1b052e10164e76775b32166c350a53bab9c62bae0a60f9d14a4d3302f0ba73b09774d124d080c8e35061581d0f412702fc8f61b71a13297ce7a020165543d85f3aa56d5b198a83a2f08a38cf9c603323b34e61cc55bf91fc58994603293903c25f61343906dcb2ec40831649af099f3641b4e4b6ba32d07a00b28e934d50c53840ed72c0bd7006259b2ccfab0ae699a8589f249bd7761799f207a866902b2e4c430f933639f64614adb3cf72c7c617d1b2e295d9af8f96aab14670e2c1760c31dd92f4107088973e1ead067c9355d886b449806aef6f67d78f1c4a9058af32f9cb709db3271c184c9fc31ff011cdd9f87f436326d9660d271cafc15c5e294c5120cac44123372898400ea9e339cb8b506633f5b536e62646f3187e19b1e45562a88896569354533df4a46827033a2d41e859c742e194744760c9d8bbd1487ef8bb825b4272a5755b05906bc46415686d325fa1a4032a9ae053d7b35adf332e7123987adc2ce316d9b75ca9ec01e4ba411c6f4ca11779c7c2f4f3309e9ad48689be98014ce10230c71e2c4ed8d070538c7542c0163198985145461a96394c9a6707238789144e67b93588244e8e22c99d52c962c726b14ec70f71ebeea902fa454464197246bc3b2c31bfe85eaed4491087a90209230f0897fd8ed02b8b2bfaa7764c1507a81eebf1a74df9a235207722afadcc2dc325f90e5880cc8fa0d6ce5c2281b527f816db8286f73306730e8845b8a48dd4cf3663d9b0af9f427635ac79c5ec5ef6904f99eed8923362ab8e6b3efc43941183e4a79996dc50f11b74b54da4488258f932b9c952e7027b7d882454fb7320df4e05c1b8071a3fc52f2e19d3ed676803e453e0922dc43870d092901ef2501607ac8e2cd31b24dbe7dd4322c94cfc0c81379fa981a4ac23e21281cca3b1bc2f44db2a6c20955a721a03b92632b40cb0d20e739a45e61df34331c2798ecb3004b94edeb28e5c93d07492dc02aab3282b4eef76def0d3865413e1953acb04a1c9c74990a49523a17987988258bcf1721a94001678b5acc62780e80a899122423ebb17b4ee7dc314539980e1b9bb0d519ecae4ed3341d82738dc3c0cfb2df811b4f48fcb88f6f700b319d7a70cc227c5ab25b998e1e54acfb9f219b50c54c8e4603e63dcb9b60e96ee7a326fec262f81084098e6e3b5a8815e61fc86fdb980655a1bbee54845926d3a15f029116e237608c9108d3f19ef27ee56100d25c19850e67ca760b10485978bfa6db3ceadf625e1eb8d4125f0973502fa0476370c14bf506d87c8298976fc66642a7b8af6ae8b20c1915e27ef3ae89e25c45bf6a121abd566c75320194fec4858300314c438106e6886ad003640fb02888a4e5cf221eb21cc2da2ec1dde4d492f3315317d383a4c606bd95124cebe40d60d604ba64c9542ed5ee4fbdd8681884592241aa6f00f7b5610fe4c5d0a1421be849390c38027d75ae40faa4e6f44d459a7022d3148c262cee25a83cdaefc400ddb66e96f027382254d0563523be04094cd836b0d900773fb27d8aa0728e9d14865b0e78acc67d0bc1a7746136758b4ad25ea3bd19609c451e45f70868ff79de1e35f610e75c208734e60827031b5b84ad00c7937af8535ecc9230312c0a3bdc28c38e0df444e43711883cd473f03d1a9adc060cd09c04cc8be438a14351a533d6660e144e9108ffc1132c19e2847091264b8f1a57c23fa8db0a1328c0914c15a63690418dee9c675f938f7e88b7ba721cc6fd6de0b81ff91dac675ef18a5f9c2e4b344c18c646e22519be86d9083382a3adf8e62c31e6ba0907c1d13a8b9086ae74bf11953856266102090ca23748f765fc5a447d463f515c4cc26c6ef3774279478791c9ad7e8c6e2201d2f68968582584b8a93f21172389b9dc867322b50179c7a8415ce3915246fdf51629049ce50f25cbbe613f5323723c3ca84f6543f61dae7f12ba058a828bd80e68dd0999d430628f02b119ef5541ecf89b5f015379565856cda38a1bd098a6547c75988fa62abf10bb8a27cde87b1d7cb78b62126222b886a6d11a234809677f25ced96dae2f241fcf03deee6b13b897fff7ec2ca736fbdfdad072419570fa08ea0c726c43a6eae12cd9cd561f39f6ebba03cee49bf8b38cc8e8530c1625b503c2bee53d1d8d5e095118b04cc0217b7d9e2f6f668ce23cf4290a5a5731a3115c2c12171157c1906363182892e948ff3f029e4b449e42d8b309ef597a13b9cc9627ce86e052727346e3e3402f3e5667e7513a8a3878aa16ee4017e8a023741ba551e919fbc158ce3460db375e8ac36ed1f2979e07e3c3ff943bc590a7ff421f5879157ccf60f49e7cc5666ed1a14dbae791b39c10fb57400b5dcd2aaa4cd1a47df06c81de61870b60b37541d877c8b207c9f03ab41b147d376793a46a25a27d065ca9a4661f7b2eddacee62716b978aaeb7fb68f7a35822778e9efd89a4cf39667ff3cc1c62565981af060433b5b565f9f70888c6a9878d486521a01ed90ec9659195ccf24e3370bea12a429f7e0580684f596be90aacc86646dfad1f1b76cdb931a19b65c4030241a5c915677a93bc47ec4489b051959415bce330e30fb1bf72f4a394cb1c41ba6b2d09b3ed212ed1d19df43a30f19c8dd400f61ba36aefb661b16c589f58e613f299b92cc8e732711a44e8e6fba49da0cd4b0ebab6113bc4ffc757a995d117fd023d9ac85666c17403814fe6e9a2070175cd1db20f73c0bfc6af7b3368cf1c4bae7ece999781744779f705496153b600cb0c402e6050596944c2f03c119309cf8dd38e122ed92f3a9b1bd93906e816d1a78aec8e224015d889f307d0d4efb25920aa363f3971491813593b709dc29d72b2accfa2041ce8ee388c7f81bd11976323a6634e8ae8606eeb92d5c951836963e72d561cced5615b54ffab7a38b9f59991464b0228936c471e20ea384789f08cf0ed2c57ae7cdb73c994fc4b4117cf6ca1827d1c693beddea4c52ee846d746c607554854c4e8a4769391d1ec4c8f7af22ba9aa59f715682d447fa47d1962ccf9658871068d274653405bd6105019b0913adf0e70620782017846b149af971f33e43e209b2b8e468b1cdbace5be441edf3991b912ff3c041ea41d4b36e6d30cf2b7d05430e48bb6f591e20f0ea706d9427f8378b7d8639b9345fa36e4b96768bed6dc173bcb257d2b81361bf315a72dc39624699324cf7a6789acac58b32bb2c8193f35ae9a708fd2e74eb00282c08cc9a279820547cc728150e5a436ce14c32e588744a3e6492b965ec4162ab1ddaca46af9eac0924fd7dc59ebd4edf785969858dc67bced9124ce08f58b613688c30e80e688c9c648eaa6697a21ccbee47c1ad65c377a3710698382ad8372759dd9a6e904afda1cd266508338c7dc3eceb3230220560faeb4d1d48ec7392fc8529d216243b8cb2842dc70e1fd6321751d0995d16f6dc3485bb3cc83d27810546583e38e6546ab12cabb6288b988c08f92e63a327c716183397edde8a4c91485fa2b8f920ef63ed6055c62984704b30278de4ffbf3e18fa0e287c135b4b624e3f45abf4e40f57f3e1023b962e3298a349d3ff41bb414977bdca467f979c3786117d078e7048ed53db904fd30a9a3c8188f3ceafa5a012a7f02a559a7f332e9da3c753cde057347beeb1a8de10f75fd3d44ff420a3ee149cba6e4127d97a474ceb266605f87d98edc465692850e64b6b5955a0a16a25d0307b9117cc105560eb265533d8b401798dbb3b19328335661881c5f00f6c690619f7da66fd33c7f49139377a210318d5c8f7af9030de9e7020c48db67db7ee14331a94cce2847ebb9299564a3b823ed736aae034fb9d2f9cea8f199538c8ca5b861ecdd027701e70beb3eef907dc4993aa8b1f629906a53966887f4b388f4cffb6758b78a18e07d3f1b4ad236007be3c89f42c131c450b15a5602a6570c40d4780788f5ca382e5e803d4542494363ac883f8ddcf93e1bc03916be0b457cb4946702e4df50cbe325276b99885ca7f20020f11c76f9748fee16d430637619f6aea26c86e4ec8d93658cb5e757d06c5903edf1a8a914b6ca59aa58f0080b4b08d19e5cb7beec946ec77c24ec91244cae2c56e414c944e49504bf09b02ca96321f1efe3063bf94220984ce53c54de06aaa4964b1a9798df0970c68ad9114544217d90834525f133d924418179bc2c2ed45ca3b1112fc7cc48cf4a2df45cce13e198de0ccceb84108b6ecad4f3b271e2fda58455063c427e3bde2d0a241df26b575974a4387c3b677bdb4c8cbf2ee39b6113adf59a93f718d7669f6eb8adf226d473883cce3d2bc66da64cdfe622ff7f88435ef91c430770665b96102bca7ce675b39575f194476252ee12facff2639bcb8d2d8d16cfbb5689b7ac13d6b8d8ce4c930f4d8006a25a2ac8d15c486ecc6e241f478fb98bba4c7ba48d27e6fe12dc41b8bfef3cc9876d033f40f41b65105129bde2c93a2b4dbc09de145ae3d6de8987de035679bb1e7dd9e34c1f478cb32e8bd9fa9b14209768b94bf0abbaf699b28bf7631e419a88f4c710950b10bf7c5c36b33a54db069d19a070678a2d8bbc2c04dfee7366cd1901396b74fd83134a94378b61e0fe42463b7ba8af22519674802311e2508582b2aaccc444f88a67ca34ec2362349d9e4c720e5484b243907f45340abb640373911b1b3668137992b4c886729451e0ee82e58833bb755a7c6a226bb3ef55abc650df8fb84637f617dc5bb61d57e8cebeecfcfab6318fbc6f3a496067614a0c605230c858c66a77c091050c7564b1683f8d8ee6923b8d00bfcfe13f4999dcebfd34eb91363ed75cde9b8ccfa4edd324b52cf0c61235b3a84d3ff6274e39d2cb8f23e42beef1e4c432b5bae8c8cc42092b3bed22fc4112e155b02615d3db80feafc232fd3d4eed25af22eb0ecb61ef6384abc1743cc379d7b8bfc23ce4599118c372315121e9b77aeed6b09a411474605f9bbe60fa1435893ae51225f02b7019ff90d2374a6fad66bae0e3b5375dadf292e26fb3aeaee736e95544e52e7e108dc5d1a09a6b6c588a064f0175320866ada30ecb00b0a36635d5b0ae9c63f10bbb8cd3a24831bd1319eb6183c51f94cda478ad90809def8c645349d1b5eceeb2610b443c76870ca39ae29e342b33cd1030442c260d32ffe6eb2d61835cc87bf8c84f7f5d169d326130a8d854441459eccd76bfd791c29e79a526050dda94948a8b6423b4d2aa463bd2ec5ce57470e1439d94701f9696381480f029c5d6a8e2e603d61c804bf4ed423d8961e855e13c914acd4b688d013c8c99c398650bb889ac1d1016b1b4bc1f0ccb2104add21763521440806ce37033191cec1a4f7d392e9d2755319d58c026f17e2a0d2d510f377739a12e99412de8ac21df60071391983a447502ef049cfaa26a389ab7fd006e371714d90f24816a729399612f8826dbc1060c634b192b8d941da6085741c007136448b2241985e4542abaa006514d33e7b1af99b02fbbc49c5bd7644fbf5fa1fa1eb9384e33eedbe3a298ddd93ba665bb6084ac569d352f0d5229b30d4e051ae5d66459b896c0fc6df6db1cd85943b482b09f21a73cbdd93a9479839f7241cd472dd1bdb48ba837da6cbb0dbd463d4b683b2d79c252e6399ebda53718f7b9cc8c7e0b271598faa4fa4374ad74cf02caea83ecf560499f36fd9eb259b7e5f974995b0f35e97ab1ff27d632095facfffaa3a0162d6c7f8e514b60409e849c8d8dd25263b28e299746145677c0283e1d361cdba3b437b47d2e3d9189f6078a6308584b0d6e25fe888f1af040c723a6f888fcf8381d5598823667093c7fc2629620af75f6ee405c01c2cfa624034db147db8604af335ab8e7aefe2e29a61e5ff86e9f1fa64ba42e2393bce526766258501c00c916fd1df9f660d04801465ae03f4de211613a4632b08ffddfe6633658059cab8e06651b1a983a7a3b0c9ccdaf6ca02171f040d6fe625038e49023eff000d6db50edbf55b6d8b14d4d349520ccabff10a7de15910cf05a65d42c27e882047a515e8ca222811a9996e655b4a61d24440073c9cb9c86492a7fb5205c364f094b4b020c3436d0e3ef7b0f13746838d6846a49591e9d5b6bd19c5444c7a1f037cf9c0f0ede8425abbc55dce79beb2d499142885a599486400aea31f823f75ceef7960038d24e15c639133af9503acfb2794fb66d08535cd356584620b884f0c83b209b9c9a49137af3883d4bea1b7d3666b46f502287b0cbc68e0671caf54514b0e080d0f6a1c6e9668c4b6a6d5b32c9b256fec8610878531c6b9c11cfff4ac2ef91751db86d589ae671630081af3ee57c285c2c7059c74ee1ef6c92a6f58e6ca709cc0a18c735051cb70cc042cee3ce5242541b8c24683a46d039613d7a79fe12fdfd68bf7502e5192d08f67f94ab06455fa6c86c6e3eb59a39aad937c5f90fc8240fec81bc46a6581f79eb1c1b84f3e050d59eeebe2f853a10e12711be13ccf9b56b1185f898f856d7686fb8753e4de663536ce282111ba5f6855a8233a21b1bf48490d495d6749d34f081755dce75c76a159057063b53601a18834e5f95bc301226a5adf15135845a0a364d256f83ef03c61a2a6107db5fc7f9f81470ab75aca9c8c9d43681c2ac89e2385eea59a45d61d221942581ba9241b3e5bc25a1435da4040e20dd63cd8a3e44e0d7b1b9ccaf0ba7b1946a5ab1432a9b25de04ccd7bc9f9c80e7af735d90eb777e306f9f2b8b04b6311ae505bced50aa1b04588f6e5e83e46dcb7a43b922c4bd8eb5b2988af65b4ba75511f7c176b14f090652c3f737a7ee8b6661cf746190c5e07fa325331f9f07440335e4ba3061f860b5fb6242a62641f4e8fc473dc179619227503fcc7e6c8cf132085f6980a562f43c38d8c0df2da34b42e86de2fcc9a074efaa6259ba481846cf719b008f86150f368524e2dc782613745ecd14b251778dbc8fd35843203ee2f37734fa41145d7173878cd886c60a2fd310b40d79a4eb9f1dc1e635711fc79c96c19c6b3cdd86dd8779399cf0c5f16699113d8c7e06439187dd0c5bcc16d94e420de3c5bd57885a2b799589aee337e2b1e23fd60af86d48084c83e237613813c82ee0b2a8682da72d97761b6e90478732ae10cd9522661c91ed9f4ac8e808344b75be16833f43c83ac8fd43d828c17807b1b567db6a8ba38a76cc32e62f78bc3b5a4f744e93669622772e5b7730e2ddda30499e95c92646054b4e87d758639118d78feaae60b55a241db8f200b6e9d25dfd4534669045e12b134abc7dfe46ef990498c214d1b121dcdef23eb3e35b7216c974134dfca0cc57832a02d96d4c5cf19cdc142e16018d571bde8eeba9322896cec0895b49801de1725f90b388e44fce39746ce4974a1fbcd91a6fde3605c971ef0a33c9a35508e02628aa2cd6a290d15bab08c65893a98cc5b0849d646da0fbc5ce4648dccc826ac60b37899744685286a0a10840a312d1744953aef6941c2800f458aaeb818322c89df9fb0d005e387e9eb68dc2ec3bc30495c37d932e03a5c1e1bbf851b5dbcde47475b83c71545867a4e93d444c94a293210dd20f95a157e2f7246e36a7f1b9e646b70913ae29f3977bea31893e7013c1ba4d284cb19259d4af414e19ce129e9821c8abe00cc89e6ed3495a5df0711d7ecdd0c809d266d2bb28eb2625ad18ecdfd47c232f3431ccd4e5658393c28edf472913c0d06fda3789d88fdebe66b3dc1cd1b4e4df3110c824f290a6824df4cfe930cbbaa78f417e11b16fc877c90624fa9d80d41df60d21e4b62b8ff1bb9dc26f05e8ff0c80a681be0f3ce14196a759b798c02d1125357498034cd50106f9eaa1ca30418620f1bd638db8094e06c6f30e4d55a6b10b377f28c9efb216d9e05ede032fd54ae5e2242320899df1860c97c53a30e832627897028d167e535b2c27dfdd6144d9e07848f61255f02398692dda482a9902b1d133f84ff2553c6599b02f51510ec39f20e30ce9186403d6a095366019299dc4736503bdef905c171ad606dee7a3bb77b997d00a2d0c9204cb8d867d0ba10c8685518b1a6296404370fc75a81400dc29561c056698e31c75b842fd177fdf91eef99f569b168dd684ad2eec801b38f6648308cef21a00e4f1c8e4a6d2f6a7b8dcb33f10e6ac67ef4dc70f7dfc30e1a1e3ad394fc82364ef1d12f17c559e3591b46c47d1704d229d10ee47019f200202deb4166b31c7ba922687bdd9efa1f793b5df168594f19a99cf2c3aaa60547cb4b82110db66cc6f645d271dab82c1d356898e506490265323eb85e3c7733368f1b42214400f3906647f5ad9a19ceb906d8333d8387afa6c23057e8a516b5fb381cc9527f088177f1f4468a78ef866ee3145ac07b87f0af41860f5dd4e2e40b21ff983901737c40600cd00728f21d050a337189249d64d27c96281b82651fe4b98254ea226d313cc01dea2c7385aff23cd20861b528c5686206a894774b8341030c5c987483597a0ff65e19a0b3d12b855e368830ced361c238934f8fa4ec43a07e8972ac9ab92c15695ce34e611320d4f6208637e5cbf6d335618843f2565b393fa6df868b23c8d9bbd362c87ec9e1ec8ace0770c20271136a97cb82c8b228d33558a9d289d73fd591d5910e7380b746cafe867f96283fdbeb9cf48b1c7ece11e63bf1291e68778034c8017e503a09d5f9655eb61cb925ea674b391ff6c992e24f604ceeb2e7541d8d81683e89aa983235c9432329d2482ad624f724dcd559ce7c2698d50a9c640c212926ed0e0baa31f57fbbdcbb5031ed19e353bc8b1c8f9473f399acadac27fc373bb3cd2dc757ec980cd913497c36340a97685f670581d6198b725376e48432ee10a32e9d4468e00e8118046e3320cb62d95f275ec1968a00e93581326d8e229cab2f285307cc2fe9d7bf5c7e10821bcaba16ac3f020f00cab9dec2208b540ece87d8e74ed85cfc32c400df924fd732ad21705efdce1b8b0ce10624b70b039905575337c2b98e1fbf04398cf6e052a34075cd966fdd43299ba04dc15071b7ac6bae37437812ee20cef829aad9a634af10912a3e4a9a33e13f85a6ed27e18266beac848010969ea2d43be58031fc6c6ef605b0f8ee36bdf8358d972eeb0384d08482e12a519b958c1ae3b2398edc661b552039dd6838b23d5a9d17aa33223913648e46a02f8e499d842903e9b9a1b5630109bef958ce61654c04b0546cda064ac56fece9002adb5dee26a02419aabdeb5cf5e3778b4566a72e2b185cbd9f32a4bf8adf37c1b35074ceeae23b7902a85a7aa3fc118a46dbe6235620e71e67e202d099516e5c5218831dac8b25d40a42ef16e006a86e8881783f143f9104c8563900d78cd111b1309bccfd84659ffe861a247f82f70289ccf8f83c5212019766130873f98863ed6879df2e8602924500144dccbf11904e8b91a54aa21d91e74d2715298f454e03e727108c9b82c45137bf42d1e0c73c05bd9c84b8177823c1e04f61772d7a52ec482bb27d41ec720a6e112c6a8e6ee39f02ad80c7bf9407506a0bd5c5b09b8e080d41c520642d460c28f998897074c8766ac5588812468f1b4fd92abc151f71830640377d5d056d05036b9b93bba28cb854bca0897f27552e102f9c2e542ab907cdffd6c71563df9d6dab375d2bc907e3179d63d4abdeaf0bbbacd9786e19f9fed59a6fcb95bda7decccc669bd0b7a5e366cda219de5de5d751c39d87df91b4f3c40c35c37eb360cf9ef7e4fdfbd0712759a30ec0d30c97b8cc9d39cfd4326b2b1404f20c773d6b93b06d93ba5f7d49b4b4ae392ad1932e74633c789cf9b7257358b9c42ba1e60b864185792310f84db9668f266f1884474f675d3baac12f68c141fea20bb83e219f6de83483264d2bfdc8792b4c754ed81b3f140c295bd5c63620f539e884b504a8c61c98746ec118439af6637e57ec5d16ed1a42d112dcc702695310ce9a7266e06d2eda2e40e72ab46c48fd61cc33488a3b0ff2ec249124fd33282497eb4dda78189c8405c32593d3cdd19ff59ba8d23af20997263011d40182fed98aeb8d000e91a1a938af0c0679f28523f582e1da2a45e6663c772494f6e51f10e164946f3263fd85557f992e7cad77ca06ceda9a3294a6efcf6c9efade8ffb9e9a2c14e7be8b10e8d619268c1d1b93eb9ed33710b2255576be281be49bb1edb97d1b9b7f4bdff4f19a72cc7ab27b3140fbc31c52d115752c6c724a5f98572979ce2fc5cbdbdf7484196fc64cc35e75c6b58ce800d5b116bccaa6fce3201c4a6922733c50c62477b6c285f2238a05b7d36ac26dce7ca310cbbfd8a3b99f1cbd477d228f94d299c7a75f860b950a61ff33de2eb54c330f9f96ce70d618b91cc996f00553e1c97aeb7cb52ddd5808f552df2c8d0b1eff54b9801dc645b2ec11ee81a622318b3fdc872162f49b3114377c53076d9aa66d6fb9dc4cdda4551611890c5eb22b46184a306d587a3411e196ed6659d050dc4286757c121d904030331f9cd66c57be598345d2120582734eecaa293a522adae7e795668b48deac3a6ea56dcd50c737f2c048327de43f5fedb3f52dd7052a5f708b80fd707a87947bbc608cc1fe9615122b8832e3a4f9e88bfc0cb24d52b7341fdf6cd22ec39f4afc52f3f4f725ca4f2fa1f743b6ef921349cd3de72d3520b88189294f348be88e14d93691792d98c7b1333f992fe26da7e186144cb667b055b002ef043b38a1e10a96dbf2789e648c5b04c91fec19c6a2e339e5d563ce1a6d9c5640412f2533ae48b01f55b1febacc4568550fb1c74ed7237b8f0f671b339adfe0bf9a5737bfb639c743f37e19bf364949ebd1b3694e244cdfb3b8cb0aed3d689835309a400784680c4bee83e18ae5e825c93354825adf3127280fc494ef00f5f7035d0fe10301139d8b37220702920e64430c08822e57b127bba715c8c50fa3023103e6f98a688c970d92f12fd85e10ea9c05b20fd538b0ae22a85891ee71c62501dcf60e107724760d996493263f2794e84033f9b3008e66d58972dcdcc563372f48fba24283600d3d4ed0eb6359a758d0036c7a86349b106d11b18915c44de50075ac0dc7fcf6418dc7d862863d835249b4eb17d95b073bcd21b290e25d7af514213d27f05d4362cb88bece1d7e09475df827ca3983715d24d45ee9da1cef7d128e99035c036e13fb7d71c80e4734e3ca7cecad7e648d867d47b3da6fa0cd0a68c393b41926ae571e59578a685523451f6682f70dbf535419346d51b1fd98536f20339af2dc88a6176b23b9d528b72833de9fe55db0819947ca4b9af5c1bdbd4e9c81f43b9fffeea2321c739af8bfe6701b05b456672d03a4cf3fec733e094fbdc663355338d05ee92769a7afa57ea82512cf1934e53feb1599d669026f79904d9296fbad9869f977d5317d60ec45141e3dea441d512ca7ce06dd31cebae2a241faac83161788e14f946af25f8e596168bc5f418ac4ebf2290d1de3cf2ea790f25fe64873c9bb089e2448aced6cdf4475b6b21e5820c652319d16cc32d8cb7738585f2f732e74f0be6198744e1d518e65ca858fe0ad826da7567a8ee9a9176704b00f368d04689e0ae42e693f763e80da95f6f9f95014b3723c57105d84f6139b4d49f26fa5f32bf48ce5c73f75ba22876a61cef1af08a649134c129f8accff08898549686b2288bb445f06eb7020ba4f400c1d384148ac0dc53f033877804874332aca19fd3a3bac3961225a108c1f60f37b72f0db721fa772bf29a64b1279633ecb000cc8be6ee911baf23c87f39e9ec2145f5971a38057aed372397c4497e15568769289c565286fc0edc07c13a83110f30d02f2bf50ea9d6662324d626e6c593709e81c418a2bc33f45c85d3c1ff6049c80fcd52498167cad22738a98c4d9a7e6811b79c10261198e191d26cdb6a7f9218c9b536d8389dfb666e77867a53d3619a64af08f7cd17641f85cee1eb1109098da47ec110653823066e06e4c10ea86fb3f5ea3fc5beae1693ab09aa8e6a774eebf6f39671e3bc67dcf67d25dfae9db045dcb29a9ebd174b070ff9edfc96a34b3ea0d8267f825dc33e8fe8b32782cd3ae2827c539418147e872335e56b4e3132a8fa5d61435f69b9b99c3ee91d1b6badc42dbbd372923471e8a8839b3184a267f7b78aeacc823229e3ccae1f726c320cbee4e3f6e93449977c772a9f0e3d6c8cf39f4d50afe13671d5a4f6b469cf52f85ff44e1d79afdfc8edd3075e4a57cc6f6316bbb488350ef8cb5c5fe0691f2dd38dd887243d4bf20c0244affc340cce674562226c546098dfebf1305e4baaaf98344ab6e615339ea5a024533b99870f73f9a27147f5948ae63c17cef42410036238d20f43333205464bc53c1ff1f68d9b7e5317b0089fa45e715498104943415651f8e79664cf756179b72fcab2b43d04e15712883fc1cdbce2479b2c85c34a823ea8bb844ec030e5e96ee87a87b8b781964701e7c4b8aceee421433902f00aa06338ab8898e4d599592bcb224239081b1fc0642248972deb1c7a69b97b5dca6df5d7bef1c07fdaf6f9f1b4fe8766a8b02dfeaddc70d312cd40aeb6a49db0c879e66cbf5295ffeacecf39414567d710f50bf0054817a43e27388d967ea7749940ee9f18f199642ce323cbf414e89ff5251265d9dc66771065cf64f7ff18a5077c0bf1f98a392e3962ce459c7cfdf4a6b642bdaa7ede9b6c38a1ac69a6e40b5342927a8d787b88b8165c9b54f0ee680c236f913d85de61b51b664f07492383a88d5359e63c999098409c7558b5080294ee1539f6583ec2f61f5971c8aab339e3a3740ba4519471c39c3541d24f7cc34301a761cb2f25b7f5e2750b8c9a04e36bd191a82f5b6eceb31d2698331e1518966e07319513cfe0fb3340dd18dd6f13645134ee7b6d76cbfd03bb7660b42a10b9a4a88a0a3e24334a21669b40c080170b131051d90e67b332ef3d968921c159ad0d77e06c0333688de4d598189029cf887b077207a17d2bc0a61d8566e4907d4b92b59ab1441b79fe212a7e9783daad7c4214732cfb8594271f80775f6fa928b98c1baa2e02f9a719f678d6c09ce18411efb6c9247dc6210fb0a71c7b34d062eae109405cf87f2fa9f2df26b58194898b34f74021cdfe2ef450ce393910c8c621bbfcf904086f80f15dbac6b623bdd4a64d074457ee1666340ddc19b9c52eece5be34f35fef1378058a110e3fb519ac0bb00673b2b60fe9fcef3c669dccee6a32c415606d0c50b8933d9e1e1199742f19d44f93363125aef70112533f4cc6e3a45cad60cd8241b536b294fccb206a79c2f918426c62bb80ca06c42a2845357a8c26eb389dddb183b21ab61f867d97f9da634a5ccd7107b1982e2026849bf99f756e4ea7ad98e3fd03317d87d6561c70cda444f22ff75ff309f8c67892e949cb53bc13fffbbf0d4fc30c31be88d23dc71af7c37c4ebbd4fe38690a7d82f10218cb8a5c40e9669d526c1f60be4cee9d430a999655c4e20398dbf9194c60b7863e4034298cf18591422c81454b560418ccdbef2104b827ec6b751c31f652b66eb0001c46ce79defa15fcaf85310d29e07efa320813bbe6eb174039f5e8ee4431732cf89e31e118f885d00ef0619233cc9bf51662136c532ec68a47d22f425d3b189db1fa4aa8f772256b926c6e267288d9eedbe49770530ee731a5bf4f98e6eb7c9db48f083c1e507946d4809b66dff8cf3c284cfb938cb88f0d1bbd12c879c817e59e40d02d4c63194dfcc33ffba31183fa2cdf7ccb903dd699a359c198d37f918f01e38af4761795bf195c23db7659df54c6286614b9fd9c17d24b095b8bd2309277171a66eecb56bba35c70fb3e91e389da7f01b23ac9bb8659af4952a7cd5d9c338164ce56648a5cc73307e8b136598a2827e633593d01c87d5f3a06dfe5424ef56330eab645502e59723f28c1a56787218e32458a55e13dc2e932485a43f4c2827ac32ccd4c68810a233c7ac1659d2ad8d8b9e115b5d8586514720ab5f03d036d92016bc594ffcd20fbaccef37fca941306a30d593180d8f9e1ce8a43df951f13037fa1d7c9f27ebbe27ac7db6eb871af1d5475791edaa150ace0a2cf06b8dc966d19f1bc37827ad96a60b55be67c034e93665bee69724c2007a6c0c720958dfc8f04545ab24c22146ba39629dc330a34c194dc05502b5cf0a9b5376da9423885526219b91705c211c9ce4b041cea52ec201352ed06de499154ac94e40e6cc4dc363a9ac4c7f64930677308ff79f106f3dc12bbdfa3c783481b218af5a6388f0a9fde764f31e625bea75a776db21b8cd94281bf0cc6b10bd9d30d8e922423cd1275aa6bc7700db8ee5b7a2da2a62cd9e700820bff882e4e3664108192a2e45cda59a086d7cf567f45584151369a98854be2b770f1486e06c99d90e891cc6611691873755d5376278026dec7266b32a459ffe0d227fa65b4448f48e8b0b024d727699346aaedb6e2b8db8021e944757a9505b87334639e355d443b2f66c7b56e6e1c8baafb2f18a641f34ac88d6e15f96bd83b20f37871bb96dd834d8faf7424f17015f496abc61ffb28a59dbb495e9a2cc4fbc85a36bd8d39982b20b9840a032c9f98e088c9ceb1f378188e494da609ca214864d39791504d4b9eb7fa6f33f941a96ffa93696c71f253d72cc02e51b95e998cc54f0374362d9b9d836a8a5609a0aef2c127dfb006de33e5b3f94fc972a1bb7a3d3d6a5cceaed21e5c51dbbfdf9609dbb743ac5aeec5777a3137d5ff580d3b584570e7bf70de84e45c3b5d0fc844c5e642f2bad19265cd77278c3bd6402224bb4c4e8760c51e55d5f0ae06d14f08ee1e55224ab30da7d895c91a7fdd2bd8180344809201ecc0fda47d4ea122303c6590a1076191258b26493a4a5a08846734510dfd8401a04cd3155d80451f88580aec6eef3208f1ccdccb244c94a6df9c468eb28c2d9ae62b90f9535f03681cc98dc54c0506d49305da870167b3f2d876793478a1e9f74e603491a49520d64ab3327faa292a30132afcedf046c88369c20653a390724ff7c993359c99937ad7fe439267441fd3cd79881862de7aa758bf2ee1df79bf4a76be176b01d26a98f42a7017409bee77084c10f894ae922dbb9c384bb2bf912897026dbff8a259f74e99a745f200a2dc26e71964a4b70850814f2c204d27d7f857ee55c07f911d5ce26bd675928c9896b01f4d2e7bc60a33040c9293a3b4789387d8867e0361b3dff2c481d33c98277d33a5018964ec1eb6023783df2164ebfd188b25668774a4306560e92f00b10d9086d47228cdd53072b4189c6bc3b405249ba46f00c47ba92f84dafaddd288e8d9005b37d385acc80d69fd2bb3842c6678300404df75ea604a8406467c66d5b1051f3ca0371231c3807401638992625c69343b1a4feaac14877c41c846883e319709740e1acd1f06864c2b53b1c09900ef5780c4a892aed36c30190c82db61fc9ac19a63e2706198980e6997d8db884e0f8b6681231c807b37c1538bf4ffa1941aca98e22ca56c7970ad4567341330108af1e30a1c489f8e31f66d5b1462e636339c21ae6efe3463a5d9078d01b21c0a68fa9750c16ec5946b89518304d86c31869ec51a661d23f1abae81d8b7fe61fe0d8309768b204a5842c8c81e993fb46182719dde483cb576d9bcd945e433299f69365c8421130e9702ca17c9580e07314d75653ddec0f817a04b88777dab0648421c74343aff248cea629938c2d872a649ff4ab694380f34b9a9a8afd24433312b11dd0af2b71bf8cf32dc3259bef0c010be44695088c14421daef09c36d963a9bb8ef53861466db08c36ea6e949a0f847ca332c2d069e83e175758511b0b444907d8d8a4d741703a1455cc0d7e1e84aa91f70bb18237106f215613882cce88b75cf521e57fb77b1910cd615f4772c0bdd23a083cd1a394f430a2721b65c4264d61638018a7ea6a66e11e22034a328d980c58221e50917083058c7a7a655a67091fc41c64a807147bc7f4ddc3c5c7a0f3cc126da3d36979b580e65e058828f63ec61a91f60c73c66376b2e93e66d100c9bc5d0eea87f185ddc184307e1a97d03a4e1f28bb2184a4f3ab33ef8dcc1ea0945c999c4e413997930e4b6bb6e8b716ed4e7fad303abf104bd97a8d37fa395320f1406cb030b39d1b2881754e6707649c06f5fc6ae71a6208170c3987c8531a0bd332861e2ac2b15fb2b50c5f730a8b257d0732bbd4e7c727482e780ad874da434175452fd26c37c9b8565965f119133a938c8f2359596318c49052c2f3e83c022491c639d5201b4a56ebbda0484b6d599a3adfc865260e4cf2966230b380dde7bb626d4388a49a023b9bb1c80922e261849815c853613829fe46f92e1c32ef98780e2a130d8a264d314aafb9e1e81a268e508c432701c196cfa398c7d80a1a13b2c13b4d5df5a4ee4b10b600e33c605b917d8c49e6fff7caaf4f7c9b1ec38a1b8a9a2368fbac186b79c517e0d28ecf8b6081110fdcef26096edd45308d4d1e502d7ee78b55c699e0a8166139942e52625b1af5cd30e496b12c70a04ceb162b1a1d82962863bc040d64a73e031cf1b5d563350388a9004f6e03128d3c62364922979666e8a092ccfa91ea16a79101ace0767015ae7d8ee8675733ac9607f02f0d4be7b8612ee5d32ccd5d71f21628ed86f6f33e9d441a2d2b7231b573cc546f51fa2dcb4e2f726da4c3ff4c3a570b106e5ce22e0b5bcc8f85393063dcb3b686b42c7ce3c4a086632fd9898690232e2076107c0ef7da4f9a4ea22c98afab8083468f1bc3f80558940d8c3564e7c3718a01988908f639ec3c8a3929193e49fe048731d3848147696744daed58d91a249b18bb8f258624ac78175eb766f152d129ee44f91331c9fbc51fd17ccb8664c3e03a2474478d660ba0cd5aefc8539aac91b3c12e09e831b7e837421f34546ce980c8a169941fc281aa3ef74c6317a923e577c87ee1b372ed1ae3e021eabf8cdc5fa3fb9330059833e992518ec7675d8319d1e67df24c211e40643fea98b0f4ee426e8ca2efe73424d416579ca6b637897a4fa0e0c724bc04c4ae23fa574cc9a50093c87e86dac581324ad0db48e767a8fb9f813536d0a6dae2387dba30d802e0abb3ec80ab39d52432a1b9d7d24fda85635feca6c973c0174726343feb631ecf83c457bc7331ac3ce263ebd018ca1635533f4508262f3923e8af8e49f72c7f8941ef3473e510259ee2ae609848973d571973de58432c0425d947d883d4e8d33e51daec07712f65a44798e218c97eebdfa825982d4c36cb5313068c06df12a3fba98d521c72e59a5bc02b37e1fa84d91c7deb06a99f806d1e718b2bbf43430f4184bdc776c10b40c300fe49fad91be266ba8e749be2c72061ba026f58f02f3183ae8d9f0ed23450d0c62c8e01177924c80a04c2ef3ccc69c5a209ab52d0ad152319d15c83659193656dd3669b6a021c828650a70493ac41f6047173744abcdce31b0f4c830ecb3c2b8d0c281e6c6019284cbecd3a8d94fb925e6317f3147a0e111e6016ccafdc87f54e76d107653a7bf519a6ccd6d15ac3c6adee751bb8eec2ee8bd87f88f265a1ba4057a64093a66fbe654100a31f07d08c020c62a217d698689a762030f5cb290f98ea2fb11e58da6c151c1245b32999756e70e34e21a2498fa3bdd2188501245ebb06485c56431ec401def53a824d16748ef1ee3829296a806623620792b59459014399afb517597ddea4d50e0816385b0c63c88202bfb2bc21be596bba6c90698d320b2cadae5136019fb249ca302ce6338d13fc16ea3396be77c18ed9e30c339234c71994ecf18299d1aa35b3480b65b48fe86f23369ab15fd1e65dd1621851c201bd32e81d118d6065194fea333375668e26ac6e1f142d69f84793ef0951dc4ce03551b871fd224ddd85f28c85041500980ef975e01913906e235c4715038f8c0038a6fb9a9002c4bb211e6beaeb4e3d4024f871506a32080fb1263a7e85d1831cf3c3299b6ca1ef6e195c372e13674e711953dc5c7128c0b069c16e9b903105ff678d6d3150ef36adb36808b9404431b65fb7bc0a8801da3d01242683aa86c4236af97382d9040ae5e13f5132d720ec46f18e109c35db6a4595c0e0cf7aef306a8967e62a0f907986479731dd14decb843c1a534502851759c6c0d0101a20b9b599256e4a80f358da6b87798d9c49c260cb1035d8a9177232adce46d37b068193a8783ee36b3b5ebdca8d2a21ac3c0ac28432c31417a8ee9805b5ccc2d401212876d91e4816708d38fc1351709153c583569f0b71cff9fea137011984a5eeffb19d22ea0771ee1da4f992663c62bf918f58f326721834ebd8a2413d8cfb663e712fb8d382ad92f0d550dfeb92211daaef1888414518b78a660a20253936471d27ffa8145920637bbda12901cb2f70bb07eefc46261bd184db24af7394c5d464083cd52851ae76c604998e2acaef103ff595512339c690b05a19b37022e82801310a20b087b97ed7f147be5d847cb816c3d5694f5a57f5b2772849b6434a054741745a09c6dde56613dce0058872cb3248fbfb8c38aed99f20e90718050fe418c11d35289942ec1e905cbf325cc23c15ba778f5061c13545f1c8cfd01739c3e8ac06ca29b870d875683c310e8fce6ed0124bd024c5c947789185f8d741737c788b7423b2b1c56058acb73038946d0a4b3e87b8cdc822e39641be75e945e129bb6d0debb2e41a2d1716479de2d909871cda5e03dee8655a70f92989de754238b3bde3356945264c2fb3036837d184ecbfcf26dba1def42468e36880b1459a1521fb04fb584535cbfead9aed3195f2c7fbec52621c3ffe9ec9173fbda181ca13e143a45944f2538df8ac2c5da872e33004e22caefc3f5861d557e783e90c2621163130bce217e1681bbfd592e544d8e0056b64dd36177b30840d100d9724eb7f20e199133fbeeba7f1de554154d90a20ab3df5977195f94ece1900ab03586ba6c5a9333f3ae149e01419b74cd5c86c109bc5944fd27381b3f8a97a274c51cf58ee30ac083cf4c0443039d52f86f809a773c359e58f705f1c8988a3e517131496626da708e1995d4dbd709005a6a363ab71be04c18ce17e5ccc5d96d404c43b0ac42b93401be85bf3741d621259e85758df842d1428a9d1578b24c41e220b86b24ad4c415db78ae8def840c4c986aa52b0249f3d95a864a783d5095c34c6f441fdade7967daba0ae1cbea0192e6ceda4760f644908bebd18660a25a7aa7b1b9142287c64fb1663c5bfc62c72a39bead00a8f8927953d202185517f303f7c71269b510758d53a6a95d7eb3f7414b34099b264ebd038c85c61f1ff576146e878329b1d08cb266ac4d6090737ee96829a1a87d51e5e1cea4fef9103d9bdc6dcf3c8534e48735e79625df20d693fc36593f00f30e0595b5b83c36c8e36edb21cc3fc267c91ed5be432218a76bee4ad2e31a91c128c810938671404661b3bb01683bd6af0e1870cf453abe07185782665df1992a9827597e9aa6f91bcd34e8d1e2194c53ee11f86c890ccd412bc5492682642040cf249c0751f1194cc7276f20a1c4f06eb11bb8e18e2d4a7f119857819b6f412b8dd06048a71aade92ef0137b0608d8229c441bb43fdbe016f9e545aae464b98204a4ecdf1f6cb386688a6148927147b0e11c7026329f51728751e9062bfe266313c7ec08173187000156c5364e0b42f4add734b1e9c5dcf02939fa45c3b64fdae6d513c59862eedcee4c8b0449ab0a59caae8f40fea8d15641778a1472702b2e65e208e726a748b39b9b6674778470015043df7004bd02c2d3ca1cd1ecc806357134f0c692449aa69eda0af6de661d0891c3a2292b6f4280661b12e598f942f35e40f7a6e2c441efdd3548039799b7b4eb7477ab7ab82158c7e2ef13180f58260c1032f48b20639e508f00048025cf35415443ba1fa56cc5bd94d3bba58ac7806a3eccb387107ed167ba50dd33759176a7bba2668b2809b63c8f48f640186bd9e681da9356cfdc67bab1d90874f02a72c903df0fe714945791dd7deeabbcb38c0e64b1308f3dc83a9b7a2b6c9aee71c92d05d871ec887f88197ad58224d03b25dcb571783dc60b868d2287a44598691d5093986dbc37a4b90208e3463953b2093c343d0a889f8b682bd1603b46eaae48291014c53c4c8b3a9fdd025f89366d1410ca7f2e2db9a694a2c65725a046c67debf3d8543386038b69524d82258a375be8f1c2ce023dd41dfb098869ff2b08465485b099698e26db32277d8c4c5ca7a89b8f72063842c920849792ab314ac7530e4146e9cc1bf38e38b057095b93d71466dc058622dfe4329294b520f399979d0ce15af9d5417276e7c500fdbbcdcf22604982ee7f82054bbc1d860cdf213e01dace81277ab9b04a672645e20dc23ae32abd111967cc61423994c8ab6439e3badf4c7d8451b716fe0d69d393c0b5dfe51e6f1a99343f377ff9aac0abec95caf1619c2e52322a8cc26ee26ef4b5bcc6404fdfdda2d8b22f3d7397e19c63554549f5dad90a373c336ff07739763033da70ccf6f3d718641f8d1a89270d930ebf4d2c127c22e27668ac8e966172ec53e6f8f5c1680334dc1dac182914ddbc6e0937810771fa92411591dbdd4ec4196369ff88a3974275dff64a269e3dda0d4166b333ae7d860ec7a7d3ce1f629c906079616749f25523a0cf14e405c08490247cdb2299196f8926fe69b6208f4243741b2cb1c6ce61bd25ce200ff0614b996086b827993b5491e244d512fc90a0ed326688d71c74eb7671500c811ff0c52e85da45c3590819bbcce0973ae519f86af1e168588ad44b3cf698968cef07765f9a5d0736925aa4c49996473bd77b17a6e23778ffbb55bca14fbbf51e83eee1b51aab91e587862032c8007e916c492cbccfe67ddf56acde24e44cdaa9b267672bc1e3d8f3c678edf814accf65dd5ea71b85ac1f73328cfe6539270138be40d5bac5da0bebccd19db2f10872dcab563b6e50f84678b764f397660b78a784d9ce0cfbcdbaaf9c642e159f25dcbdb3a893e489b3d6891c7ed38414d37b413a55aadc16db6107d92305ce0013fca161138e9738df98b32e189e13a20d70375fccbcc3d4247988e20afb32358b70f3ade7cfb99e0da4269ef63453903cd616197231eb6e019028864a6344173cb4cf5ee087699b20d050382a1b413c8485f7c29cc58774624351ea11e65872a2fb0c0c062160b987cf92e200553dc8a30e5cde194058919323020844e5ecfd7b815cc0c67dea00c9236a8e627d5d6446a0f2016b9268d89fe9a6da9b0b86d419249c4242818b619b2cd32460419193a4b52eeef353303c61e6f26a1764eddf631cb34c8eb2b41bc22a41c9c30d73eab8c68f231e1b2301fdb73b6396510eb34caa7da4c35e4c515400d320f77822733d64f30e9473a2375c50d1dfcc1202c12ea4d50f22df71ef31193d89ae0deb7179b24ec91a26c5dbfcc3a24e70b236193e51c33081893ce9666f925e09630e4d5014c3b96e20be42129aceef12f7f70470de04a3f954cda05cafb3a555e25dd91e712a3aaa56cce5dac2ec504f46e32cef9cfef711fa504403c9a2d995cc21771e63bf83f9e407a567e5b0a2fbf3c70c32d6c7e67a9b850cc6fce211b6cdd10ef1573cfcfc54c71e25191e883b4fdcb18d3ff1784d392ccdd4e65a349fb8fdaebe76558064f867e8d2e425d32f51b5115f588d47ac0793956fdff4cf3136c6a8cdd47b37dd9fac1bbe68bb6c89aa335ad3e6861068b67a78e1d8168e9672b77f845c68a115a7ae63c65f13e4cd154d9a030a33b0cd460d63749c28cc19b948bbfc364d3e4f256fd44c03e4ea856b0ee460dbb6688e481162d74cc70923f201ec4825f230e81a119e7e69be292405143c0df44006326e96b2c1a08c155409f13049dae5e9330d54a9700d168d991cdedadc1b5f0e6fafe85391b18af107c8539c1c2e280632615961913afcf6ade259d27d11b26d0e8206b225de81ce983be76947cf467821a713f16c77e239309a4dfa1e7e3cb9015cc6a71161605ad8b789be89b69ede21a3b557847b4cb7d3c86d4f43ecd2da0a2fff7ee365cb9a50e6f872adb40bbb3738794ffc0c31a41e3d9f9ef469e504e5d3cd3660cf83bd4782e68d383db053448a222c19ae7c9bfa558b6ddbebe578537d8285404b6602af8c30b1a5551cf588efe677ef9181c081e3603b81a89ba0b08f612e3bb00625b2fbd93e61b3350ee882aa5b81bbddec47237c2b3fe308156bcf129addce30007ca882c9652e7794042f0ce9f893ce3caa48936d2faaf5dd9f719e2cba0a710ed0c4b8f1b600fb0aca8a6065166382235c48e354b1b6bbe06c4b9ffed53c50d1429519dea59422e8bf8dfee31bad177c58a29fd7a3467ff663b97c4d1251445adfed3e3ef0138df685d9f1356a1e33a180718e7367a8e025f3fc69e716dc5635c976a31a57486633e45885f96f87638601dc7e45f3509649aa6eb26f27e918ebcd6cc59db75f78028873def416b5d720bb84bf2771723c326ac60197464e20e16ec34f39c4def64a146912a443489235fac24c0a6e8c3d2c81904df39388d5e2a7e55e771175eaa5e2890fb29856d83bb8390bbe570d34f4904dd42827112b4ed85e0d6629b28d79c510629c558d2fc77f9346f8ecd35561f9adb8ffcfda5fb80d57b202e8da0fcc6b649e964a8d2b4c87851f54c2aec96a5388f865f76b04300ff186653bda71d3b1c40969c1986640b324dcd1aca9b63061d448da2cdf327584af0ec53fec030ac4db811e79d05dbefd107c2904ac5ec65cf9d090f1ca8ba450607f4e68e7195616b380b70138d3e0d117341d504d28aa344bcd59d67e03fd0fef0c62fe72e2b10e8c36a6ff0988c616f2a973958e76e6a926d0f10e08cb0661cb0ad295b54938823a92cc194130d55e74db644d9deb6e2042c82174faa5e5f214c95cf0a71643db1ec46be71cbcb668452863007f5b984ac61541899df622e2148b7882dbd76364ea1c6176ad97c460a160f99e59a4b4e75135403131988640310ba5ef4e651ea4bb08e6ea21e3b8ec55f63602d2b20904e34d39e3cc4bcea9c62ded844cf22c499b64a8c6e79231469531b63b3f59d104ff0737589120972bdf6d9ef11d9558a347a98b1a4f696e07710dccea07c9060cf015c3087ca8df00c8772e9ac2c462c3153369c880e20ee9c61df9fe6161ae332f662d36299bc3d5582514d3f89b5e54e1d41ae6dc45a16003b9a7a680e8f9a241792768d7b8109790081b772ba64c5dc74c0112e9dbb409d075899207c1ba8abdc1c2ea579193416a0e42b592e65c3f4e87790c20ba20875f5bb12de53c63cd7674b9687b3eda29abdc6ae360dd747d5fdcfe19361dedb547912ed5b6764cca0b82f39634b686b92de9e3fc54db349b53fc3f2c8bd7e407eb2e192b77e8bdd5529dc5e403dfbb0628398e5da5085788ac8e05e6d9b0814de3c7121ea9207679f8b36b8f26baa0e8bdb32887e0715f3df706ed2d5922980356be379b999fba734741c630ec66a3093bc729cced85ef39cb83ec1b38419857c0795553338c9e26075adcfcbe45cc1c35bc2ae9dd430e3aee4ea676e353c16af1cc593bf879c1c9fc27d49239f5b361dcd9771c5d62577d0b559e2dc706718e0b8f0e519b77acb087e073124ccf746032cacfb5e4c5dc8918215c954237219c29503ec57a7730550690870cfb84695a2265a7bcc99758ae753a98c6ef6276689f9ef28f21699907d0414009d19cdf4aac852668c97a6eeb405172131b4436a53c05052609b3a80eb1a30a7f449081c460f76dbb18c8aeaad3d9bb8c784630211b58176f1c06c1d6ab01327388bf88db041f97a33f1da44b1ea6d109f58cf20f8de56c7a868d5339b9bcb1241141bb2f0437ca3c98a7e045ed11298acae8e3ea7347b25fb45cd2112f98b94ef3cc38665e131a9cca3d81d6618f2f1aa7e64b1c030bdb064ca60a8d3676d7966487891f67e4dc52c25f309cabc31350081dbc7457b61b41a8a17fafcb94ae78f3fcf2953efde04fcf73169fa7be972491ca3de5fd417fd1c4fa7240bc8084498e62e6b4bdc820471fbe02208facfcd3996f0de0632bfab4bfb8c0ff76649bd6d8e6e66bc9a0d5047a836a88d63e277be2481827d4da969b957d802a9f9939ad9a7629532c36cf540f2b2e9e907717fa41e92220c44ca89e91654c803d39109d304f41ce1c3bdb59a2a8fa803ac5851e233fe318e6c9d42660f1bcfb6e21b213da88226e47027111dc34846801302d20f80e98ee1e6044c0e352189b36ed9291db58c5ec1f325b1145c04d13e0320b8625ef623b40fb8838161233a7f426d325f81949ba6784390b93f004ac76e1d26666cef3d299e6ce42559b37e006034cb2362eeaa1f0153a18b3cb987754850b08fb6ee007804c99a28e384cd043167fed3f536dbede201571a45cf9e8dbf311140c44678ff1370970af764b52a07c8c7c11183b443d86c3754fd4e7c426e48fd158fa0f7b8200a01f234916e89fc8ede8b67e11807c0cb40ef032cc212b80d648dd8b84c37f3d7b964c9e617793629a978290a550d1be6fc0d2db3834ede8de1d3f469ac701e243b6a203ff47328bc6b44f63e39092afc00a047138056a65c4bafa09bfba09421cba4d901bb4442f4ec984471d18955dd627c3c633ae5494a266e0a89fc6a6c6d93541e58664273ab30d2126852759f1498afaa757ea0b08a41546fbdc1f666cbd6811071cd1ea7f08988051e6896803a933e2c1de04f84f265b0a738a7d9877a28c3305981466230ad01b562700250fba8cc7b5cc40d10e58726c5009118ac5503871da59dc45732c1b22690eb8f5d8facf2b0e9957e0fa1282ff066e2988d0e4746fb76c68a92c6d72bd25a0e3e26e69081cae5ab26ef8c6f8a7e0a56939da147a93e1688842c827cb9bba94242255c33b07bcf1c79f4811278618b339d39ec527154112706e62f91c55b30df51cefbe0e91d5f3c110c41ac5aed0507aa331fc9a0c8a00c136bccc918308384c13f235b96549f22d4136796438e64db364d9cddd712335833b4e88ca4155d13cee26fb2709f07756d61a211b0e864ee994b25528fc5e537c58960665cb5e9f90e4485c2eeda7d0a9c6a2a2bcf07842ea33a03d1a5886c34e43a057562e718b34d1bec547fb1fb836ee60a332191498125b279926ce2ea337335269c299d266cd156cde2484abaa21904b34b31cde1b1cff976a5f19ea89f884db13c8e51e5fc308c9ec6583b2391c52e170f32dd2632cf289d0d97483aaf41b3d3eb2f85c2f76510e0ee024be41f9ed5e36451923da51c44c576c075b54c2d3e3953e0c0a651cc53948eb87fd9e15527765cf56faa86360bf645709badda34c1311958df7d656454b606e46c71d41ff0dc3a0e6e7286758d55431e33995c6c99f6cc7f064eab716db032dd0bceaf119b2ce250e7a29bf105605f25a05462e260863746cc4a895dc2b5368a8ccf2d4312f10f2fa55fcaa4bc82be0d2a5b85d94de433f1b80acc5cb8742364c48774c52932c8dd66c1a4ee849610ada8439d24da73a66681acd1e62113e75bff9ce2483858baab9a7f155a390fb26ed1b11dcd6104dc3b331d4bccd1d73e1172ed90bcd3c43ce6d4f7e4724a10c724732fe99b986a86b1699bba2f87ba5d6f4b065e4446ba19d294c9c3b9d333c498ceb37400790f446e0815ce2dcdcd4168b1541864968a533a8f9604cae0f1099b46f82b47c5c1e8d2e63a82488ce2a443728e1ed33ce2567da28ae86332f1b3043e06631a339d778fbe9b74403ef92497a991b28ec16336b156cdc5ae977411c8ca74ee095dd3f38c4f486b9800448466eb8e3fcebc549091399e6c00dfb78158e9e23eb3bb0d113c8b1851b2d606bee7765f8cc0578238a309b7666e2e71d6f06186ece7f7e0993a89ae23171360bbc0f567cb16d5d4cf0011a2ccb78e174333d32898d0c7ed027c8c8a777ba20ed12160b826c197fa4e1aa368b465cc45a860db88c946fd8dcb4fdcdd6c12a4195a948ee71d403cf5880f43383baed3eeded75a1985d880a46a0354f54564a01a163df7445e5719990ec1dd534193639cbba75cf7375827ad17bf8b0635d42d209be14ce3e78121b70daf9cf436750f4867faabc679abd8a6a52093143c3e399bbf3046b5e6d10646adbec0c40e45f3b8da4ca35e313b8d419db2243983e4d2ff75c13d2bc667f67c2014d7d5d0e7d2695f16f72e749cb2556c7858aeb858829537acf72caa464a66c6a83aad4886fe9921f98891aba0ab4f170b14e6fd23d23800e2c79aaad64f7301b1d4f805bf4d705886f66df7d8ec418e8280665bf52d804e22fafa2f8f20d39953fe3f1698334e1ba64c860cdad730c8dc7b4b100bb9c649b6473388eb297401f40a403826c63d88b4c214b6a4635919505a233b91377694f34ab78744fe34eb1aafe991c5cc34e858434659cac10138db96740d293adcd8ac3a3209582500fe9e83e0564111e363b1d849c06d9dafb3837a1281fca298c0ae603ee853152508107e0c1a4d7c5227e1da04d6af3227d1964db1a6e33a44c59df4c56a86e58a84fb02bcd90dd22900f5ba325e98e22b6a86448a4c796e8bd4794f8db13cd001d842e1f68dbd4f0df25214a10cc24b6be68b837d422f5c269967c304df5c378c11e6d826288b104cda007dcbf1010fe039ba428043afc08e15cfb9508e21fdb0c69a42983372e84ba62d4179f19174158a259d3ad60b30234b57482915e1683e6e6db878f330b9921ac226189736d5b23cdda0f36d10243f3214bbd2eddb8c75d67df83cf3a171916a8f64136ebfd228d5c22f85b187cad2a658c32aa217493e21e24ef066b2f48d2974bc31bc9bfad70a5e22958b195906ca340eb6450473f61c0e8df27e2092359092196fb3924a018e6f5764129db4842ed6dd1fa5d8376db6867def95cc2a72e9aca128d3e019787587fc089508fe983fca733bbde842c8a794b92c4cf7167b95212db064edab4c15b16670531dd6286ced134dba63d98d658243c491423ea721d8de5a499b2b16615ddddb43b88e39e6be55e669eea58ed9275c19004d7d813402917deb920b02f997966e153648c21dc9e494e19b28cc1ce87b8bf978f6a8b7b6bc81ecbd0bb8873cbbc6a25759d189aff0117678c88940cd03a31a89edbca10c4bd2ecd37470ddaa25c85c904025403d46c513188f547e27f10858314d8a8f327a7cdfa26461b848c03cd22c6783b1e792769a2c17709326d69202f837e5feae2699a21c93e622e14ec41e2682945738798775ab883bc8b99371798258e58c6e0be9a9c2d6acb386d5843eeb0769c1b818e529191567aded376ebf14c2212046887509148e6ae74061b66c6ba68134296949b60d7ece7b1a50698c5967f9cf17750311e5abab00c1d3c1015768d81444ae5ef83223af504c75566e1da07b03ae09f174c3317313f248e1b2cdd063e0363c78dae837b0ed9c678505224883dadcb004118cfacbcae6a893753a1a80f2672cb26c7aac52a3905e049386277722c3d530076e6b19f8c70047c9970cf827142089a87296494c70377bc8a78a6f89614e5ecca2a4302b971342310dcfb925ff670d89abdd9ba4731900ccbaf6285baf99db8ce5b6b9e73c47f966e6bb888c17e558163e8d87749b22d223706013308960cfe9bb59f1755c53ee5bf368f0c4854d175da8467a6b93299154dc0664db20fde59386c9a6c1771f712aa1cd9f24d0d463cc22c6500f6eb7a0b4ba5b471b768dbc5b64685e06b36dbf0c39eb8ad5ad312f3a74980cc9afd22c2a8cfb03fe009b5c95542e5278668a858d4c36505918a116ab567b5a93a7d739305cc8dc243924bd936a175d2623a00d9a2f0095aa7856ba733b29ed88fd6ce68ef9226b966667d48cfdba50637175507fee09a299cd92c9524d735a588bbe701b73cb99b74609060de54c00c877e1994b8c1e10d781e683d8130fb6f34000f6e3378bb2471e549379b5458bf9cb2a70eb18a32c80605a12556af271c9e00d823f1b3c931c804fcdba08b896868b34e489658c8a23ceebc41a94776ce67dc93d76c67c8a2c3d80852f6fb38d9121c9d312639b444ef3647109f4a3600c9bac6c8a65e7de7ccd984dc2f35d9dda94e20ec8ab2cc112d2463b64cc536e9685a9b1e65af0751173d35edb3c8fd30f0b17a1510cad03107e108094201f7ce7146d925c886449d3be69bf64cda84bea0d4ef936e7bbcea54911c09530b8aa380b2a9e69be66c3827103d2f7ae2de49a628112d1fc53ec5b827916a986ad54d07ea551bdee25351fe18484d924533d47b28520dc9ba719050637869cdb94dac2f6559c83af556c1b148e3e17a5e70440504fdc1523e782e6862648b96b88413e388a0601b402d0ecaf193281e937c5f71cbb9e3e9eb1639f01fd6ed73e636178e7b26b561ba85e6e8b374b1112149dc2416309e14f21f910b78d143c336128c0ee06e146d30679474c837f151499ae7a7dc7226b08569b00f32ea0bc1a46f8bb9ddc6ef8c302c3cf65f13816b13aebfd4704f8c4e9a6031ade33cfb9ef88235fc4b01a3fc479b5aed2fe9a699fb2c878c2e86e7dfdf059f310550ab48a177f3771c78ae0d1593fdb9b1cb80e9ddd9f620677040da1982b6738db4c6716729377e3b93b051b3693f81935cb3a61bc64c86432cd0e593e677c530c95c95e6502b78c0927d890a43d22c86d8669a39a41cc24f87340bf4a35af439c5ef25fc82522c1bb06130759f55caa88b47b8a2ecb08c03e41988b5658efa613671647876cb32f334c76282734eb12ef9d074550331ccdeec93738a9c8a870a3e6d2484cdeac3b57e055d226fc7851c54b7451031bbd2f6b663063cdc8cc1546da78cb86f80f5a308ac340e8f811d53c4eb1096822c34e49ea21afa8d8978dbc90f23cb58e6a13463139bdf9a6a589195dcefe1f97586a507115d17ce3d7e9d5a40395e9dd927f198641c11cf4f7f634be0bf316740b6a1c19d26ce24f3a5c83cdcb6303ba41fc7b466d7f0e811f083b3bd6dd15450ee183d3fe32f379035e41b23d3bf9b0bdff2e50b1631cf5c799624adaace02f20d591468facce972319fbb4146176719af745c6455dbd48c0e634fb1dfc8cbc55c242fe8d8e0b7a363b813058c682070c44cc2ee2dc111849aacc36219bc37d4be6653831d0b44e03e01e3c8f4ec107fa992405ef78d434ecb86fa258551cc3e4151b3003c575c12fe814f087996f5831c689a53e692630c0ade0c517459122ecfd2b5cd220d5da849371c08cdbccc972d9321f98e806b0875cf51aa543b1b9dd802f05712e45f2ca506153b2bdeba126ef334d62e7bd7382e6a542a4b961be08ee5ec32d130b2de174c28d20481ec79edf3598ccbef10b11a31e83c54669df700c1a50a59328e7a042fbf2418dadecf246fc9d9dce560d28eb229177e8b724fe3c6417d14a99ec5a047d76e1d4c98c04cd22a2b8bd4e15a13ba80cfd2bbc5d91018dbb7edb594519028f10942fbf0a253366b8afe33926a5d5f50bcd8659c3c4f819f5bea377db11dc282a95ebd264a2c4ed2276ac5802c767e03ded1ac0fb6b79e807026b06e11015b02743f7b5838b2c2711eb1d09ecd1e375916268d46c417ae9cc3967022652a2014c6146bb902afc3b635557711b1ac901260502da5fe2e0a9f04c47ac7fd8b9c8380feb926794cda42bb162589d4c2e01877b7a9d5be933e32bd5ad03dbbc131b6dad0c164faf2c98424b134244ca06f0bfa59d88fa5863a793818dd8ee3ec67a03ac2da10c15f95d6719d36b9e05d866c475f9e84d9be00d92ff00820cbf0a46f0140285d2dc320c54949935b28574ce1db6aa9a1c3aada9ba0f3a1614b5af72af6dcca77dbe78fe43029c372d39b48d35662cf96ef196e9ebf17a95b67f106619f3eff0e33e628b694a16a1f62dcd4820ce9147e91fbbe5063359fa3093c42d2d778ab25ce0751de89010d1da523f71ec3670278336bc86fb136b39cc8ce247a374f84f8a5890c11316ebbb802c18709c32ee83140c93d7a40e7df9dc165d4c713bbb4f5963b67b91482f124111b00618c40db4df09b51973479433f3adc027882a7240f66c5331077332b839942299166e34e7752bad18f71dfae21f21c8d1de34f89860dd32cbbfb7a49d261c92a5b18ddecceee779534c4c724b7df945f9e7cb365ec61220fa33720ae17487d73a3bb8c3b26aeb1dd104e2d6cbb6a591bd39fbb3793905c4162d77b3bb5fa26fd8fe0dc94c1bb6309858eac0c7ef51152ce3844c2393faba5cf49677bd3962ace74693d607ad6db35858d9f166450b7a998fc8d203633aeeefcb736b82621de56c11b1e0a0f588810349c62cf0244f8f33cbdbee32927ba89c8cf18b60d864cfce713ac9de0cf3d23bd26ec4dd641e4005997949d836697154888ede6b7e6eee8467a46b9188990fd9e453f01660a72f913634da003771437ed08267de312aa9d12796fe0d1f7b60750ce5ae0ddaecdbd79398da036038a5398e29877e049222643070bbf26f0812e923b27fd09f9cd712709f120b86349371d50af6e63306ffc1acfe04ffc33876e9f045480eefdf2e2cf6412a4ff62a12a40c588c9d7a7e13a119dad7eb287c871fce857960dc04c0a567bcd998d2518365ddb5481a7672109204a54c6f05d5a755cef9a67b83e48c6745fc76ee7b5721176f5d387e14276699ae5d1ae75da6c60fd333d6308d696e4e1c57017e0ddcc6bdd3da72aba2a3d079046c680521bf1bf667a1cd2390fba49270c638ca5530a14d8354aa8a8d1ddb609c110488274cf89274ce666f7a214edd2351291950478173e47b7d134fc1e7b7756952da6679611fbcdc32738ef14831fc7271fe23fe8df5aa93a623a644a3e6fccab88796ac4f4f438411fcbbd10900e834c950649e58b431390f111a1f9c06b36cfa495cff95135d9ae6c66910f19ac6faa243ff53ccc5c9ec18e3359f8b2f89a457fea8e0b0b778386f18c695da03204f04e593048a8531f7f66254ba2f22ed135314d7dae1c605c5daa8b61063e0b64cdc4c72fd9991c78a65bb81489a5c0463fd49103c5b9829e13d6deca6e637262c8dce6d2909c881c405c970a0128e85f304617374c0a8f12e34503a0256b3a91e0e0857d3219c2045c610b661afadf6ce65aa10c14b42429a719101c50fa80250ebc0cfad35269ddb30d772a0f5b845c18b0e09b2e99716d71f7140dd086b1d60d823614d663f0b1a1922d452e8b6e5554e68053bf0fc14ae5261a3bc8a54e5a4bad59fe3ce1f6283e556f4835e41c3b8e3aa9ee4fc8053a75061bf168310cd12553b61650f6ac2d8aba89996075fc907dca325a9227a3bc221f74433fc3997e87e43680675c773a33d5c268ecb342ca3a6f74f02881c22c121dc1c8359d906b8a2e6db8d5dc73074d182a9c17820b9d348c027155eaaeb989efc3ba692f0a908cf2e9b5e5386adb7fad3cce26dc13b5db2c819c7ae697138f916202b10dc0debf3e036ed19bec1f368045a2e13f13689de009efc33df9ef158a68633aed1e5847ceb6df00058e77c3aded08f9b7f467d70f9b51e3321d59908a94611ae19a162a465f5b218bfd7ccf5164a9e8ec5218b239d6998c7d1a25254d1855f30229b1cf018f7d7d9a19cf0acbdd92659dc2bc7863459a0c370f6881fe60871c0539a678937e406698791530cb3164b124da1deaac2d1e82b683d7881808b823f1531215796694a7b892348899800b5de71c04d68a421e59c36ee524e34e1a536f23149fef86a6c7f235317da4ecc670946d0dd6188853a59f52e77db13505d9641c30c3b9faa558718cdb9469ff03541b3ac868639340133d140ea3375bc84ae9240baacb5eea22437857bcdbb36cf325df35afce1811888bc42ab2377500766a2e63f847cde716563f899d40ccbb0672dbe19d1078413d1acdb87d60132da1ce54f6d0697d045c2ecb5119c853aa99e733183ef406df3541660b9c7aef89d00d5a6c33e50af547cde596e9ca103443a250991281a928e7ae710ec8257b934a981fb1db563ec34c691ee4e79f2cc91efed8761d90a068e30f59906ef2b2264713089105e350c0e1d5466a12409db1ef4c3a761b3a4cf6abb3f391e0a94ef514f74c938478bbcc41972ca8066b01b255b8ee0f69e714d40d0b1438b9ecf9c921413262ca44932e922c1501ef076c70813146b107daaa9c896a664d03b8d31f437a38816a354db7485bd7b96a487c0b57ddae7bf73673cc18bfdd66ebe2480dafd660baa4f998d30934f598d2617819eb1b7e664a66f9594f08cc4c0dfe8c630e2e797f7192be552e4389c8e67863dc137c35f385925ebce510eb80220f33b74d4303c9bfeacc5e409a91700c1bd598e38a33c42aea7f388f48447d63d3314cfc67c5681002ca3ae8b74089b95234e277354129d2d658978a490ac7c63a6cc57bc6f9737c16ecd88b35779d568c22629fe56707b4adc582e1fb1be24c30815bbe027ce188802ce3d4393a70f41e748c823e3e35d5930b70e3dc6fdba7d079eda12566d84f43990f9d638735db7a69d570800094b89c6e506fd4c70405d06e0e9374d896e62f839a5b6554996439933a2bc7a1551aeaafefc2712840b4564b664df4397cbbb621be115347e36d6adc14e2c64e8712858822d13e33a9d68cd137723f71e9e828e29285d2529ddbd1fd04d666abf4011c7c652603997d06ca0b57638846850b48ed60e38d962e1aacc29b19d264d8e08ce0e06c42b6355515dac9962f79ae5f09a773fb36cd3ced49f3d311834dd3c7c99605418237a19982d849b1b8da999f827cb397799c36c60e3e1a12cdb236ffd557ccf48c314b3bd5eea2f8256f5b43c8e6c328492008d63089150e583eae226b28908f586517ca7a5ec43cf8ddf7aecb6e161b6f39ec3a258223de3075e6cb4ac1e38f4a4e803239ee273cdc32d02d1a4e6f97ed5986c1a64a2b8868cbc0540e73c1910de205a31bd92cc128a1c212715c617f1c468a25886f4b25d0ec9a0b76e734514d40ba90f09615d39cc39e61c350e86ca05d59304a47a22874c541ea40d95add480c07ff47069131d41f08e1ab7faa002f8b98b3a992c6b282311404e4df7cb6bd3994f0ec57e9b8cb4fe02352b081da97d8660a30281372f65ab028da8721938be84ed5685b6d1f42c5a594269b9cd092c047d9a6c9ba6a58761dfb0631b971c1de269becb73c91a6fca3cf32b9521e7e200705bd22efcc232608cb36de065b4339e25fed882a641c44488d31384312cd42a29804384e4efdc32f93948448e2c65edb0044435d3129279932500be35d15c0096316c93073e23567681f28fc4b867da77587aad7b42a2030ca46c5e61f578cf3e6a6df3b84e061d73290eecc84d5970439b8553c2765171056b0f615b87b48db5867573b10fc67ea76f7ba04d9a8e6b5114ff3eeeb9762aadca05c7af658b4d63e34e0d117379a12863f192d81784be7f19d6648c1c965b337aa0e702660b7c5568508900dfcd640ce16acdf2ed8fc77b633f89791e41e2496e3116320579718c6956d2f29e50447da504209e90aa82f7616bb5df6fc9e24091a6c0eec7f89fecd3b427475467db904bb560df91259d6b6cf9d4d885acd12760fd8466a8e27c3b074f75565a0366678ee05d117329f066716e2021a8585d839c9a62ca8f42020bd2ade05077cd17c434e5c405c7f06d983db7da964dbbcec453110a5f7a28f5798939f41257ffa80e5da7aa6f5bb94c7826bdf948f2342cb932d9b7e4fa96e0ed1704d1f4e63d0b95ba854da4170288c78effe0e53f0419aa3c01916c4d5ee483b19d1df04a8360cb04bda86cf0ffb2d6d0f8ffa9299059571c831fbb06ec470aea9ba0c9966cba392d7266c6b376098529c0c05ec05a79dc58d23d293eece405df30698203e55a27d17a6d83a92a9983d9bb7c08207abd2bb638b3299c077ee3a7791390f9c1e0a115f30f13724bc22ff5c7906eb738de21e72b116690d2c4b2f966446a52bfed93785d38935b615ee1218cd36fd7b73b28c896d891e4719cc5bd31df7354109c6e182b72c018369a2e4b70e35c811640a3ceea0174855a97dc51453aaa2a23807687202bd51466b6978299c9d9469893a6d0cca67ebb74118c0f84bee6d9271ec27ce117fb4c8a3ff5b2d1180d56d2b30c95108046df05ca00cc207f11a94b93d2d6eb565b839a625d11fc1c0e94e287543d82d5d2b87176932f4b17c17fe9308271ac0ffa8c4d582ea4c351c21f413e2140d8a1ee075b6b11a27ecfa58df346dc0aa32bb15338cfe1263c613323dbf8cb403341c98384836f69feea75c2a8839a0aca722c07b925f462c77f22111a764d11efea684005db7b4b7adeca3ea11eb2ec3a4749f27a997f8d5843780bac59f1ecec9a77d833085c41aad9c459fe323be23c479c5b2cbc2c93a695bf10a999247c527138e963c7033413a21e98847387dac12e5763bf6cb8a2e0887abd796881cf02aeb3319b4264826c8fc8d63ab93e9916c145d435c35b44812145037b747926d09723bf54c264d0721fa7e4914c7e023c19ea346a7b238319ea67bcc1bdc0d8b2c143d1144baef7263b61c6107ec26249577c564335ed13bca5aef4053366d946a5d4cf5a5f984b0b35cd9aa714de66d452a5f09ea0731fe09d656e077d6ae6e4486d3a4986e5b699db877adb9e6d127275b5a3e15a62f13bd2544bf81d78e0edc244b1a8de999a0de9b669eb29cb1861389f3b90f6eab12b74d3967631d88fc8d08f06669575bd5ce1a5e1fe61ce9c41743ef69b46a93bbe1304b80baee23944d01bdefbf19abcc2d257ae19ca2af3757ac90e46cd3687351e70d1d7ef87ecdf5d66c2dd6e8bf2d630a26653de308824c39b16ed8c204855a35b97be51e37573d4ed8ad1b7064028980c88528d10a815ae266aeb41ad4042361924cce60cd19db985f3339b3afaa2440c3116c932c9c182e5f302abcc1b6413448879ce1d418db3c08cccbd159bbbf6d31f6506c7a9d6d0f700fda73c5304292917fe9940c57127cd33aca8400f81822f4ff8824d9bddf86682fd9568d98ee1a7506199f30d877209339dc9abbb11584d8f12db32cac9fbefc1055aab2e79de320b5c30cdb66304504f9daaec6c7228766d3e2328e51abf590e0fc69da89cc2c993a93d29dedeb7f5df7644815f00890ccac8ae7b47b19855ba6d36700c15c923d7fec1eedd46f8b9999f44092470f0195286adc3a0d2bf59f6ce502e8e6c3ee0e50489ad9f9ee20b00c3ff428418f7b732589017ccbcc1f08ef66aabee9d71c2ae706c1728080532370a214e1d649dbd84061b244fa3d8e1847aea151711e55c4e6a612b295ac4a4b2df8ff73c8000251007bc8a2010a5ce44e53848d6805b01706711ac21b59f77e7f2916b04550cd719674c5c74b42f00a77edc5c19a18374c523f7bc77b488da66e9250b83bac154705d93e25642f214317d4dacb08a2a0c59f90f0c7095d21a5c631df1140f99ac733f02a05c52e463242b86082d1600c15e45620aafa8244a702eca7388208fb1ca967736659a86bb63fdc26256630763307e97b1f2b57a582f457975027695e13e61816438d0724592e198b95dc9f10f31145c8f20ebd7364192fccf214d8c7a46560e329ceda8dbe3cfb336ec37e63eb0b4d9bf44c753a9afdf45a1e31d3a4e98bf5a11a755838eaf03d8a94d8196675dfba4cd0f6f7d8f12257342c7b02e51e7626027b2e9008346eabd86588cf8455f7199f47e7f913a91db36274ef845bb28deeacc08031c39c254052493093641b36a587088ec2470a9d25dc3464e9383a239047c1320e5a9467eadf8965adaccf6066a71895800e95f16947c0d8a367312aaef2a667dd02fe985dc1dae0c9238419b37cf11019689625d95d86c8ed1333bd93462c4c3ee776d4218335c0395cc461266a57fc7b86c57327d3c5ab87b3239f3c57135f7f705241546acb375c8bcedffb32f238951c2a700681c0c99c7aa353f8d23d04983465b8f536c65eed1f68c801e2c74b4179ee1735238e85b4444a7872b2d4148f4718f6469925d3471fd59c52391de51cbb405786544bd2bcfa609215702d2a8ca9320f0dcabe7b69c4ef82582ed7c30976d992c037546e5c9501c3fef19ffd0c1e175296c29464402e869083c04931b8c188617e8344a9fd8ddec470805f40efbc049ad58e3e646c42a80944d42181604110cdf2611ec0021de300304dbd908cc18cbaf91904c834e63567b9178c441f628b9ecf47820415a84d866e2e7076f0c1f420ff188c48c7cec26ff96eec63d42895cd418a2cc5018f44b64d212609eb9520c25179b827f67ec258a3f97d156e13686558642dcf27db084d0428292cc34dd12471e280d6d700ec3868c820ed4cf8f61bae89a91da6ac6dbebe21c6b20ec0855cdbdf157c08c73e84f7c3feccb22c291155d3b0e208320ad3b89eab66d1bbe45962a4a38224d31ef11d61247660def14b76b2dc462f26fd1c0598aec3f8e0811fe4f933a5a30f7d8793bd9d25fd62f2aa29cd0e936f59b71bd396c59f17411004d10a6af6bb129094c55b60bd9f99e6025539385ee24db6339e7eed24c3000d6b2f4436b28199e77ca4a3f1b729e917607f51f29eb2673b63cc5dd400f27801b7c90eb48fd69182f9a65ca3790b8c3e6cfa28753dc941ae53505b3fbf24e2f78830d4c27e7772a20673cb957f0dfe6ddf674ac97be5d0cfa57a4e127364f7aef1c08e616075eb007a8996465d65aa6df255f3f0159169f4ae75fcfb4eb92aa0d39948dd84489e09010ad636f2131ba6763446b7eb1ee88227ce5a23dc596c2f35189aa448675a634100caac50fd254943e644427a59d55cc49a22615e381806d06d62a19b046c29386f90696bb2d38ad0ff0f22e6feb21fb20a1c72baace2cb4f12551b20d632c7719754cc644e017a77d89ba662384c915fb56456e92840d8ae603452e93c063e0144b589362dd035cd7e643edb41130dc35aae42b5aea3864be4e6219b878c3e92ee61a5cce0b6c8f673c49136d47f7d99dad8f99b88fb54d1d78620750706bfc495339b49c6fca57a65d77697e9f70dd9a0d1c78c1b1700d9c74c2e33cb5ef0d064e788323d45e2bd6ab18f745be33074d829cf20e74dbb4c05a71b750bb8ce847ebf7090af5d66e3aa4da5ee405e3445fe4c8c92e35561ca83076cfba4f1ece68e9b65c0f9550dcaf719b6a9d286682fa066bf37591640bc85db61fc240eaa3d87ba8fb8469c1823c9121e99bc116e0f439f32ce2eeb3523b29cb62e89cf192e98c3ab788b9815d1f10a43b3f8a0de54467cf1805dfe43303d01cd07c31c41e633c663ae0432ad7166cf26c297f70cf806492a6668c7c091112808d9e495233e541c24c73e7ba076c63826b6b5a85d41470119b0fdf2ea622a57ad7dfc9a07f9bb0e81e7e113aec1d22cc3746180e8cc4ed21f088410bb9bfa117045046614f1a4332304d20657d614ff1e23e87cc80c496bf917c45c4651fbf5db3ea6869f360d630955b846790381d12c03fdcad098045435b2bf8cfd0185385b79ebb7b84b686a2618048c6758f3cb37c4f6511a03ead965eab2402e564977866a0b7d5f353e77b249cc3c1089b3987ba4fb8701af8970e91504997aa2c0c56399c218aa13fa3131b8bc6299908420147ef2f2e92929e81e6d8f1e688d20a4a57028d919deeb05b3d16486722709913dd9676dd4235a972e541420bda4d64d50ca993f6437fe36011878de3fc2bf18bcc90493f3543146e2c1f267456acfcb626e03310100bf3b6691b34bd92725e070f9c8a74a17134a8f0e8c871e79deb1957132dcb10d75eaa098bf758f240c4469291d60de77ca39243f8b9ece70924bae4a0512e35cb066d17dc8b0ad04840bef2370e042f2fb98c61112c037913291bfcd683a3fb206c8a34f20961af7f429fe96049c6c5c73559dc7ede0960829f88b85c0715375e5f92fd57a8cecc59c79c751a1acc31040759120c0e56fe1745589d72be3b6d1976bc06637f8b85f8e7c587d0654432c52c3a4e811f5ae772a88511f54de31ab96669e3e666ca7903be45ecfa2b5a63cc39bf35537c98e56e269c643e92c833e581d0024e916cb14c04467634bd1829e1a7c47749a9e764b80708234bd40460bd18ea8d30805f616894f666b51dab9879ccb16d07fe6f8843003bd351558ce4eb6d54084454218e39aa7102b0b9697dc27063a5062175c38c59de64588c3da622b71cf0cf837c8c2d0299e2af70e616d0af020206f1b9058c7d631a47752a007f032a3b99784cecac78808dc1a30da2b798a6400feeb8f15544f86160aaa2a481a76b4df04487edfc1c384899cff1a2972d7e4be813c1b635dd3c60d79120b9346d3757209c508fc0a1573a4a8e3c765a3b1aa28e047b31704b94a2b7f39b995c5417307b861d0b4c465dd26f3d4d8312059dc31e493d31dd694b83fac38d240a706aa4b30b13f8d490be510f0452a4b3cbfb25a062e93bd31996a8f6d354d758ce50c3564db0dce1e4727093cd0823f83e0c9c5f0e5b166ea11440bf4266ce14cf8773ee79a5cdb66d436fccb51ee203b6411bf58130bb5e7beda30c4427b42b8e3c4690361ef0df85636e19969894dc6c6b1be6104ebeb2d6c404bdd0836b4fda8f88bd2b62718ded06e80f09378723ec56730453cf26669640cb55984823f059ff976e983e91367786a8071891405ac761bc3db08ea27822791da18129c13403c6082d3cb25e1122b9f0ef3a8f0cf1a06d93e9b0a57cec047a92b1ce66572031e84fca4ad5b962bede4a526548a8499aa24d202177f74f253705c6427cc6522f19a48e992ad75aae95886c5b92c59439c6d4237fb6f4409623d157a49c9accbf731ebefe0d932644898ede8698c80aa5ddfa62006014d9e31427b108c6c744a2b6cbbb49c43b5c7b3d7bd7ae81d786110846de32969aa6c166371b858e0c97f10f22adf597e23a7319902d34f231e5932dcd1e335f311cd3649410d479c32c613af5ed329eae7d7b356b5cda06597f99a06998e933c4fa64fd14a75c199c49e12671d0254cb47c69eb3c339aad6bb867b028da8567363169fc836e76530cb95d6540bc438d4a201c70085d4cc851461caa3989fab56773f1fdf9ab786d807c4fd32c7fe9eee988cfdade16907aa4cbb20d1bc2d8bef464787219b06a0d9b5815a5774322498eac454984509ab7eef220a7f75655867df61ffb74fece83d29f3b1d20f216d2fe05ff462a163de1a6607cfbe4d93dec220550c2168d6e6b44949240be0e39d69dedd53dfd7249b7a6841a9b1e41ea3ba28d6fe0f90e1c94a738c3bc8adc942f48f215d886212408f146c3ec00a20d02d86da5a3bbb48da72d6f572abafdafcab18f8cdb62be27a8cbe4c10f2555109b0f53ae1ad245e1b76cf3e709e958ac18b59915868c92a2e6b1b1c1e444ff25c360832dc0dcbb5a04e126aaf03e51986657fe2f1c0445dc6277b3e4ccd84a769779ce004a52d5bd98fb2e581581110e2d3a576288685c9084d0a9a1894a011111b789398643665bc0e647e720d10bd1c0a4cb9792c195425f6142f8ffb8b98a699a1bbdb7af38b6a7c5f0ceb97075dac74c1b2541b123c12cc5252fb25d96540180f180b37b2ca6a96483cc732bbd0a6db1ac504f3e068b0a563e679e01c303179fcba231866471e41cc5ec6db03636d92fffc42419ba36c986c10f5f08a6cfca96f21e35ce61a24bf91ccace1074cb326329af458fd67a8f946537714d8a14cc0ae3f5d95f50e42de88a359049832ffc18b9cb7ba3bba94004f7f4c0bd30dc35d21d38401a93d623321f951ce1d45e61f3d4d6c808378fdc59d6087b38fa8e585882281baa024256635157a5c2de431b19379876dde2408b5b78ba25b89b9499976d451a0a4dbe0c50a30bc18a08dc9649954be99ef43e3306acc0a4d1a42949802797748f8ccada90e7b4f32a921f753788fc9f22f23665978546082785fbefc296069aebfcb22b37c630ee899315ec32e8ae69f956396d33fc1ca762527494910228e5dfc5114fedba21d0aa85bcac48798aba8347e3a66089dd7acfcbe798b66cd8a009d82c0dca6dc3f5e398345c5838367383cd97bbcc8f7d929d748fb9a58975ec51d728d091545cf0efc0a73c5e6839078cfbce446e1277cc2526856a47285e945632e0871cdf2264bd2ff9bdea8311bb93846dc7f60e4ba8cd9a40edaabfda9c0ccf5fb8b3a7b8dbd4df966e433fd77711420995c9e167918d7215d220e0b1f9864e0df81bae5bac940719ffbf414ea2e10a718c38a426ef2e1fe508d19da14ccf63403d29304d7928d678d31049268a5789f4cc72f51bb07ea98a678b3629864824f226cdfb2c1d63eae849f8e31aa7b509db9cfe059adeb3b46f195171945c18923b6c784d8d1d4c43e66f0176aa427094167cc9136e083dbfc9b3458966ca3b4d4aeda6d2bdf3c8ba167a430e843201e74063b4c85680a40b705de8f55f837fe0d82dd5bf817b646b22b08975088f72c67ec5d039e160842d86e4993533bc0a7d8d3c68221bdb20fb1b635df24258e445b7e0d82da42e41239930774808cffcf238f900e2ef7fd43320665f3599a7d4148476038e0a9ae0b1d54a0b364d777ccdd05ac8e75728d378db1762f5f82d895262087e9d9f9060f33a7917706e536b563b8e1f2515142bd3fb2604d620f1ac6067aabe0c348c8c492723315ea89dccf20fa93d05fd73d8be201c5725d7a91fcd9aa48e708fa8c02cc121311e2c7a3a32c933291ffad2219a2cd8a64847b5ab859a812471197a1c82ea2647bb4e5727711d1161dcc8cea32bbe8469cf3171e9a0fcaf08d0b06773823c78bf085cff188f1461e38fc864231f2f441b3cfe21b6f807ba158c64dbb060e67c611ea35d314a7967005443f76c33617b46b87de38e599c880e8efab37accc22349300e0e05e271703ab3c4fa4fb6a65f67acf0e6ad6519f9283c71fe8dec6da912543137984e425541e378a41724a633855ec1e5f5550db750357e94be3c09d012c2b64ae072f8de770d69d69eca100d9e74cdba61e52ff6abd24ca1bc03d46978b00086b06f980bf3b0496091a2e8de2f2318f8530a2e50a1bd37d44c5590e8ab248b921af3156bf03b477dd6259be8bce135f9cc8c8218a160f76622fa9bc85f78384d7f068a0d8de2bc926ed887cd5ec21ddb32e74162fd3fd29630ae8b2a2fe962b88309c808a16d94405b81cf26f20592c45e27fd572c3dd88f65d96e8b09a02bbfe311d120c63238c97f343d8378b196935d84e59b176b093bccf8aead2e44ac372a70b054023c5c8341c099c42f2b02b35a6e514a30419fc4b236e21acb516a6f58d9aef16f4c073024b53e0e91471efd0c03d6ee481416087c9780639073ec1c2f531b9b840f48cdb3215e4b3da468b55b74cc816234810b8993a6d242bc9992f14642e6135da8084578c3b8cd506e8771f0cdbb2f50a60d91066c731322b275f91c666c8a815d222cd591208f78418b6e601a8496d303dd95e859a581ea8ee0e904cb2a76dca29b2d0b7e3c971f60f4877803e1bc2e193341d94eaeaa0f8c873ed30f25e1a3a09c35e630450121c4110b3c59e2738d3d874d25e6513ce57804ad8f44864d28598ab7e733259b81cfdb64195930c1886398264897336e7db7d895ecd0e3001b8aaa5f1e6dab7a240cbf86f397418a1eb2bd62d94a80cd22c915e862782c24fb3ddbc2ca2896473d12402993ec51dfd9813c271b79300823ddb63ab6c2d466d034133045872ec374673da17ca9f0d8a416154736ed9308c84cd3a402d9559e742363589a9a830b3d8d1274e030e349b646b00ffbf7338e2e20cc3edb0cbb0a35f0a441d441b54b3600b994f1040634c668b5a4edcf051349cd91a07531b819734c16a20af18c86233461a80c457a2765b28bbc277a7994ecaf349d9ba5bf10f345ab6fc9a72f570243cabd088976d6394096d482dce750b429dfcc08adcfc8472ef25af01718007e6df670a842a5fc3fc8ba6789c625b76154090f5a39309b1576cdc9a61d749ad8c2647502709ce66aab11e82c3e40a32492ffea42f87148cc68c6f84b06b27d0e1f23635bd7ee10fc0265b3504e3463c6578d9303cc3f20459dd2d588688b922fe65757c343ed5a32e0e605f8dfeac09344de15820f236fc3c48d9ef315d921ee4c67cb101888fbb47afe8bd718fce7e69a01a2c423667978d4828f6ce3b617a0fac23e66c7b9acb56162a17f987f0259e7374989fd3f346e98f24cab0e3b53b25c8be8e1b21bbe23c74fb71dfb83a0e461af193d44366e15ebd334265c9b2f29fbb0cf1a5ae22a4ec454610e2194fa02bc45c37c59b8442b6a18b6490dcd17789200da0ce4f51bdd9cf2e8f769e5542b5fde7d018909fa689f9a570ddb20d3f69bfb48f45d1d653b304e3c28c711659ce38fc9e598919cd65a70ef10ff9a56b339b874f3ae8fff38e8482efd9a509f01589c586edf8608f70df192116f5240cf145710a76198a2cdd13dc98ff15437a69ffec0c326fecdd63e0f1739d036c95200d130cc88a6ce79111adf8e70b76a5fc4764726fb791aacc36c81a633d2ab2b1757d5ddc10af1aabc11aee04cf52b1af2c7b7cf9661ef893a0e717b5ddb84da9ea0cddb479837226e0795df76e4298063cad04619665b9c9987280bf1bb189692e1f73a741fc2cc23611182fc55b695ba1dd1a57407f1f19bad3e9b37b43b45758330119be9c95a22002da01eea66d4d25e1b0be6d3e4bb903de645209a98441d063c53153c8a17cc026668651f15e28c8fb6fc42268fcd81c9deca227147f217e6a95a5d930bd209a9cd9324d4942d8b230db1734c6324029dad5be97285aee4894be5a8e5009b9e5997390f9fdbec326d3d876c5ad9b1c02ea11b122ff615e926434a94d21b868fcd80539b2019b401c9bb06908528d91f20a134318a2294b9a8d869477aa5c58d22eddb466c06fff45ab19ddc6510264c43d808c944c2a1b98aecbcb51b89b0b7004c001b9c185cb620425934ea3d6e6a7260265728f357b48f2c962a94967d96db2748313c05ca64c24772abb8d7663a075fd24cecb60aa31ce5cf16ef9063df67c65f711951bd85c766839132a5fc6450bd8c4d0fe27893b9fa9968388b22d242bb32671874d2ff320e5cc0d142dd0a920f59031518a71db1074cc106567b51f1d00caf91761d929f6cca53e117c0bc686a0a7349fa668ae3206c824ac7ccf05978ce987d638037d9ecd44ab39e11dcc216076fbe01fa62dd330714cf94e14f16b58d2c8d1a789efa4d32ad9fbb02a5a26ce1e300b8fe46c534c5316cc411985d9fb8ccc07085e89b2dba6e5d1300768db5b98655a5743d5e31d09b6cf8c668216abbd97acfca7f91b45dc52017f9d524434eb2d53c26206e5fa723d5a994ff025d089a68baa48e18380e8b469d3b2130874dd8b25d836d45e057729b7004245e2c249f05a441c35e1bb22ec6382755310b58b6aca887499164c23f5177de6c097f40d952fe90845341b84dde672e884f2899cc803738908d1923576c8c81859d5e5c9acee0df57822603a90945be019139214b37d63981484b5875a246e89fea0a3b27191a4dc8d28e53b31c88163b1627e9abe54230c6b9c67d02940781aaccc21411d48314fce47b327992019fc03175d869d812d12d93b0bdaa6a2382d8c7148e823248bdee84fbc403b3c68a21c26b8dd84cf87bb39011216810037c52056de82d63c09c99f133203a8cdf592efc423d92a4e53da93894c40c8e643b713c181c0df262d1b9fc0058277aba00e407f4f1c519f1c4ed921903ac40e4b0228dbfba83fc14b24b4b7a2ec3a231d0b28e0bb71cd9267c168f0295560c32e7cf5f9200a108f366799004e12173e939308d22471e57c87ea7468224f1aaadbc7067110b9cf66d54e4a9811de6a335504c9843c4f0a639071f17a250d3f00f9ef18239637069e55367cab1caf9ee3371821d70125033a2a55bd77c01aeb9a23c69c07289568ca45c6d11a2154ba7a5b72a81ddf6ccb664b9228e4ff00c8dbbd8810f1744b88efe4cc93783fcf714ca85ee13c5584eecf7820225219437c12893c3d4f36fc00128f531b6ba3ba4d2acffc337259a52996b051339ac4e9dcb0c729a869b8d7932c9ea3aeb31d385c556fdb6c8732eaad43c351e3cc8f1795fd22fd0a3ecc3e541a8c5e91139e9bcbd8607c97b920b92c77c03409b0c232ff97458324f826f33683accba16899629c8f882bc35ef69329c60ce45cbb0888ce9e6985e88353240321a7a2a86c064c19aa14c5a525a1cf4146ece1a567db91a74023b02aac48198f09b3e40e0bcc1947d44d000f511f0f600decae7567d3ccdc208217757655a0908da92109d5453226b31f0cba073423750bda2f50de770495648222740497a4c150edc3943f921944ec4646384e357321c9eff0d81e71b44bb8c447df136e191b2c2ede300598dae658773b6d542568019684f9e6cdcb25a50e356d9a34b3fb8424a06bdfb568faf4430a3d09f9ce86934e71534fdfb750828c11dff2731b845a6cee350d1a60440be334c7f89cc1f03dcd90ac88ce2173aa48eb084622704f9d849fb0121b205211fbe3a995c0e827d91e71b32aa6e5b048e390daec862fb801d9a0943e798f1eb40ca63c18a32fca1803a3a66484f3203116bf98b60a8f0e8d8178468564c8bd6d35162478b9cc7d7642baabd9810724aa62d7a2b4e291682df2cf062b211b8d0530ef5a96199115085ac2e19ca94016ed33433619464ca2184fd78807aa118238cdfb350b889b2f62e6c8663054232146aa792fc1a8a64506bcba05933ee3718526194ddb320fe1b0267726550f00e31a66ed1d01bd19621d06941f8b4ad237a9204fc40b4998b68ee451c428424bbcb2e120348b09785e219e31925d830455e7b420aceec230e3bcd745dad7cdf8206abeafe5d9f0cc1ef29e35ca05f626615e08d07ff1da92591b50fe2488185e03094fb343b3d5162a442b3819715937e03a97ccc5e62e6ab829951bd6e8202df7051c5466849f20e3ce64dd54748808e70289293b34f349c6ebbdbcca12734e87e9a887bc73841f8228fc01742cea088669f23a8f888b8538b209eb0f206cebeb037bc2096b26b17c5ca01ff42c79882c64087556b8a6081e02bfb7acfcba2c9b006ccdf5ea53863c81a421237c48e8380fdc33ed318cdce48045517c553845d39edd09aafa21ae4b966d84063ae783d31f01812e96a0ea67c927696bd24c25c503398e41d2c8934207ede004dbe22b6518e79527e63bb5cd530491e7a8d197ed80dc7b8efeeb70e089911887a38740ba705eb0c066f322b406d72e6b18524aee403a2f00ded56cef5415de3fe440a6d498569df1932ff5f7e89f840439f5dd8d9c7bb569168cc734389198e5a4ba6329a29ddbd657f01040d74782a0613216ce12c2bcd1a4083af80147314e5862487448993a72a636680887fb3cc14602d68866a2f1eb2ac148201a04c5f76ec0bb53089b047ae471b3961245c281b3fbe93851cbb82d0db606220e28461a39005ecc528908db6168af1023cefdf971e19379fa985e421eb6c5f21ee06e213b66c2deb7c159c3ca11d4fa8784db06c4996ee70878ccf126d1940efaf29433962d2354112237a99c3e684640b93155d924718bd6b881e64794320691ffd33e10118640c922ca942eece9c18c79809feaeb31ed3983c4cda87e8f1537085f1ed029163206899330d8bd1766136a3b4337c6023a332d54b0b723a2248ddc44f6268b18e5e4581639891a89bf0792b160cd95f178f11801203d8b76196407e5af7fc2b1c5e8df4071543d9384433a3464f507ffa3201bbf4c8ba05a98b291e844f53272849a1579934c816df62e87351259d30560d368871fd36d74647982bcca6e31308cd01c15e7abbb0c00a61c91216c8b24e90d220991c0e1254db18275d0ac83bd2284ba644a2c643d814ac1f64c43aad1022c5b102b9c926c66e352cac301ae14e5cb2d897dedaf031909c7eb93c289a92461d6630de034883e2335260ef165805694dba98ec70b660996f224fab9a6b65b2e283a80d290b8628d5048326b8ee40e00d7a6d54fbde01e45b2282c18290eabd0e0b5379f923473a740db3d62a2b61cd919f8abe4690fb8b3b0d4db1a7e9b249882642881414450630c3755070246db5789df8cec6b9a899832cd144537ea8c48a10ed57398a54ec1f83521995a6508431f5d00eb262907f1be9d942e873e7571cecb421ff16315c00c6312816e38a61ad7789eba98e7cf7e9b359d1226a251af08624691c01d918209e167538360fdad570bb9e48a66cc73625f434061516a1db8d6ec59646986ddd09cc136487d9c37ef1ee8bb5b47d9d36390df69e076d0c9f10a3016cc3e1d02d82468f278ab0f820e68740b381c83d20b391d9298659537b15d74a7fef318e9d58fa7afc958f2252469a6b1971c524879d06932ac9eb6676ab4299803c9d61902280669225c200f89e938481360d5aaffe54ff0a8824cf03a5b90385e0224a68b07ed7fca01869143ae1403b439e2744a0e6ec7295a5c74894037c1df92f8b453d932fa842a669935c8a506741ba8c4a0eae93a21895a6f7a46cd90022145f149c140c124e06f99dce825eb35016b2bbce09952af31e14075e6f22b8c3a1e14f279c39f617532751e50cc98d22009c6544a0fa0f2f6aa0ba2c1a27a098550732161d334693d2463a071df9766f45858bd4063d34cac904fc83a614e9ac6dca5455b8180ccb2cb8b7407e8fc03317650344a6ea75ad18aa5f95a6f2c7d9cef4cc557af9a8063f7816fbc584d952a92ea5051c47ce07a59fd8ee77eee119850adaca41bdf0891f7ed47f1d7178a4cfecac97019b990201a62126ef5fb11547aecf727804a9f0fd9d8ca2c53fcfdd26366595fa5fe27d1051bfaad549f7667ca320ca861ae236e5043273da73a225e604e7c717819b5db09c13b98d86609e522b8bcb7213ab5913fad7f25028c8dc1827203ef122cd44ec1461fd822c1460ba9f95dca14c84a7564ff10c7106dacd95a7010fc405b9fd215f442ab18c66fd8238538d3d3cd5549578a0203ebae11874d3be2747096fdbc362f9f037077e6df271c17bd4ba50e6f9d32f9628b1b525d3dfa0cc3868b2bde805ab8e2f33c9dc68ad8539c5786547294e993fb1000550f7a9b95672ef1bf3e54bff13d37e71bb2063a601bad4406a6b617b0ece37dd611e011cd263936109a9667b62265ee04cc8ad330598031785a93044a8bdd2df060a1014dcc01a27da1c8e3847a862fe18c70edb70131b1c56e8769d92433821e6ada1da29a81191cc61105ebcb0f208d245d9e205fb16de0f74d7ab12a28bf786510bed2640bf54388b10539979368f09645644b5677dcb817099f0317941d00a291b2b8c3986029e84d48b4ae0f332499ad59af13ea09f8cdb6605572d88de14c8932c18bb6655a73e8314d168f8aec1ddea31de55b23d89a62ce6a77f97487a0d8f12713f80014a33a8ab4ad7c5e33caf282aea520153fc0e186b0b2bd485eb4c2797d09c90df4ab7b24bfd2403965bc124aec9e3931d84cf35e23c25b819dcd767c847a6f6ec106baff3009df62f63b681515bd14f2f5801c75bdfcc58dfeadd8445e0f68b95f46592929ab64c37ed2ee85ff9ba2437b570e0960e1d7a42b8e4205e3daade0e4c82c5ae46734884a5b14115b4c6100f777437cdc6a34b2d3158cde706f6330da90cbb9ab60e9ae32e33cc4db74589a7f1632a671f28c3907dbbb34cbeb33d3be02ef3fc0ba1ab4b486089ea6d198b5072def7ad4d89670fc3b9cf0ce46134a2bc02c76c3b76e1f0bc07d0423408bd194341533b7cc9807e2226792c53dd4e8fff17d9d5d99d975c0e9a62c7724f8181802b2740a3b431e61a12d295d51ca5045107dd84d6f22608b186a2c2367c3a52cdbbc3e303de3e8c78c0d6891cca8cf0435a39991533f41b9bd1e3d4c11f0c3208780c79e0fafedfa7b72bc17c4186eb57001afc1f8ec9bab4b28dd8c3a2418771ed876fce086eecc604b6640982ba45b8e4359a5e4264233660f6b186c5ae9244d170ab33527210a93b0626a2e4fb8d9831f23b29fe2b84d3050f7a1264764cb1acfe03bfc99a251c352e755a9f5314f5765ba33039626e37096c240683dea3090c47ce69daedd743ef4a8ef7097480ba89f13753700878d5b431988f00850b3e17b536579a605976c961ee0229b6d9e37ad17f0c9f574fae639a3ee6dc6f6f23be02ab1e6dafa5fdde32c08de0999ae75c57904153805025ca7611d1b9ae697fcc0ec34cff24f543b6c944f44550e1d39b07305359b3894af236eb9278d1b30c3e39c859175811017f7fa80db93e6f39f5cf24965293007e0575f4d7f91861cd3dbb9918d248474e74beebd2764152b2415aec54fd3c98316e94df31c24fff6259d76b6d9ff74c71145f4c2f2dc166f3a5688038768c9f4d28e71834a640dfc2d49321734aeedcea6d49252c02a83b9313e3e87853d85af969057a320e1b4e9fe783f0b5608eac625f306f517aa6f91e3deaac40b524ed3ae554833d3e303ede80c4175bba0fa34d22f21df8e9436653019bb8ed2ccb3663d519b3803b2611054609a46c9bcc41a625df202bc6e0ccefb03cc28f13c7bee1e3f0ccb6e784536c1d9aadb26d958b92e2ca77c68630c37008318a8cdd462545e9a0c9654756b423288c6b8355a39941d3cb24937902d4ee49723581e2c8e922edd09ac8fe34cb95bc4d3654f1d5c4b58f084b3663e802082f7225124e89c683e3f33c6e2669be20af20e0644c6e1a33ddb2a80511fec6d93fd90f008e0da67c11e33706f985334f88b14219605939acfaca4c8b97daf488e03de06fd267dc79653debccfa0c2df772419b10af29f402f1eb05f01e991209c8de77453c4922dc9ef1e57b388cbb2669197fdd02cc2a56c966e0669f1e6d1ae435c71bf52ba4d31400324aa6df4425d6a439f7141bc0b9cb20eeb3780281b6b9f62623593729c6c0493d009e2bd82527268b136b4ad4cf990aa350ec85e146433f5559a32d732042679b4c7b821e2b03edf70ee33207c136b56f18c921a3d791cd5b0d00633787de8e5887a08d61618c8226d194a6df6c14831588b367ed234baaa065e19721d300d8745f012dfcccfcaabe33ef4deddd610468f5b06fb624770b404a52c1240f470abcec8b9e641c146c20f488d23caf03ae192640917a35bbb088ed02f6

theorem shared_reference (base : List ℕ) (ws : List ℕ) :
    referenceRun base ws = R87RankSplit.ref ceiling base ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih => simp only [referenceRun, R87RankSplit.ref, ih]

def onlyRow (s : Saved) (k : ℕ) : Saved :=
  (List.range 7).map (fun j => if j=k then rankPair (row (unpack s) k) else (0,0))

private theorem onlyAt (s : Saved) (k j : ℕ) (hj : j≤6) :
    row (unpack (onlyRow s k)) j = if j=k then row (unpack s) k else empty := by
  simp only [onlyRow,row,unpack,List.getElem?_map,List.getElem?_range (show j<7 by omega),
    Option.map_some,Option.getD_some]
  by_cases eq : j=k
  · simp only [if_pos eq]
    cases (unpack s)[k]?.getD empty <;> rfl
  · simp [eq,empty]

private def omitLo0 : List ℕ := [0,0,0,0,0,0,0]
private def omitHi0 : List ℕ := [513287392,513287511,513287572,513287582,0,0,0]
private theorem omitGood0 : Exact [1] omitLo0 omitHi0 seed := init _ _

private def omitGroup1 : List Step := [⟨10,[0,0,0,0,0,0,0],[513287054,513287402,513287521,513287582,0,0,0]⟩]
private def omitLo1 : List ℕ := [0,0,0,0,0,0,0]
private def omitHi1 : List ℕ := [513287054,513287402,513287521,513287582,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState1 : Saved := eval% run seed omitGroup1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge1 : run seed omitGroup1 = omitState1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood1 : Exact (referenceRun [1] [10]) omitLo1 omitHi1 omitState1 := by
  have fit : fits omitLo0 omitHi0 omitGroup1=true := by decide +kernel
  have checked := run_exact omitGroup1 [1] [] omitLo0 omitHi0 seed fit omitGood0
  rw [omitEdge1] at checked
  exact checked

private def omitGroup2 : List Step := [⟨61,[0,0,0,0,0,0,0],[513286572,513287115,513287463,513287582,0,0,0]⟩,⟨119,[0,0,0,0,0,0,0],[513285525,513286691,513287234,513287582,0,0,0]⟩,⟨348,[0,0,0,0,0,0,0],[513282926,513285873,513287039,513287582,0,0,0]⟩,⟨543,[0,0,0,0,0,0,0],[513279621,513283469,513286416,513287582,0,0,0]⟩,⟨1166,[0,0,0,0,0,0,0],[513272978,513280787,513284635,513287582,0,0,0]⟩,⟨2947,[0,0,0,0,0,0,0],[513264151,513275925,513283734,513287582,0,0,0]⟩,⟨3848,[0,0,0,0,0,0,0],[513253754,513267999,513279773,513287582,0,0,0]⟩,⟨7809,[0,0,0,0,0,0,0],[513241231,513261563,513275808,513287582,0,0,0]⟩,⟨11774,[0,0,0,0,0,0,0],[513220128,513253005,513273337,513287582,0,0,0]⟩,⟨14245,[0,0,0,0,0,0,0],[513183884,513234373,513267250,513287582,0,0,0]⟩,⟨20332,[0,0,0,0,0,0,0],[513146525,513204216,513254705,513287582,0,0,0]⟩,⟨32877,[0,0,0,0,0,0,0],[513095439,513179402,513237093,513287582,0,0,0]⟩]
private def omitLo2 : List ℕ := [0,0,0,0,0,0,0]
private def omitHi2 : List ℕ := [513095439,513179402,513237093,513287582,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState2 : Saved := eval% run omitState1 omitGroup2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge2 : run omitState1 omitGroup2 = omitState2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood2 : Exact (referenceRun [1] [32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo2 omitHi2 omitState2 := by
  have fit : fits omitLo1 omitHi1 omitGroup2=true := by decide +kernel
  have checked := run_exact omitGroup2 [1] [10] omitLo1 omitHi1 omitState1 fit omitGood1
  rw [omitEdge2] at checked
  exact checked

private def omitGroup3 : List Step := [⟨50489,[0,0,0,0,0,0,0],[513040046,513145928,513229891,513287582,0,0,0]⟩,⟨57691,[0,0,0,0,0,0,0],[512979411,513097737,513203619,513287582,0,0,0]⟩,⟨83963,[0,0,0,0,0,0,0],[512901082,513063374,513181700,513287582,0,0,0]⟩,⟨105882,[0,0,0,0,0,0,0],[512809221,513006964,513169256,513287582,0,0,0]⟩,⟨118326,[0,0,0,0,0,0,0],[512666121,512927547,513125290,513287582,0,0,0]⟩,⟨162292,[0,0,0,0,0,0,0],[512459541,512828413,513089839,513287582,0,0,0]⟩,⟨197743,[0,0,0,0,0,0,0],[512223699,512657284,513026156,513287582,0,0,0]⟩,⟨261426,[0,0,0,0,0,0,0],[512016163,512485125,512918710,513287582,0,0,0]⟩,⟨368872,[0,0,0,0,0,0,0],[511838870,512385035,512853997,513287582,0,0,0]⟩,⟨433585,[0,0,0,0,0,0,0],[511684296,512272455,512818620,513287582,0,0,0]⟩,⟨468962,[0,0,0,0,0,0,0],[511473894,512153258,512741417,513287582,0,0,0]⟩,⟨546165,[0,0,0,0,0,0,0],[510936123,512020059,512699423,513287582,0,0,0]⟩]
private def omitLo3 : List ℕ := [0,0,0,0,0,0,0]
private def omitHi3 : List ℕ := [510936123,512020059,512699423,513287582,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState3 : Saved := eval% run omitState2 omitGroup3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge3 : run omitState2 omitGroup3 = omitState3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood3 : Exact (referenceRun [1] [546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo3 omitHi3 omitState3 := by
  have fit : fits omitLo2 omitHi2 omitGroup3=true := by decide +kernel
  have checked := run_exact omitGroup3 [1] [32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo2 omitHi2 omitState2 fit omitGood2
  rw [omitEdge3] at checked
  exact checked

private def omitGroup4 : List Step := [⟨588159,[0,0,0,0,0,0,0],[510297199,511524282,512608218,513287582,0,0,0]⟩,⟨679364,[0,0,0,0,0,0,0],[509508749,510976563,512203646,513287582,0,0,0]⟩,⟨1083936,[0,0,0,0,0,0,0],[509037264,510592685,512060499,513287582,0,0,0]⟩,⟨1227083,[0,0,0,0,0,0,0],[508210662,510264347,511819768,513287582,0,0,0]⟩,⟨1467814,[0,0,0,0,0,0,0],[507512286,509678476,511732161,513287582,0,0,0]⟩,⟨1555421,[0,0,0,0,0,0,0],[506536152,509067707,511233897,513287582,0,0,0]⟩,⟨2053685,[0,0,0,0,0,0,0],[505648538,508589837,511121392,513287582,0,0,0]⟩,⟨2166190,[0,0,0,0,0,0,0],[504573910,507814728,510756027,513287582,0,0,0]⟩,⟨2531555,[0,0,0,0,0,0,0],[503373194,507105465,510346283,513287582,0,0,0]⟩,⟨2941299,[0,0,0,0,0,0,0],[502036886,506314493,510046764,513287582,0,0,0]⟩,⟨3240818,[0,0,0,0,0,0,0],[500805691,505277704,509555311,513287582,0,0,0]⟩,⟨3732271,[0,0,0,0,0,0,0],[498992698,504537962,509009975,513287582,0,0,0]⟩]
private def omitLo4 : List ℕ := [0,0,0,0,0,0,0]
private def omitHi4 : List ℕ := [498992698,504537962,509009975,513287582,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState4 : Saved := eval% run omitState3 omitGroup4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge4 : run omitState3 omitGroup4 = omitState4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood4 : Exact (referenceRun [1] [3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo4 omitHi4 omitState4 := by
  have fit : fits omitLo3 omitHi3 omitGroup4=true := by decide +kernel
  have checked := run_exact omitGroup4 [1] [546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo3 omitHi3 omitState3 fit omitGood3
  rw [omitEdge4] at checked
  exact checked

private def omitGroup5 : List Step := [⟨4277607,[0,0,0,0,0,0,0],[497489105,503270305,508815569,513287582,0,0,0]⟩,⟨4472013,[0,0,0,0,0,0,0],[495685541,501961118,507742318,513287582,0,0,0]⟩,⟨5545264,[0,0,0,0,0,0,0],[494696475,501230805,507506382,513287582,0,0,0]⟩,⟨5781200,[0,0,0,0,0,0,0],[492218844,500477675,507012005,513287582,0,0,0]⟩,⟨6275577,[0,0,0,0,0,0,0],[488190365,498494421,506753252,513287582,0,0,0]⟩,⟨6534330,[0,0,0,0,0,0,0],[483661204,494724695,505028751,513287582,0,0,0]⟩,⟨8258831,[0,0,0,0,0,0,0],[480461458,491920035,502983526,513287582,0,0,0]⟩,⟨10304056,[0,0,0,0,0,0,0],[478485116,490765514,502224091,513287582,0,0,0]⟩,⟨11063491,[0,0,0,0,0,0,0],[475953571,489548607,501829005,513287582,0,0,0]⟩,⟨11458577,[0,0,0,0,0,0,0],[473356304,487412148,501007184,513287582,0,0,0]⟩,⟨12280398,[0,0,0,0,0,0,0],[469098677,485636702,499692546,513287582,0,0,0]⟩,⟨13595036,[0,0,0,0,0,0,0],[464516753,482693713,499231738,513287582,0,0,0]⟩]
private def omitLo5 : List ℕ := [0,0,0,0,0,0,0]
private def omitHi5 : List ℕ := [464516753,482693713,499231738,513287582,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState5 : Saved := eval% run omitState4 omitGroup5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge5 : run omitState4 omitGroup5 = omitState5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood5 : Exact (referenceRun [1] [13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo5 omitHi5 omitState5 := by
  have fit : fits omitLo4 omitHi4 omitGroup5=true := by decide +kernel
  have checked := run_exact omitGroup5 [1] [3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo4 omitHi4 omitState4 fit omitGood4
  rw [omitEdge5] at checked
  exact checked

private def omitGroup6 : List Step := [⟨14055844,[0,0,0,0,0,0,0],[458637803,478572597,496749557,513287582,0,0,0]⟩,⟨16538025,[0,0,0,0,0,0,0],[453358685,475175828,495110622,513287582,0,0,0]⟩,⟨18176960,[0,0,0,0,0,0,0],[449062393,471535645,493352788,513287582,0,0,0]⟩,⟨19934794,[0,0,0,0,0,0,0],[444466606,468997187,491470439,513287582,0,0,0]⟩,⟨21817143,[0,0,0,0,0,0,0],[440305251,466283749,490814330,513287582,0,0,0]⟩,⟨22473252,[0,0,0,0,0,0,0],[436052470,462778503,488757001,513287582,0,0,0]⟩,⟨24530581,[0,0,0,0,0,0,0],[429874506,460583051,487309084,513287582,0,0,0]⟩,⟨25978498,[0,0,0,0,0,0,0],[418841029,455853004,486561549,513287582,0,0,0]⟩,⟨26726033,[0,0,0,0,0,0,0],[406588096,445567062,482579037,513287582,0,0,0]⟩]
private def omitLo6 : List ℕ := [0,0,0,0,0,0,0]
private def omitHi6 : List ℕ := [406588096,445567062,482579037,513287582,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState6 : Saved := eval% run omitState5 omitGroup6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge6 : run omitState5 omitGroup6 = omitState6 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood6 : Exact (referenceRun [1] [26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo6 omitHi6 omitState6 := by
  have fit : fits omitLo5 omitHi5 omitGroup6=true := by decide +kernel
  have checked := run_exact omitGroup6 [1] [13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo5 omitHi5 omitState5 fit omitGood5
  rw [omitEdge6] at checked
  exact checked

private def omitGroup7 : List Step := [⟨30708545,[0,0,0,0,0,0,0],[397305287,437296641,476275607,513287582,0,0,0]⟩,⟨37011975,[0,0,0,0,0,0,0],[392242099,434317262,474308616,513287582,0,0,0]⟩,⟨38978966,[0,0,0,0,0,0,0],[381206012,431221065,473296228,513287582,0,0,0]⟩,⟨39991354,[0,0,0,0,0,0,0],[367456042,421197366,471212419,513287582,0,0,0]⟩,⟨42075163,[0,0,0,0,0,0,0],[349121508,409531205,463272529,513287582,0,0,0]⟩]
private def omitLo7 : List ℕ := [0,0,0,0,0,0,0]
private def omitHi7 : List ℕ := [349121508,409531205,463272529,513287582,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState7 : Saved := eval% run omitState6 omitGroup7
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge7 : run omitState6 omitGroup7 = omitState7 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood7 : Exact (referenceRun [1] [42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo7 omitHi7 omitState7 := by
  have fit : fits omitLo6 omitHi6 omitGroup7=true := by decide +kernel
  have checked := run_exact omitGroup7 [1] [26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo6 omitHi6 omitState6 fit omitGood6
  rw [omitEdge7] at checked
  exact checked

private def omitGroup8 : List Step := [⟨50015053,[0,0,0,0,0,0,0],[337322046,399136561,459546258,513287582,0,0,0]⟩,⟨53741324,[0,0,0,0,0,0,0],[326365858,391063370,452877885,513287582,0,0,0]⟩,⟨60409697,[0,0,0,0,0,0,0],[317565921,386775555,451473067,513287582,0,0,0]⟩,⟨61814515,[0,0,0,0,0,0,0],[0,379380436,448590070,513287582,0,0,0]⟩,⟨64697512,[0,0,0,0,0,0,0],[0,0,444077948,513287582,0,0,0]⟩,⟨69209634,[0,0,0,0,0,0,0],[0,0,0,513287582,0,0,0]⟩]
private def omitLo8 : List ℕ := [0,0,0,0,0,0,0]
private def omitHi8 : List ℕ := [0,0,0,513287582,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState8R0 : ℕ × ℕ := eval% rankPair (rankAfter omitState7 omitGroup8.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState8C0 : rankPair (rankAfter omitState7 omitGroup8.reverse 0) = omitState8R0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState8R1 : ℕ × ℕ := eval% rankPair (rankAfter omitState7 omitGroup8.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState8C1 : rankPair (rankAfter omitState7 omitGroup8.reverse 1) = omitState8R1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState8R2 : ℕ × ℕ := eval% rankPair (rankAfter omitState7 omitGroup8.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState8C2 : rankPair (rankAfter omitState7 omitGroup8.reverse 2) = omitState8R2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState8R3 : ℕ × ℕ := eval% rankPair (rankAfter omitState7 omitGroup8.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState8C3 : rankPair (rankAfter omitState7 omitGroup8.reverse 3) = omitState8R3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState8R4 : ℕ × ℕ := eval% rankPair (rankAfter omitState7 omitGroup8.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState8C4 : rankPair (rankAfter omitState7 omitGroup8.reverse 4) = omitState8R4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState8R5 : ℕ × ℕ := eval% rankPair (rankAfter omitState7 omitGroup8.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState8C5 : rankPair (rankAfter omitState7 omitGroup8.reverse 5) = omitState8R5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState8R6 : ℕ × ℕ := eval% rankPair (rankAfter omitState7 omitGroup8.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState8C6 : rankPair (rankAfter omitState7 omitGroup8.reverse 6) = omitState8R6 := by decide +kernel
private def omitState8 : Saved := [omitState8R0,omitState8R1,omitState8R2,omitState8R3,omitState8R4,omitState8R5,omitState8R6]
private theorem omitEdge8 (k : ℕ) (h : k ≤ 6) :
  row (unpack omitState8) k = row (unpack (run omitState7 omitGroup8)) k := by
  have point : row (unpack omitState8) k = rankAfter omitState7 omitGroup8.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨omitState8R0.1,omitState8R0.2⟩ : Window) = rankAfter omitState7 omitGroup8.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState8C0.symm).trans (unpack_pair _)
    · change (⟨omitState8R1.1,omitState8R1.2⟩ : Window) = rankAfter omitState7 omitGroup8.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState8C1.symm).trans (unpack_pair _)
    · change (⟨omitState8R2.1,omitState8R2.2⟩ : Window) = rankAfter omitState7 omitGroup8.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState8C2.symm).trans (unpack_pair _)
    · change (⟨omitState8R3.1,omitState8R3.2⟩ : Window) = rankAfter omitState7 omitGroup8.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState8C3.symm).trans (unpack_pair _)
    · change (⟨omitState8R4.1,omitState8R4.2⟩ : Window) = rankAfter omitState7 omitGroup8.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState8C4.symm).trans (unpack_pair _)
    · change (⟨omitState8R5.1,omitState8R5.2⟩ : Window) = rankAfter omitState7 omitGroup8.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState8C5.symm).trans (unpack_pair _)
    · change (⟨omitState8R6.1,omitState8R6.2⟩ : Window) = rankAfter omitState7 omitGroup8.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState8C6.symm).trans (unpack_pair _)
  exact point.trans (rank_match omitState7 omitGroup8 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood8 : Exact (referenceRun [1] [69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo8 omitHi8 omitState8 := by
  have fit : fits omitLo7 omitHi7 omitGroup8=true := by decide +kernel
  have checked := run_exact omitGroup8 [1] [42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo7 omitHi7 omitState7 fit omitGood7
  exact transfer_rows (omitEdge8) checked
private def insertLo0 : List ℕ := [0,0,0,0,0,24835158,754974720]
private def insertHi0 : List ℕ := [224719646,328222133,423630654,513287582,599257319,679910980,755499008]
private def selectedState : Saved := onlyRow omitState8 3
private def selectedRef : List ℕ := R87RankSplit.keepRow (referenceRun [1] [69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) 3

private theorem insertGood0 : Exact selectedRef insertLo0 insertHi0 selectedState := by
  intro k hk q cap lower upper
  rw [selectedState, onlyAt _ _ _ hk, selectedRef, R87RankSplit.kept _ _ _ hk]
  by_cases eq : k=3
  · subst k
    simp only [if_pos rfl]
    exact omitGood8 3 (by decide) q cap lower upper
  · simp [eq,empty,expanded]

private def insertGroup1 : List Step := [⟨75588028,[0,0,0,0,0,24835158,754974720],[192570334,300307674,403810161,499218682,588875610,674845347,755499008]⟩,⟨80653661,[0,0,0,0,0,24835158,754974720],[156628441,273223995,380961335,484463822,579872343,669529271,755499008]⟩,⟨85969737,[0,0,0,0,0,24835158,754974720],[114174575,242598178,359193732,466931072,570433559,665842080,755499008]⟩,⟨89656928,[0,0,0,0,0,24835158,754974720],[72938286,203831503,332255106,448850660,556588000,660090487,755499008]⟩,⟨95408521,[0,0,0,0,0,24835158,754974720],[24567019,168346807,299240024,427663627,544259181,651996521,755499008]⟩,⟨103502487,[0,0,0,0,0,24835158,754974720],[0,128069506,271849294,402742511,531166114,647761668,755499008]⟩]
private def insertLo1 : List ℕ := [0,0,0,0,0,24835158,754974720]
private def insertHi1 : List ℕ := [0,128069506,271849294,402742511,531166114,647761668,755499008]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState1R0 : ℕ × ℕ := eval% rankPair (rankAfter selectedState insertGroup1.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState1C0 : rankPair (rankAfter selectedState insertGroup1.reverse 0) = insertState1R0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState1R1 : ℕ × ℕ := eval% rankPair (rankAfter selectedState insertGroup1.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState1C1 : rankPair (rankAfter selectedState insertGroup1.reverse 1) = insertState1R1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState1R2 : ℕ × ℕ := eval% rankPair (rankAfter selectedState insertGroup1.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState1C2 : rankPair (rankAfter selectedState insertGroup1.reverse 2) = insertState1R2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState1R3 : ℕ × ℕ := eval% rankPair (rankAfter selectedState insertGroup1.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState1C3 : rankPair (rankAfter selectedState insertGroup1.reverse 3) = insertState1R3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState1R4 : ℕ × ℕ := eval% rankPair (rankAfter selectedState insertGroup1.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState1C4 : rankPair (rankAfter selectedState insertGroup1.reverse 4) = insertState1R4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState1R5 : ℕ × ℕ := eval% rankPair (rankAfter selectedState insertGroup1.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState1C5 : rankPair (rankAfter selectedState insertGroup1.reverse 5) = insertState1R5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState1R6 : ℕ × ℕ := eval% rankPair (rankAfter selectedState insertGroup1.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState1C6 : rankPair (rankAfter selectedState insertGroup1.reverse 6) = insertState1R6 := by decide +kernel
private def insertState1 : Saved := [insertState1R0,insertState1R1,insertState1R2,insertState1R3,insertState1R4,insertState1R5,insertState1R6]
private theorem insertEdge1 (k : ℕ) (h : k ≤ 6) :
  row (unpack insertState1) k = row (unpack (run selectedState insertGroup1)) k := by
  have point : row (unpack insertState1) k = rankAfter selectedState insertGroup1.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨insertState1R0.1,insertState1R0.2⟩ : Window) = rankAfter selectedState insertGroup1.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState1C0.symm).trans (unpack_pair _)
    · change (⟨insertState1R1.1,insertState1R1.2⟩ : Window) = rankAfter selectedState insertGroup1.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState1C1.symm).trans (unpack_pair _)
    · change (⟨insertState1R2.1,insertState1R2.2⟩ : Window) = rankAfter selectedState insertGroup1.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState1C2.symm).trans (unpack_pair _)
    · change (⟨insertState1R3.1,insertState1R3.2⟩ : Window) = rankAfter selectedState insertGroup1.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState1C3.symm).trans (unpack_pair _)
    · change (⟨insertState1R4.1,insertState1R4.2⟩ : Window) = rankAfter selectedState insertGroup1.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState1C4.symm).trans (unpack_pair _)
    · change (⟨insertState1R5.1,insertState1R5.2⟩ : Window) = rankAfter selectedState insertGroup1.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState1C5.symm).trans (unpack_pair _)
    · change (⟨insertState1R6.1,insertState1R6.2⟩ : Window) = rankAfter selectedState insertGroup1.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState1C6.symm).trans (unpack_pair _)
  exact point.trans (rank_match selectedState insertGroup1 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood1 : Exact (referenceRun selectedRef [103502487,95408521,89656928,85969737,80653661,75588028]) insertLo1 insertHi1 insertState1 := by
  have fit : fits insertLo0 insertHi0 insertGroup1=true := by decide +kernel
  have checked := run_exact insertGroup1 selectedRef [] insertLo0 insertHi0 selectedState fit insertGood0
  exact transfer_rows (insertEdge1) checked

private def insertGroup2 : List Step := [⟨107737340,[0,0,0,0,0,24835158,754974720],[0,89339658,235806846,379586634,510479851,638903454,755499008]⟩,⟨116595554,[0,0,0,0,0,24835158,754974720],[0,51179446,205935212,352402400,496182188,627075405,755499008]⟩,⟨128423603,[0,0,0,0,0,24835158,754974720],[0,19129424,179603049,334358815,480826003,624605791,755499008]⟩,⟨130893217,[0,0,0,0,0,24835158,754974720],[0,0,150022641,310496266,465252032,611719220,755499008]⟩,⟨143779788,[0,0,0,0,0,24835158,754974720],[0,0,124456749,293802429,454276054,609031820,755499008]⟩,⟨146467188,[0,0,0,0,0,24835158,754974720],[0,0,89182667,270923937,440269617,600743242,755499008]⟩]
private def insertLo2 : List ℕ := [0,0,0,0,0,24835158,754974720]
private def insertHi2 : List ℕ := [0,0,89182667,270923937,440269617,600743242,755499008]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState2R0 : ℕ × ℕ := eval% rankPair (rankAfter insertState1 insertGroup2.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState2C0 : rankPair (rankAfter insertState1 insertGroup2.reverse 0) = insertState2R0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState2R1 : ℕ × ℕ := eval% rankPair (rankAfter insertState1 insertGroup2.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState2C1 : rankPair (rankAfter insertState1 insertGroup2.reverse 1) = insertState2R1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState2R2 : ℕ × ℕ := eval% rankPair (rankAfter insertState1 insertGroup2.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState2C2 : rankPair (rankAfter insertState1 insertGroup2.reverse 2) = insertState2R2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState2R3 : ℕ × ℕ := eval% rankPair (rankAfter insertState1 insertGroup2.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState2C3 : rankPair (rankAfter insertState1 insertGroup2.reverse 3) = insertState2R3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState2R4 : ℕ × ℕ := eval% rankPair (rankAfter insertState1 insertGroup2.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState2C4 : rankPair (rankAfter insertState1 insertGroup2.reverse 4) = insertState2R4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState2R5 : ℕ × ℕ := eval% rankPair (rankAfter insertState1 insertGroup2.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState2C5 : rankPair (rankAfter insertState1 insertGroup2.reverse 5) = insertState2R5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState2R6 : ℕ × ℕ := eval% rankPair (rankAfter insertState1 insertGroup2.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState2C6 : rankPair (rankAfter insertState1 insertGroup2.reverse 6) = insertState2R6 := by decide +kernel
private def insertState2 : Saved := [insertState2R0,insertState2R1,insertState2R2,insertState2R3,insertState2R4,insertState2R5,insertState2R6]
private theorem insertEdge2 (k : ℕ) (h : k ≤ 6) :
  row (unpack insertState2) k = row (unpack (run insertState1 insertGroup2)) k := by
  have point : row (unpack insertState2) k = rankAfter insertState1 insertGroup2.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨insertState2R0.1,insertState2R0.2⟩ : Window) = rankAfter insertState1 insertGroup2.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState2C0.symm).trans (unpack_pair _)
    · change (⟨insertState2R1.1,insertState2R1.2⟩ : Window) = rankAfter insertState1 insertGroup2.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState2C1.symm).trans (unpack_pair _)
    · change (⟨insertState2R2.1,insertState2R2.2⟩ : Window) = rankAfter insertState1 insertGroup2.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState2C2.symm).trans (unpack_pair _)
    · change (⟨insertState2R3.1,insertState2R3.2⟩ : Window) = rankAfter insertState1 insertGroup2.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState2C3.symm).trans (unpack_pair _)
    · change (⟨insertState2R4.1,insertState2R4.2⟩ : Window) = rankAfter insertState1 insertGroup2.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState2C4.symm).trans (unpack_pair _)
    · change (⟨insertState2R5.1,insertState2R5.2⟩ : Window) = rankAfter insertState1 insertGroup2.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState2C5.symm).trans (unpack_pair _)
    · change (⟨insertState2R6.1,insertState2R6.2⟩ : Window) = rankAfter insertState1 insertGroup2.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState2C6.symm).trans (unpack_pair _)
  exact point.trans (rank_match insertState1 insertGroup2 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood2 : Exact (referenceRun selectedRef [146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028]) insertLo2 insertHi2 insertState2 := by
  have fit : fits insertLo1 insertHi1 insertGroup2=true := by decide +kernel
  have checked := run_exact insertGroup2 selectedRef [103502487,95408521,89656928,85969737,80653661,75588028] insertLo1 insertHi1 insertState1 fit insertGood1
  exact transfer_rows (insertEdge2) checked

private def insertGroup3 : List Step := [⟨154755766,[0,0,0,0,0,24835158,754974720],[0,0,55750202,243938433,425679703,595025383,755499008]⟩,⟨160473625,[0,0,0,0,0,24835158,754974720],[0,0,24748543,216223827,404412058,586153328,755499008]⟩,⟨169345680,[0,0,0,0,0,24835158,754974720],[0,0,0,194094223,385569507,573757738,755499008]⟩,⟨181741270,[0,0,0,0,0,24835158,754974720],[0,0,0,177657110,375835493,567310777,755499008]⟩,⟨188188231,[0,0,0,0,0,24835158,754974720],[0,0,0,146498789,365845341,564023724,755499008]⟩]
private def insertLo3 : List ℕ := [0,0,0,0,0,24835158,754974720]
private def insertHi3 : List ℕ := [0,0,0,146498789,365845341,564023724,755499008]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState3R0 : ℕ × ℕ := eval% rankPair (rankAfter insertState2 insertGroup3.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState3C0 : rankPair (rankAfter insertState2 insertGroup3.reverse 0) = insertState3R0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState3R1 : ℕ × ℕ := eval% rankPair (rankAfter insertState2 insertGroup3.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState3C1 : rankPair (rankAfter insertState2 insertGroup3.reverse 1) = insertState3R1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState3R2 : ℕ × ℕ := eval% rankPair (rankAfter insertState2 insertGroup3.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState3C2 : rankPair (rankAfter insertState2 insertGroup3.reverse 2) = insertState3R2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState3R3 : ℕ × ℕ := eval% rankPair (rankAfter insertState2 insertGroup3.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState3C3 : rankPair (rankAfter insertState2 insertGroup3.reverse 3) = insertState3R3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState3R4 : ℕ × ℕ := eval% rankPair (rankAfter insertState2 insertGroup3.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState3C4 : rankPair (rankAfter insertState2 insertGroup3.reverse 4) = insertState3R4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState3R5 : ℕ × ℕ := eval% rankPair (rankAfter insertState2 insertGroup3.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState3C5 : rankPair (rankAfter insertState2 insertGroup3.reverse 5) = insertState3R5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState3R6 : ℕ × ℕ := eval% rankPair (rankAfter insertState2 insertGroup3.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState3C6 : rankPair (rankAfter insertState2 insertGroup3.reverse 6) = insertState3R6 := by decide +kernel
private def insertState3 : Saved := [insertState3R0,insertState3R1,insertState3R2,insertState3R3,insertState3R4,insertState3R5,insertState3R6]
private theorem insertEdge3 (k : ℕ) (h : k ≤ 6) :
  row (unpack insertState3) k = row (unpack (run insertState2 insertGroup3)) k := by
  have point : row (unpack insertState3) k = rankAfter insertState2 insertGroup3.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨insertState3R0.1,insertState3R0.2⟩ : Window) = rankAfter insertState2 insertGroup3.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState3C0.symm).trans (unpack_pair _)
    · change (⟨insertState3R1.1,insertState3R1.2⟩ : Window) = rankAfter insertState2 insertGroup3.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState3C1.symm).trans (unpack_pair _)
    · change (⟨insertState3R2.1,insertState3R2.2⟩ : Window) = rankAfter insertState2 insertGroup3.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState3C2.symm).trans (unpack_pair _)
    · change (⟨insertState3R3.1,insertState3R3.2⟩ : Window) = rankAfter insertState2 insertGroup3.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState3C3.symm).trans (unpack_pair _)
    · change (⟨insertState3R4.1,insertState3R4.2⟩ : Window) = rankAfter insertState2 insertGroup3.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState3C4.symm).trans (unpack_pair _)
    · change (⟨insertState3R5.1,insertState3R5.2⟩ : Window) = rankAfter insertState2 insertGroup3.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState3C5.symm).trans (unpack_pair _)
    · change (⟨insertState3R6.1,insertState3R6.2⟩ : Window) = rankAfter insertState2 insertGroup3.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState3C6.symm).trans (unpack_pair _)
  exact point.trans (rank_match insertState2 insertGroup3 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood3 : Exact (referenceRun selectedRef [188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028]) insertLo3 insertHi3 insertState3 := by
  have fit : fits insertLo2 insertHi2 insertGroup3=true := by decide +kernel
  have checked := run_exact insertGroup3 selectedRef [146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028] insertLo2 insertHi2 insertState2 fit insertGood2
  exact transfer_rows (insertEdge3) checked

private def insertGroup4 : List Step := [⟨191475284,[0,0,0,0,0,24835158,754974720],[0,0,0,103602679,337974073,557320625,755499008]⟩,⟨198178383,[0,0,0,0,0,24835158,754974720],[0,0,0,59614193,301781062,536152456,755499008]⟩,⟨219346552,[0,0,0,0,0,24835158,754974720],[0,0,0,20621170,278960745,521127614,755499008]⟩,⟨234371394,[0,0,0,0,0,24835158,754974720],[0,0,0,0,254992564,513332139,755499008]⟩,⟨242166869,[0,0,0,0,0,24835158,754974720],[0,0,0,0,230436291,497159433,755499008]⟩]
private def insertLo4 : List ℕ := [0,0,0,0,0,24835158,754974720]
private def insertHi4 : List ℕ := [0,0,0,0,230436291,497159433,755499008]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState4R0 : ℕ × ℕ := eval% rankPair (rankAfter insertState3 insertGroup4.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState4C0 : rankPair (rankAfter insertState3 insertGroup4.reverse 0) = insertState4R0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState4R1 : ℕ × ℕ := eval% rankPair (rankAfter insertState3 insertGroup4.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState4C1 : rankPair (rankAfter insertState3 insertGroup4.reverse 1) = insertState4R1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState4R2 : ℕ × ℕ := eval% rankPair (rankAfter insertState3 insertGroup4.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState4C2 : rankPair (rankAfter insertState3 insertGroup4.reverse 2) = insertState4R2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState4R3 : ℕ × ℕ := eval% rankPair (rankAfter insertState3 insertGroup4.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState4C3 : rankPair (rankAfter insertState3 insertGroup4.reverse 3) = insertState4R3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState4R4 : ℕ × ℕ := eval% rankPair (rankAfter insertState3 insertGroup4.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState4C4 : rankPair (rankAfter insertState3 insertGroup4.reverse 4) = insertState4R4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState4R5 : ℕ × ℕ := eval% rankPair (rankAfter insertState3 insertGroup4.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState4C5 : rankPair (rankAfter insertState3 insertGroup4.reverse 5) = insertState4R5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState4R6 : ℕ × ℕ := eval% rankPair (rankAfter insertState3 insertGroup4.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState4C6 : rankPair (rankAfter insertState3 insertGroup4.reverse 6) = insertState4R6 := by decide +kernel
private def insertState4 : Saved := [insertState4R0,insertState4R1,insertState4R2,insertState4R3,insertState4R4,insertState4R5,insertState4R6]
private theorem insertEdge4 (k : ℕ) (h : k ≤ 6) :
  row (unpack insertState4) k = row (unpack (run insertState3 insertGroup4)) k := by
  have point : row (unpack insertState4) k = rankAfter insertState3 insertGroup4.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨insertState4R0.1,insertState4R0.2⟩ : Window) = rankAfter insertState3 insertGroup4.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState4C0.symm).trans (unpack_pair _)
    · change (⟨insertState4R1.1,insertState4R1.2⟩ : Window) = rankAfter insertState3 insertGroup4.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState4C1.symm).trans (unpack_pair _)
    · change (⟨insertState4R2.1,insertState4R2.2⟩ : Window) = rankAfter insertState3 insertGroup4.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState4C2.symm).trans (unpack_pair _)
    · change (⟨insertState4R3.1,insertState4R3.2⟩ : Window) = rankAfter insertState3 insertGroup4.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState4C3.symm).trans (unpack_pair _)
    · change (⟨insertState4R4.1,insertState4R4.2⟩ : Window) = rankAfter insertState3 insertGroup4.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState4C4.symm).trans (unpack_pair _)
    · change (⟨insertState4R5.1,insertState4R5.2⟩ : Window) = rankAfter insertState3 insertGroup4.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState4C5.symm).trans (unpack_pair _)
    · change (⟨insertState4R6.1,insertState4R6.2⟩ : Window) = rankAfter insertState3 insertGroup4.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState4C6.symm).trans (unpack_pair _)
  exact point.trans (rank_match insertState3 insertGroup4 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood4 : Exact (referenceRun selectedRef [242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028]) insertLo4 insertHi4 insertState4 := by
  have fit : fits insertLo3 insertHi3 insertGroup4=true := by decide +kernel
  have checked := run_exact insertGroup4 selectedRef [188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028] insertLo3 insertHi3 insertState3 fit insertGood3
  exact transfer_rows (insertEdge4) checked

private def insertGroup5 : List Step := [⟨258339575,[0,0,0,0,0,24835158,754974720],[0,0,0,0,209096847,488775866,755499008]⟩,⟨266723142,[0,0,0,0,0,24835158,754974720],[0,0,0,0,168819087,475819989,755499008]⟩,⟨279679019,[0,0,0,0,0,24835158,754974720],[0,0,0,0,136755965,448498106,755499008]⟩,⟨307000902,[0,0,0,0,0,24835158,754974720],[0,0,0,0,86831168,443756867,755499008]⟩,⟨311742141,[0,0,0,0,0,24835158,754974720],[0,0,0,0,25548202,398573309,755499008]⟩,⟨356925699,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,382473901,755499008]⟩]
private def insertLo5 : List ℕ := [0,0,0,0,0,24835158,754974720]
private def insertHi5 : List ℕ := [0,0,0,0,0,382473901,755499008]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState5R0 : ℕ × ℕ := eval% rankPair (rankAfter insertState4 insertGroup5.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState5C0 : rankPair (rankAfter insertState4 insertGroup5.reverse 0) = insertState5R0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState5R1 : ℕ × ℕ := eval% rankPair (rankAfter insertState4 insertGroup5.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState5C1 : rankPair (rankAfter insertState4 insertGroup5.reverse 1) = insertState5R1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState5R2 : ℕ × ℕ := eval% rankPair (rankAfter insertState4 insertGroup5.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState5C2 : rankPair (rankAfter insertState4 insertGroup5.reverse 2) = insertState5R2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState5R3 : ℕ × ℕ := eval% rankPair (rankAfter insertState4 insertGroup5.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState5C3 : rankPair (rankAfter insertState4 insertGroup5.reverse 3) = insertState5R3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState5R4 : ℕ × ℕ := eval% rankPair (rankAfter insertState4 insertGroup5.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState5C4 : rankPair (rankAfter insertState4 insertGroup5.reverse 4) = insertState5R4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState5R5 : ℕ × ℕ := eval% rankPair (rankAfter insertState4 insertGroup5.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState5C5 : rankPair (rankAfter insertState4 insertGroup5.reverse 5) = insertState5R5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState5R6 : ℕ × ℕ := eval% rankPair (rankAfter insertState4 insertGroup5.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState5C6 : rankPair (rankAfter insertState4 insertGroup5.reverse 6) = insertState5R6 := by decide +kernel
private def insertState5 : Saved := [insertState5R0,insertState5R1,insertState5R2,insertState5R3,insertState5R4,insertState5R5,insertState5R6]
private theorem insertEdge5 (k : ℕ) (h : k ≤ 6) :
  row (unpack insertState5) k = row (unpack (run insertState4 insertGroup5)) k := by
  have point : row (unpack insertState5) k = rankAfter insertState4 insertGroup5.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨insertState5R0.1,insertState5R0.2⟩ : Window) = rankAfter insertState4 insertGroup5.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState5C0.symm).trans (unpack_pair _)
    · change (⟨insertState5R1.1,insertState5R1.2⟩ : Window) = rankAfter insertState4 insertGroup5.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState5C1.symm).trans (unpack_pair _)
    · change (⟨insertState5R2.1,insertState5R2.2⟩ : Window) = rankAfter insertState4 insertGroup5.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState5C2.symm).trans (unpack_pair _)
    · change (⟨insertState5R3.1,insertState5R3.2⟩ : Window) = rankAfter insertState4 insertGroup5.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState5C3.symm).trans (unpack_pair _)
    · change (⟨insertState5R4.1,insertState5R4.2⟩ : Window) = rankAfter insertState4 insertGroup5.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState5C4.symm).trans (unpack_pair _)
    · change (⟨insertState5R5.1,insertState5R5.2⟩ : Window) = rankAfter insertState4 insertGroup5.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState5C5.symm).trans (unpack_pair _)
    · change (⟨insertState5R6.1,insertState5R6.2⟩ : Window) = rankAfter insertState4 insertGroup5.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState5C6.symm).trans (unpack_pair _)
  exact point.trans (rank_match insertState4 insertGroup5 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood5 : Exact (referenceRun selectedRef [356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028]) insertLo5 insertHi5 insertState5 := by
  have fit : fits insertLo4 insertHi4 insertGroup5=true := by decide +kernel
  have checked := run_exact insertGroup5 selectedRef [242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028] insertLo4 insertHi4 insertState4 fit insertGood4
  exact transfer_rows (insertEdge5) checked

private def insertGroup6 : List Step := [⟨373025107,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,354438833,755499008]⟩,⟨401060175,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,336876729,755499008]⟩,⟨418622279,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,318744070,755499008]⟩,⟨436754938,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,312570951,755499008]⟩,⟨442928057,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,293658512,755499008]⟩,⟨461840496,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,260799859,755499008]⟩,⟨494699149,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,240261428,755499008]⟩,⟨515237580,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,219090018,755499008]⟩]
private def insertLo6 : List ℕ := [0,0,0,0,0,24835158,754974720]
private def insertHi6 : List ℕ := [0,0,0,0,0,219090018,755499008]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState6 : Saved := eval% run insertState5 insertGroup6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertEdge6 : run insertState5 insertGroup6 = insertState6 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood6 : Exact (referenceRun selectedRef [515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028]) insertLo6 insertHi6 insertState6 := by
  have fit : fits insertLo5 insertHi5 insertGroup6=true := by decide +kernel
  have checked := run_exact insertGroup6 selectedRef [356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028] insertLo5 insertHi5 insertState5 fit insertGood5
  rw [insertEdge6] at checked
  exact checked

private def insertGroup7 : List Step := [⟨536408990,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,211889998,755499008]⟩,⟨543609010,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,189854568,755499008]⟩,⟨565644440,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,167155919,755499008]⟩,⟨588343089,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,151648530,755499008]⟩,⟨603850478,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,143780875,755499008]⟩,⟨611718133,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,94948250,755499008]⟩,⟨660550758,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,52069024,755499008]⟩,⟨703429984,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,43248693,755499008]⟩,⟨712250315,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,25359446,755499008]⟩,⟨730139562,[0,0,0,0,0,0,754974720],[0,0,0,0,0,0,755499008]⟩,⟨757602647,[0,0,0,0,0,0,754974720],[0,0,0,0,0,0,755499008]⟩]
private def insertLo7 : List ℕ := [0,0,0,0,0,0,754974720]
private def insertHi7 : List ℕ := [0,0,0,0,0,0,755499008]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState7 : Saved := eval% run insertState6 insertGroup7
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertEdge7 : run insertState6 insertGroup7 = insertState7 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood7 : Exact (referenceRun selectedRef [757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028]) insertLo7 insertHi7 insertState7 := by
  have fit : fits insertLo6 insertHi6 insertGroup7=true := by decide +kernel
  have checked := run_exact insertGroup7 selectedRef [515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028] insertLo6 insertHi6 insertState6 fit insertGood6
  rw [insertEdge7] at checked
  exact checked

private abbrev terminal : Window := row (unpack insertState7) 6

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def mask_exact : FourthExchange.GlobalLow.slice terminal.bits terminal.offset 754974720 524288 = modelMask :=
  by decide +kernel

theorem result (i : ℕ) (inside : i<524288) :
    modelMask.testBit i = R87RankSplit.branch 755499007 3 lowWeights highWeights (754974720+i) := by
  rw [←mask_exact, FourthExchange.GlobalLow.bit_slice _ _ _ _ _ inside]
  have clipped := insertGood7 6 (by decide) (754974720+i) (by change 754974720+i≤755499007; omega)
    (by change 754974720≤754974720+i; omega) (by change 754974720+i<755499008; omega)
  have lowOrder : [69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] = lowWeights := by decide +kernel
  have highOrder : [757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028] = highWeights := by decide +kernel
  simpa only [expanded,terminal,selectedRef,shared_reference,lowOrder,highOrder,R87RankSplit.branch]
    using clipped

end HighBand

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro i inside
  exact HighBand.result i inside
