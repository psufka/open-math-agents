import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
namespace R87SeedPartition
open FourthQuotientCount R87RankSplit

/-- Split a seed at the sum threshold, retaining its absolute bit positions. -/
private def partBits (upper : Bool) (cut bits : ℕ) : ℕ :=
  if upper then (bits >>> cut) <<< cut else bits &&& ((1 <<< cut)-1)

private theorem parts_join (cut bits : ℕ) :
    partBits false cut bits ||| partBits true cut bits = bits := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases low : i < cut
  · have below : ¬ (cut ≤ i) := by omega
    simp [partBits,Nat.testBit_lor,Nat.testBit_land,Nat.testBit_shiftLeft,
      Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,low,below]
  · have upper : cut ≤ i := by omega
    simp [partBits,Nat.testBit_lor,Nat.testBit_land,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
      Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,low,upper,show cut+(i-cut)=i by omega,
      show i-cut+cut=i by omega]

private def seed (upper : Bool) (cut : ℕ) (rows : List ℕ) (rank : ℕ) : List ℕ :=
  (List.range 7).map (fun j => if j=rank then partBits upper cut (lookup rows rank) else 0)

private theorem seed_at (upper : Bool) (cut : ℕ) (rows : List ℕ) (rank j : ℕ) (hj:j≤6) :
    lookup (seed upper cut rows rank) j =
      if j=rank then partBits upper cut (lookup rows rank) else 0 := by
  simp [seed,lookup,List.getElem?_range (show j<7 by omega)]

private def branch (cut : ℕ) (upper : Bool) (cap rank : ℕ) (lo hi : List ℕ) (q : ℕ) : Bool :=
  (lookup (ref cap (seed upper cut (ref cap [1] lo) rank) hi) 6).testBit q

private theorem split (cut cap rank : ℕ) (lo hi : List ℕ) (q : ℕ) (h:q≤cap) :
    R87RankSplit.branch cap rank lo hi q =
      (branch cut false cap rank lo hi q || branch cut true cap rank lo hi q) := by
  let x := ref cap [1] lo
  let l := seed false cut x rank
  let r := seed true cut x rank
  have same : ∀ j≤6, lookup (mergeRows l r) j=lookup (keepRow x rank) j := by
    intro j hj
    rw [merged _ _ _ hj,kept _ _ _ hj]
    dsimp only [l,r]
    rw [seed_at _ _ _ _ _ hj,seed_at _ _ _ _ _ hj]
    by_cases eq:j=rank
    · simp [eq,parts_join]
    · simp [eq]
  have consecutive := ref_congr cap (mergeRows l r) (keepRow x rank) hi same 6 (by decide)
  change (lookup (ref cap (keepRow x rank) hi) 6).testBit q = _
  rw [← consecutive,ref_merge _ _ _ _ 6 (by decide) q h]
  rfl

end R87SeedPartition
namespace R87SeedMask
private def seedBits (values lo hi : Nat) : Nat :=
  (((values >>> lo) &&& (2^(hi-lo)-1)) <<< lo)

private theorem seedBits_at (values lo hi q : Nat) :
    (seedBits values lo hi).testBit q =
      (decide (lo ≤ q ∧ q < hi) && values.testBit q) := by
  by_cases lower : lo ≤ q
  · have exactIndex : lo+(q-lo)=q := by omega
    have upper : q-lo<hi-lo ↔ q<hi := by omega
    simp [seedBits, Nat.testBit_shiftLeft, Nat.testBit_land, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one, lower, upper, exactIndex, Bool.and_comm]
  · simp [seedBits, Nat.testBit_shiftLeft, lower]

private theorem clipped_seed_exact (actual reference lo hi q : Nat)
    (fit : lo ≤ q → q < hi → actual.testBit q = reference.testBit q) :
    (seedBits actual lo hi).testBit q = (seedBits reference lo hi).testBit q := by
  rw [seedBits_at, seedBits_at]
  by_cases inside : lo ≤ q ∧ q < hi
  · simp [inside, fit inside.1 inside.2]
  · simp [inside]

private theorem clipped_seed_zero_outside (actual lo hi q : Nat)
    (outside : ¬ (lo ≤ q ∧ q < hi)) :
    (seedBits actual lo hi).testBit q = false := by
  simp [seedBits_at, outside]
end R87SeedMask

namespace R87SeedPartition
open FourthQuotientCount R87RankSplit

private def intervalSeed (a b : ℕ) (rows : List ℕ) (rank : ℕ) : List ℕ :=
  (List.range 7).map (fun j => if j=rank then R87SeedMask.seedBits (lookup rows rank) a b else 0)

private theorem intervalSeedAt (a b : ℕ) (rows : List ℕ) (rank j : ℕ) (within : j ≤ 6) :
    lookup (intervalSeed a b rows rank) j =
      if j=rank then R87SeedMask.seedBits (lookup rows rank) a b else 0 := by
  simp [intervalSeed,lookup,List.getElem?_range (show j<7 by omega)]

private def intervalBranch (a b cap rank : ℕ) (lo hi : List ℕ) (q : ℕ) : Bool :=
  (lookup (ref cap (intervalSeed a b (ref cap [1] lo) rank) hi) 6).testBit q

private theorem intervalBitsJoin (a b c values : ℕ) (ab : a ≤ b) (bc : b ≤ c) :
    R87SeedMask.seedBits values a b ||| R87SeedMask.seedBits values b c =
      R87SeedMask.seedBits values a c := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_lor,R87SeedMask.seedBits_at]
  by_cases lower : a ≤ i
  · by_cases middle : b ≤ i
    · have beforeMiddle : ¬ (i < b) := by omega
      simp [lower,middle,beforeMiddle]
    · have beforeMiddle : i < b := by omega
      have beforeEnd : i < c := by omega
      simp [lower,middle,beforeMiddle,beforeEnd]
  · have notMiddle : ¬ (b ≤ i) := by omega
    simp [lower,notMiddle]

private theorem intervalBranchJoin (a b c cap rank : ℕ) (lo hi : List ℕ) (q : ℕ)
    (ab : a ≤ b) (bc : b ≤ c) (bounded : q ≤ cap) :
    intervalBranch a c cap rank lo hi q =
      (intervalBranch a b cap rank lo hi q || intervalBranch b c cap rank lo hi q) := by
  let x := ref cap [1] lo
  let l := intervalSeed a b x rank
  let r := intervalSeed b c x rank
  let target := intervalSeed a c x rank
  have same : ∀ j≤6, lookup (mergeRows l r) j=lookup target j := by
    intro j hj
    rw [merged _ _ _ hj]
    dsimp only [l,r,target]
    rw [intervalSeedAt _ _ _ _ _ hj,intervalSeedAt _ _ _ _ _ hj,intervalSeedAt _ _ _ _ _ hj]
    by_cases eq : j=rank
    · subst j
      simp only [if_pos rfl]
      exact intervalBitsJoin _ _ _ _ ab bc
    · simp [eq]
  have result := ref_congr cap (mergeRows l r) target hi same 6 (by decide)
  change (lookup (ref cap target hi) 6).testBit q = _
  rw [←result, ref_merge _ _ _ _ 6 (by decide) q bounded]
  rfl

private theorem firstInterval (cut values : ℕ) :
    R87SeedMask.seedBits values 0 cut = partBits false cut values := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [R87SeedMask.seedBits_at]
  simp [partBits,Nat.testBit_land,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,Bool.and_comm]

private theorem lowerInterval (cut cap rank : ℕ) (lo hi : List ℕ) (q : ℕ) :
    intervalBranch 0 cut cap rank lo hi q = branch cut false cap rank lo hi q := by
  unfold intervalBranch branch
  have eq : intervalSeed 0 cut (ref cap [1] lo) rank = seed false cut (ref cap [1] lo) rank := by
    simp only [intervalSeed,seed,firstInterval]
  rw [eq]

end R87SeedPartition
namespace HighBand
open Finset FourthWindow FourthWindowCheckpoint FourthQuotientCount
open FourthExchange FourthExchange.Numeric

private abbrev rank : ℕ := 6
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
private def modelMask : ℕ := 0x3089828604008020048d01e000a8200404600000001902812002880300512200841433280804000c00000010660841003c300009023000100003080012420021010885800004100600060831001902000020018180002062f08400802400081100008c00044002002083090002000020209743008400040080080010a08210c0206080000000200034080049140498120d01800a0222080080110004a000c8040100004380744201c220a0402800000010100900e102001c102520200a088302020080c2020300120000000c01446000240cc42802100008004709808080800060d4020a300048008000020085000294100300080040000044400102a1820480940000008cca040002c1382000108008080110402a20800018800401300200440011206000808504200199a0049860040000400248411001a84084010005200401214020080000c020130049080004022009142809401020024110080000011000c02982008822098000600030c000c0002040880024000200040000c8004104000805e4000040000444140248080a441080081001208020181c08a8062018330008220a00c4280b04200080c1002403606140404400421a204000c30020104000085104680412004641003002ac401240820011108c04441e218004040402060860930000812200000000420c8000008208011204200120000a0020050448160841080000000482870e03002a20000080014004808840000042000c10a0881000110808080021003840448400320820044844192144002821c022a08001001003340820048300220904808260006111488005200111823a01100142001440020121000480040086052800211062010500481122106020080900605b0100820204070211044002140080c041854147004100000c04000120000000200100151c080200808800812000009a2820001000c020c824a0144034012000403002240014363c0080a00890820245006281800940400010004010900001068002008004118a410a08004000001284811000040a00018442044400402008a00005800210800060022000818204002409504211b68083c1000000c1a060800800a0150a100c000c0d0a34008400481500000090100124088119448150001000087600104090400624e324800050c08009100002206101408001ca004100040008620120011a084800020000100000400508428180043c01a80000000822400000045a01481081082010018a20000b429010000018004080008222100c010108800480899002001810004000010030a0002002800000200001400082862006501010a002520003060908c23400000901010298208202801a0101000410018010000800b22884200a1000340c0001400882942010100150048002828400260002000880022204a3003084804000412088100c410020c1080409005002208522813081010b82a002250008501602e1803289a040b0e0062481004044290820000c240010001001220001200000200a000000400402201820004008081092200230203031444001c0000208253200442008182440c800490600b00000201840440208203138004104010000060884a100001000082480401000110400c4c120065106220d314400006001800c0000480002010220048708400040814000280440800108470008008050826000801881400466202080440c3811c06800200400300018882218152000022200004800011f00421021028649300010002800804054000404087a20304800410012d2980400c2a1000140241000220100192048004000400004004808209000000130b00a4040004080000105520e2400080200201a90c008800004401000802082508c00008220200090806a00080012100902043004c021045021248110180028000100818208300222002c044102001400002890200280820044000006004810000001045007000a00110004030080845082b00080200150400c00200ca04c80c210810004300040120000800300251208800282802159410c013004618a084128490001900c88410160000008c2c08c010001041481000000848200308070041000000202001208010010100400441049100884404c40028003086000910001c801690230100802251208920444c15230020088b4a4409c08800c450c2000060088200a002080c0000ce80022c00008010028004404804021202841024000012c1054180028310800d0002c428000004c282000406400a12009001804401200854000201040000c02844008021080103101400104d1322a0800810080002000100012264400830013002040c028035408100020004c0a0001102204c002810201001c00002004184100408c002300490001c21048081048002608506808292060004810005f00100c0802002210000300004040880201020cc94010aa200044820040845aa1122088004820200c1124080400038069008940280004104000002040840000c09080036009080411040018053500000286440000040a0006814613400c228082c0a00009b04003207808264021402422101800204008500200100070202000082204000800000e00100001844c10101808820682e400a1000008004018288040004000a40808830408500e7040624000118008000420831e8002002280892044880a000481008406001004180020a0a80408820c10104200be04cc220201206148400889c2512000509b4002040000c404348800400920040900c100004a00068504c02054180200000c128008450063880001801408000a0842001082110700009000c010400030484420b4010410004901180084c00880700000480804024102804182200e110008404310000810002c02002042040010a00091444038010000200400c0041000000000000408540060404212024480006302418808682a008002074008886080910f2c001078191103a410100010450018210051a09804400440040883084200c2f4c84220200010081004140c000802008010308008000108010880442384445100001000c1350480204418204082c00800900800011710820806e830644008002188a240c91040001100101001224a432c25804d8400200412f1018040202106512600430002001044200300020002000443000081000004082909200010020381500588302020c14800008220a009028402002000090202200000c3140040012a11948480020401c0819e05002000020040208008c0474888128000038090030528308c40e6c0202084084005210008001c032208415000036000190005002c002209308080c18d201004c109000020001944080144004500100040800248102044100100000a00010020010b8004610b40890100013104288040724001020800483409304361d002348100100040058820cd02090042010100200000e30200830811280021000046100220816809042100040808200000260200070020020122004052014020010001a8880e10144006520840000b23092028a810053098000900080000100040a083780344004080800800402424130003000480080000100420440000801000008404001495501000001010da080051604084002228408112a458c40d10230051200000040040e244080080000020025002a040082805108800100c0102110210204000411228020200480380000210010080f0920005112a0800002020581608818c40201022a4231210420691c4080508088990040c1100000498400234000030004d024802041004904000284800a28030008884000c312801201000008910860a0212e000080582540220008010b0014101a00004000020000922510204420200240041004001208c0000880080a2a10000000c006821044100044114025801208802885081101000040104c5800443114202300200102340822cc0c0c4001188101448020089d380208000004050001200600000830c31a01002880060040108010840421101b458208840a048e20429838588010806838200802c4b060002821488406100080101a4c0025f00100160444022110c0800e01800089000401a10430000400b3412005143a002438808980d00084c810400a690081000a8c04400020100102441200900a01003001100102428022013040024009100108810400100000001a40200010080008011100050202c000442200480026208800098004001bb0a0800400005081004400e000010001840c00107800000632c4000104008300018014000000081000902848260980448022101010102004400c0100040c010010980089230410000024108001000a00082002250010cb801100002008a2a9401000100800000200008000002784008080140011108c00404848411448000000000002041a8a0100004b1920900200982908001000000008a0200110402810c00c6481110410000201380001106028294c000604101000c08452121509a0520a32006014088106401008100a20610000001001082804018262214550081044002880227810610080200019000188001451002942300068060002006501044c120048000080a00600025a21002284d89060800042a008f4100285100209450004462542b0201c400c044c20000208824a08003a100171d800000282085106000982006020409c08400070102850080a000111004c408008440000a400000180106c09241280a9840104608140004084e3a00d12004000610102800c200410e8a00003200010504180742823061c00000010000441890008001000200402000408100080460094000012220412208400080ca816200011102620100041840020121110300082900480140404020050015080400000000000101808000080002046400106008228620040d4000043086001a0008101080142020820384002820300188144000c202640203500c4204002021110204050400110080000011040400610002200f9722004063052004002201000a00f84208800008104024801101580028003140022544020b000420a21080020005540200029800209142000000120881089800080064681002403410030620400122080041824c108801c4110844124004c0400200420048088040000701230840000328000000c810108290000a0e611900008040044805102804180000a08100044a00100890404840000a180004403000000001a80320210000080140000412018205000093a0d8100832000004000104f1006040c02c005802011000220002062914a005884400d0804020610040020c000000449846041236008080680c0002000804200200690a400021c0040004320310a00c454040004c0048a0200a083060a2245100600808404006041830548004200800018001060f4000002004350415a8490496310220001482238002090062291041814800102489a83050002000000c020000e81001960064000000404742028070181d80044508110a81400020058000400180010008804000c40013062000801404900000820240102001400a0100000000440300006480000880810200a040009087004001400a10084120180204180500040008430408061000510441400440730280220000020002002080828000000048a22100005101241100819014000081001000020200000d00000a000009850100000201009048550801601008002c490081921000a020c0080048000060012804143104010001130401024000082024d0001004080c000120080100c01a048005a44410209880429002002086010082854860800010003244b88209020004030040800804206508a80000a782408000590020080100040222a000080001030001819400202c000888004102094808484281180050ac60405540020041004092510021244100400100100302a2008850a440110991254008040910340800000202ac00602c80000402080022020028c01083480800001800e34400202010041a20004104c0a4000102100100000013909644f000008840200822802010a104c010c1020080004112200811180002041c80800e000287003d40c0005832080cc3a4208d100208448a940094880010a80c585ce1020400800484490051002ac09b240980201929001101000104a0014c410802800001540b00180088028820010844800020200e8000020582151280008241000200649022000010280004010200c00000000010804000200100e5004046c000301080134008100c300008c0000740c28000031000e7002000120049020418404009009151280000410a23c0090280608c4000000240108008491011024c000099300080c085012a8800000010e6008208000000b058e0083800000b3486841203800600001000280c21000821011043101a8051400082118080000400081010491000401600000500001042008060492306008000400800808001300004118004200800400000a01805400b4824210c600008860484808d4014400a40001020120108418000000401a4100804011000021080004000900104420e21000100440a20102088d0900600d00800061146c082004049020100049220817430009620001404888100200001010001000204220008104d0001400410084824601000050182000800490020094018002004408000110505883220080c6864a01c2000202400230208281000106050200c012008858000c0050002000480040566c4002200040a4000b82501889000100021074402092524801825000601c400e02820460807c082800c141001802203190002200e016821000c2a818231e800600120078882a0101400800202080180200318401020000a00041902a001040003204800020006600a0000000031010180000400805104a8000c2730050042093840000140400004020000420e438211000a0030004212c100200608095801100002002042104002910c0048284000010080008600ac1201206054030100a1005a10012200608a00111040041264084000830820934c002509002060101244000008080405000200000003b0800092c000320610002a40048a820004a240100300080050228058018400800141184320089000e0dc3022108400000a0080220180000040a001a02208030402002cc1200408a0581030181003440404800000404040811002080104405a24412040000200408404388d008c04200820048a81450880100082a04618000020820000802110002002418150046112001000480400002a0202020020040081000011000180440002100038c04000628000024204441300158408420014005202000004210108008400000100102040000008210060000c0800883250618912042042010a0a1104003800100000000a80031000452000300000cc9022c020090a0a0c280100800400120200246020005424008741080030021230020004000100c8480886000000000440028090084000004000208082020077108000040002020c15020402011904000658040806800481140820889206c080100c100024204004808c401300b084380610470009008840809130a05100020401801184080042b0040cf20821001108c108340000200060010a0082841a00064220004800104400140042a40108000020012400008002082e24200100200022800a1200820000000800840140024084020010080020d21504800000500200120000020188250040108885c102010002008800e1000007048000301009a0000200038082264000010008a20010000004c06880840100180000a0a04004080006408206000008243002801005200201c00400010040122081100012100901004000000180428000000c2000180400044002880221000020010000a040230300481520000d48cc08124070200000080c001a850000000c02008088520420201880460404200088048204c12120494141802002442c00400420084049b20021109a10822018880820840002208102000610500041120021080300040180000a130180020140003400848022000000004b0920300090922c2222300301540748000000018a4000200220c0263202000268088100120120c470000021204068000a04090800004440240888c0020100000880200201003103004000c4038400000230801002ac424104490810080c2080981881a00021008080440400210a08004e188c004400301018485a4480411014114040a040420000020048504001004401341000900841502204042800a300002c09c402e002048101040c000000890a2082080088a588003314048048062411049100000420002000004220801001008c005020123504a4581121008018012012030068403222160884710a082084088c002108100239240090502080020180100007018410009200300310cc82445000408002a204a404822000389000880005010008000000008b010260800400020000826040920340781040022000444000083008200c804249410885004680203ea20c004004081000a420061190100020282000430028460260041581e810080010144238940004000901028080001a08664000048080010407c100482004113298804004002001202004024008302410858830004810446151228300042000120200008082040200500240c81200480002400048099440021000001280802041440210029540429440200802014000000845240082048000400000d004140000028030409902100202008100804c000050c008416000000c016125000000956004100a001004a000000121040600008200040a0c050004881000002001c086c000428e0004061000f001044120208000298a0004a00089700e10051800010044102318100ab20640268190801400000482400000600201a9021202001808824403800000900042008178280008000b040a1000900481818012d800a24020002400005090610006808810004c14020c039001044806000204b100000240840850101e48004500008402b24219081804603100640084000a2281204085002f00108180230000012000c20000208cc80014022002101402400011310400249446010041040100060008888224003181c03b0001420800024004030580e4042200c08c00088002100100012424021010000001040b1ad00000654980100040656100103509220020084814840002684100dd0000011a008c110800821082020010800103204000402400b00080041140220020000000104c3810e08a11200000c421d800841482400c001c00001082004000000384295001000800810000104304310c310108000080911020c8000811290080042411004540140204006902014082805020980106820021001826000102102010400010c020090a0040130000080218300140008041002400800c006000018c10060000103000502026014200250e0840300108a1a408040208840002002200120000204020020107203086194059a0010001000010f500008120000440404022800282182104008000400b0042304000414250409186410240105288042000080000c21100440105180028080880040844040088000404801001400146282428016120404a040249000a090402001881000828008252a0684012904981000048000028c400000154844844404001400000238001803241485020018215000035048000a041023800005840080000c1048046044800040402200010080cc2040101000041040003200001c200c13050009180a0011050a80251020c00000000000000000002404030088000258030020c40400080401008800000022a80842200001010a00000820091101080002800020009200600142440082410000004240200c20220444040202210500520880008a82044802008000240800080a010021002003100208804281400880008ca000011108922303000400003020000c4800800000508100408801021006000282100000882020402281011004b0800701004000700201d8000000092088003044010401240001060120008088000d925000010c0480249000c000380300900004c000120c1800004800001200400400180880100201020008014218801403602025140180300400220202808000240012008b081000444060a0402880050000800004000204300020030100242000010061811000000100000220a30406101900080a850244504304001010010004c702142480080a4040008a00440d26100014108002408000280402001000101080c24728008000406002420110a0560010061600004000011000002679540008000642260184099200074180084084080c9824c0098600041d800002400022966008081200410a018002240a10008a050255808050840001c01900402a48ab08844881440019200118901220051800029048004084040420100020a10248004180040114032508000040a29221240440c400003029080c120008980c0010002211145102012088100020022214010010810411001a1480204802223000440481282106200200200c02413020043040486220634120010065a008409002028442048288c08828420115088405002001102c040003000c00000542b0200050c400010829000c010020110a0c460823085260006a2a04008048004201023000080411080000014228080010000028204080884004a123000028401800000008040000180040c0202c042a041010001a0248002290612200000080800800000051430632a101240010825808008194080010029410004020080001c010100029200a252000a18808a2040110018040018002700104c840222c4040150404c40892000804040003008420118025128080000110080140800c02880004d0100020210048008001200041420480020000126242160008204c00082411001001102061e003000041208c0822002001011080400000720000b8000080011924810213202847100060478001a8008c0000c00914004300201982404a1140108089008c0a0120e9020000003004006080009010092081206a44205a42e00202881c2840842410001822002200452480400030058008004080004904000c00a201e08400000c2000180000c01008050d808044001540400088d22204010420030009121002002001c0808059000008046000000018805482200400820000004021000080820052000104200001820080082048920100000080010200400b0448a10008010821020680184026001000084020322106001000140002009c220808011d00030002400110cc04100100180c940000704000921421000038028006400028a051400020803442c02600280080800000450020800201242002101400000400008304248000210108401d00083421004042b8022c002089aa0000288000806600a54100020514442100004046002010018802142901000c0020231001406c0408602010444000048228480000401001c0020400700250405881805c090005820483001800120010000000c00460620092200002206018010040982000420042459040001294004441000204801490411000b0204e11800010809289200140010904100000081000c010000180806880941a400080042001001c008315412801041880241014334028200308000040007080618000b215000a04a008022a10600510000a080611080000064180100802244600600040c4020b104f0020a300200580348108004cb0041011400200483401104224b1802281001898028d40410032200e2003200200400005026905081600320908108248024080404080c0450008820140093440122a014100101204000411095000008060001338018104000003980044e2060010404040020200808c304280808030800640280106892860000234821442186048000004614090820000100000013008020052020280040001134192000010030210020c124044200800003222008282a008504008a81422004000b80984009040531920023800408092008000020a1a88000000114aa000040211101084000118c11210402100188200010020200421840004fc021088040040140002000000c4400891060808210096c048200606198000c2000000020821000028802a08101120800108c000140800001802014780080400480015a11004000404180008480440a200000a04083021040080014200210024020900010108480e12780010410420000001002000008400004c20000402080024800020008200013021309a40844000620c2814004a00218c4230121002080180488041000803c0000110032801820023407108304310c18010c282080101040152000152880000800820105040c920008090000800c00120800e4022400409520a002014412080d0200000000010008000081040c041006902000102004000400d0002000008200808810110100005200440040840801800000140184220340408c28140081090000082011000000820600046100090244704090028c20802a11001084600028410890402250110008a064024000a08008b280502008000061801100d004140101004009600300210000040120203084a0402000020000994114804009009480240800020000a0010818000000508000a044252022205a020010080001002023401001904240d00a31010cc48010010000022082202004420400200000c050c104800b01140486063800100020201518800803008029088024010088010040a402002104140002334613042042000406010002c000004090c080904088880c016615400c5250520020250004c080200a1000c434d0301004108440a020504000070600080000406306010008002c400000000044008220900020000848100084000800000812008200820290060400200402004001420050800003a01004000880c08262801020801001280800800000c00881004086800492118048100c0842540000008c00800420105104000181232000b52c00080241001100224c0500012000042004e110404018044012004a04101000a0c1800100084a0400000268100008a402220108800810488c50001000420200040000000420080007840024a1840204042242086005081010480000801204840080800000300201020068106008104800000401020cc82042c042000400080524000080418100008080c92010100018424c41440a0008100110010304004025800212488214230000001000001048000000018010120008444248128011008c082082400420020001a036c620000c700d140500108802a3404da2011a000082002a00600040810014084100380001000010820112052000020c08800000840000a4200a048003020719f602d040010230d0c001020005494102002148d8800282002090144002500b1220c0d400250020900044080200180542020040800051883002000008c205008200000881800300820000008f00202800408c00c809440831800048840000820120211c800402048100d4014200108024c000420c020c58918814201840000a182040000040100210129048441404000c042002300210213000032000000c000310008601000020480221014005045180205122824642408064001840184000248012008069840080700021000100101048801450800013831000012640284080001010100093260220011008ae3004049006442340004a00800dcc80030a0082c4601409010000084401720a880c82001b008186410100084c1006102b002001088610311a00020a02c309c00040c1031540e000104032038118400000400014580a30208400880088024405800400630002026180cc0420018b0008834001220180105c00828c388a0178500400108901142000400d80001100000283430018082846404202a04200c102b0802401802046102010104000812502820c001030040282000900040098000402028000a020102a330080060242091448010300282000104508002080099120062085011004004434901040e5016804988800070002c00c408022406001880450891000824408010020080800000200384040e0000101098800000001a58a0400040040090804060020102180004030a7000080009400000000440000000006222500302208004023000801114008090101710040203110064caa8021188009014500a000010240240020502c2050004218cc18000024105408200104212000400a0041208041004010000008214040200010084c120841100c0100420108804a04400a0040000809606101200c8124026090018000400009401000000a48235020088080000180402230100000000c820200000403102000800182088100005001027204401c006004116e143020800000000000000000929200040281300408020c45202c1200088000008001490000118000688000012090880840140108010820028421002088240100000108c10021061000190001208610c0450044050004100128020000180002040300306400400000902080420050042000800200122010098002000100004404321200000081e022001085b08040018a1000004c1a1040000054400400048000a0004002000800001210811124200209800008d40026108000a02003008010010a4101118050624231080013544150cc0028008a10011001840022000308200a04001801040481048812201092000821400a420000147002108080300438a080980402502400040282166811088000431000200804240100008102423b1480000104400008130200008800528410000000400084840100200184400808032280400828832480a80040422a00110c800000340820480444090811001244102500180080144100300cb8820000054080804000501000a10000c00040482018500000318020400304081044860612008040020c6082200a081c00000100200481010008010081202810248003242805044882018b2021d60224002511610004020401021808422000400008c4000520821100008041020003802004222c800048004000380404682200012010024200020c0c00c0010010018208400000004100600400080080c010c612403000432025008024000024c19004422000023208000000080a1114440206010a000000100002048012e00500220002004010810618495058042400090512008080000a2002500034900c00000404002000000010050822000802088c8c21234060024002804488200080000080400810000100818188000a24031000080276804090000004012020160000a02108914c0c0601a11021800281b200848c00d4212000070c11a40008148101444800a000280605148100980000a2000100000000624094400900140088a14120040008000000c006000200024a80221088120401856008200400020090880880080043000900000040028000400402690010003430002000098102046100001900021182004c5000081134a00084800008300600801800831028074712000014420022c118418450802002a81048141200110200001c00200024000004a80010120e80300e2804140a001154208002000a0001008014000010002204502102000012802000401006008016048100249401006a11004841004000840000002980044204a010004000204000443c00816003481228400a0406028a02102482000100004040000081040f0020020009050045c10040a040288200800844800004003241100cc40018160808201d00020890000643900480000010182031110c00000204000820050920820800240102108804610a208011000400a080028c80863120142cc8020004028602220086608800216000605002800000660028401040300000408858400140980284054001042c4400200020208c000280300800104040002880008000012910000a040010001220880000608000080300801000498004082004411ca8440a0197500a410014880808402040000811087c00140010000a824200c0000108008101010800400026282000840112400405012020012100080448210020802001820889c041001201000688006040000009912d801000800881000008018400000061021200800007004100000084020200140c0403000000822a48000000900000134081020046513492280c02a000200100200020441090808810600010154250080982002900040000c0880004010600104700401c3080401000620c028088148802084101302144000a08044202400802000006894009310509408003a8602100100a9244c40200834080820c01101044905242000828900191108082000208014488601a03800a000000e221901069002045b900000a040404040800008000000208021000846200002800006232808001000a4414024030004012000119400d201002004008c0080024080408816810112001820805162120300080404010902420220802c000006007220c00000408402082006808000090040800012880006002400200010a0000a0000c10020040206010454000000003205880420004887a00410244001010000203240209480020010100182040008019004204801401a00000820009004050442020002018028072080140981100101c01106810020089282241002001a3a840c0422210c0f4e4023031000d0c682201c000c00002988682000020001000000004008c109200209812003184282200300000c2264039b0c300a84d4064000000230000c092408c210020000d0006100642000420db0062080003002420080108a485002020206c41042083109a00100041001408802412842108504430400008406048500004086020400000021c408015014100825102002000008280002c1880000d10800140640c0060044000c40227089a201c010081860580000080200088904100244080044010000101000040210841a40c08084001412124060008020021102541000018890220000000080040608590800f901001001800268200000020094400108081041044800300204000201a400018401200000100000183a01810009020400001088a2118102481001000230108001068a20842880000020200000000294683080001800100a00390900000032040800001000182842008491514040044092040034110004024000828a601084002000104a88002000900420c008c90030c8124e010008523500800049000040005b80a004103000118c4002104642628102200030a0000e00a05038020082081400000000418000000980804486082000220000491110010004401800440c28281204609000983200a51941004100016b0100122240610401061002005210004400a00055401003201040080248220090000000084900054800a0001001a0e0004122000100000408000980c8808018118248014040983004500a0098048002004002044204248000b90800018001001610c408000014a05011821220041000010020200400000841010000000003060822428281026b1010c0342140122210840440220008000818001069320c112010000888a2440004180300128412800002000000420000000060210810414104000040001480200a000000500801038080010381010118703032120800800000614110024010680191401000100800218b0400000004010b9b0820244200c0002e020a10908000120021300c702254000220060112004190010404200211800800000402004110040001401c004408144110008ac14001800200008000000000004001068422048204025000010004000082882110083180009a0080006009311401840c00844688086022818d0000040b0010c71008020001040d08204420818120000024002048060242110084402020100ad18000220008400488080810080904004202b10800c008c1584202882240100008410c2880001102810080000288c08002004a408040408020213044123400201280920420001200041028040000680382500408100481c20002000140904000211021c42800041a00084040009201000c2201004000060000024000268004010404082ca04041000004082001020000210040704000818004080000080484008004e68800161345002808404a1044000004024800312040000084004800a84080200025400024012228018218290820811002064000000600006406460c01a44043201101050220200120288001000000000420a0801040220405113010800000000050000d23000090100481c1012000700e61401250010158480110a10818444013160004584420204009024012dc88000001040980020c4020122c4106b00014031010008c00125400180481208822002030000100320480000501400000800024010010000008800049485002100640200201001041c4000780013100801044080000402004006018102020040023080290404a681400230c08410220028041070000160c008401804800810804c4050158028025a01200401ca424000208910004212080d0000840000008000004106000400002800200181008225000000018800000202004220000000000124092030180100982201010a0004004118052b9180001040a442600408a841000000410700100104102361542000000e00a10000a822cc200980420228000c09010881002040088120000c416204000a80e000540102881148263180800940001240002004b000046089410000414004052000108048084a0250a41906040100800040010204414045c40c0088930810000112021012002a017112020c91401030800ed40310513000106c5056000000000a0000000412004023052084840c024018020c080040304614841040514046151c00020000008242f2000400000640020a0010008080d0020020202400010040a4430a00000025028208082010128018a01a1180048800090008c20000889082100f64002510090240000028800805182201000000c118018000800090810120100219002888000020106400020808411029000828034819188200224502021000040020000004020044220008004023001000022000e14310206880980400405812000210080900c090040000000c41082080109002000031800006464800018000d0030202300000020002a206014c02003005020080002b08310008000300800058504040500910040c0200000045002200080c00802010185095c8008002d001041148002101028300060002c0000000c020080000c100466044601000203100600004004200c00005c8211e00040820042381a0018064c0a42140a040100a00104008003080091c0a90000328808420000020504019000110811000e980000010000000842a804c054008080001300480000080800080600243012110060000012801200006220108280208250001202000002802151022402001400c000018000200400420100100000044015055044401012005dd48500305608248ca0f450020480b0006012c11020c013a16400000800889008100911a030088820000d40001802008005600000d005608801080000000070224000100016a010008400008820000042000800200000014002090009888280180400440020022000008008200214080800410000011010000091a4880880040101000040000224801009806041041890028040370080282c40060100448104e0002020001c0c4230001004c10010200041c0400200202008420400124080000004400800680040001000800200410201d8084208018008080000028960068a7ca126050a01000400c018800000404a018b28800600031388089040100024c80040802000000402a80010040080080210048002000019421300000003000180000028008110009000801042e000646162758200624010800a8298020a20000a81002403200e0200000050441248080000100010008020100004481410018022060c20000100140c0061800210301008282b002000c0400110230400040541a00fc50000602211103004a000418068c028000800209840111300124603020020000001086014010801800412000044004000120088800a21000008e040042041201c0062800802102044104012429a000002c91c810858016c1228210d0a0060208210260028000000084800000108086041201021801018000a441800260290240080408000005102102101ca12504000c88000420108181d809420024102000020085010054004000200a040102020018000c090200020110400320a4000002020010460920e45102200080100000502050202020031a0001c008804281906045608850a0000804109b82404250a100000410030400040001105101200200988000150050cf120c00029018002442000182002808000090001404000105004000142220141080040004000100800020c2062406085000018c6500001220808850000408940000104003200008140040a0018020048400410412812002220100c4024001800000e044404400000028122020200804a4c0010080a00000010800120c800000010a620054081401a00e8961004828020500230081058c200201010408008c8000400a00200130041010438200201100520c8840002009404b300258100708400430805841600c04004509aa50003000a8040a2a88410001824002080000003011509400a00080002002094000220000688800003000001f4400c0880202000423000881440100006450000029001000509280004000160680802c0002004001514200000030040013032080040c20c002008022910408008a0028200410000801002030340c109204100840820511002000210082100018044210024c03500000480080b00021404800c660c20010110004084204800042000000802301300290800008801212000006100108020300000800100000000800100e040004531000400000050100cac401200100001094300840090000b00081480052e00000000202040200000000009000a44a8a914000900004c020200a2080302000004a72206a482002810800982043800081400044822801002440100440404000080011600000040000008100011600802044020008214188408048014031008403000a09300c21040000210541240003000080004401040008000d80000100129040600812008026810040015a0242120094008002f220000280648010000000c04810000010042800422080210020003a020000464022004800cc292024184440002a1304002900120420421911008e2c4000040040200491002d006019910200800000001024500c5014100c440002102006809310420024c41a20050048220004018000003040c020c8800880c4284800048160080800408024050102100900000004002308000051282258000000c9800000300000480100000a02460240500004052232008000401000115000005000818210010a058200420000803010b4000200003113888120088823030240a1ac420430801700460120088180003000900024c000c00800044080410804100a403800602000000000a81102000c004209104000902044008a00102110040800c0400261040010008001302082a8880124008405049800001401184434610020b18220a304c008000800400a08249000380208458040011a20a00054010380b80820224231195204004010001000230482060405040500428100048c2042cc25500010581814025160c4402000276092800240000202920002088814004012021003045004100628042040c1000280090010025438c40141120020004200c010012088251008a00820000980c088001001020428d00a010a300000068980c004141100800c5000813808022140810000222001800b00000810020005092080210600220022001000348016151010000412e260014840200c860038000cf80a020a6147ac64000200001004800a80c302c0084c0800c08c9520f2060830a01c4c0180000000860530404000002c282c011080542001100b04080201158900c06628c8004902900104000a3001c0000021113c11042010008808008b53a00804300820010100003515003b0480602c0806000405244a12000221c1447010108000800a014084000a00022041004002101720010023400c206140000004060831e000080241010c4008410420c481104304500500800002064c080488847809294100a01000149c402020c002408c00c008820820260a034410030089200012000a4120034222400000800a270004480004611392a1c082802214203820424212890011000028488a101000f00020a83c81402400000250200308080444042008086208600000020000441020904000408304023002c802802907800006007080109008400004280a01c1060c991010088200003000101811143581004010004000041848004282020210800081010010049104028002808a2002122405194b03a00719080840042110102010620800818130840110098380c800432701004280089000580800b0a30200132c4ea471601100004c00000108004448150020108404102000001000800011000b144875122404c0c0828424a0005804404413201402051820048080006400019004040400001020103045208002088220a88028011064004400388688e0000108088320210000192080000203300000000001012100800983082040c000000a06000040801800092020286010800082040c20000400180006040280000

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

private def omitLo0 : List ℕ := [0,0,0,48930558,0,0,0]
private def omitHi0 : List ℕ := [97860736,97860855,97860916,97860926,0,0,0]
private theorem omitGood0 : Exact [1] omitLo0 omitHi0 seed := init _ _

private def omitGroup1 : List Step := [⟨10,[0,0,0,48930558,0,0,0],[97860398,97860746,97860865,97860926,0,0,0]⟩,⟨61,[0,0,0,48930558,0,0,0],[97859916,97860459,97860807,97860926,0,0,0]⟩,⟨119,[0,0,0,48930558,0,0,0],[97858869,97860035,97860578,97860926,0,0,0]⟩,⟨348,[0,0,0,48930558,0,0,0],[97856270,97859217,97860383,97860926,0,0,0]⟩,⟨543,[0,0,0,48930558,0,0,0],[97852965,97856813,97859760,97860926,0,0,0]⟩,⟨1166,[0,0,0,48930558,0,0,0],[97846322,97854131,97857979,97860926,0,0,0]⟩,⟨2947,[0,0,0,48930558,0,0,0],[97837495,97849269,97857078,97860926,0,0,0]⟩,⟨3848,[0,0,0,48930558,0,0,0],[97827098,97841343,97853117,97860926,0,0,0]⟩,⟨7809,[0,0,0,48930558,0,0,0],[97814575,97834907,97849152,97860926,0,0,0]⟩,⟨11774,[0,0,0,48930558,0,0,0],[97793472,97826349,97846681,97860926,0,0,0]⟩]
private def omitLo1 : List ℕ := [0,0,0,48930558,0,0,0]
private def omitHi1 : List ℕ := [97793472,97826349,97846681,97860926,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState1 : Saved := eval% run seed omitGroup1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge1 : run seed omitGroup1 = omitState1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood1 : Exact (referenceRun [1] [11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo1 omitHi1 omitState1 := by
  have fit : fits omitLo0 omitHi0 omitGroup1=true := by decide +kernel
  have checked := run_exact omitGroup1 [1] [] omitLo0 omitHi0 seed fit omitGood0
  rw [omitEdge1] at checked
  exact checked

private def omitGroup2 : List Step := [⟨14245,[0,0,0,48930558,0,0,0],[97757228,97807717,97840594,97860926,0,0,0]⟩,⟨20332,[0,0,0,48930558,0,0,0],[97719869,97777560,97828049,97860926,0,0,0]⟩,⟨32877,[0,0,0,48930558,0,0,0],[97668783,97752746,97810437,97860926,0,0,0]⟩,⟨50489,[0,0,0,48930558,0,0,0],[97613390,97719272,97803235,97860926,0,0,0]⟩,⟨57691,[0,0,0,48930558,0,0,0],[97552755,97671081,97776963,97860926,0,0,0]⟩,⟨83963,[0,0,0,48930558,0,0,0],[97474426,97636718,97755044,97860926,0,0,0]⟩,⟨105882,[0,0,0,48930558,0,0,0],[97382565,97580308,97742600,97860926,0,0,0]⟩,⟨118326,[0,0,0,48930558,0,0,0],[97239465,97500891,97698634,97860926,0,0,0]⟩,⟨162292,[0,0,0,48930558,0,0,0],[97032885,97401757,97663183,97860926,0,0,0]⟩,⟨197743,[0,0,0,48930558,0,0,0],[96797043,97230628,97599500,97860926,0,0,0]⟩,⟨261426,[0,0,0,48930558,0,0,0],[96589507,97058469,97492054,97860926,0,0,0]⟩,⟨368872,[0,0,0,48930558,0,0,0],[96412214,96958379,97427341,97860926,0,0,0]⟩]
private def omitLo2 : List ℕ := [0,0,0,48930558,0,0,0]
private def omitHi2 : List ℕ := [96412214,96958379,97427341,97860926,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState2 : Saved := eval% run omitState1 omitGroup2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge2 : run omitState1 omitGroup2 = omitState2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood2 : Exact (referenceRun [1] [368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo2 omitHi2 omitState2 := by
  have fit : fits omitLo1 omitHi1 omitGroup2=true := by decide +kernel
  have checked := run_exact omitGroup2 [1] [11774,7809,3848,2947,1166,543,348,119,61,10] omitLo1 omitHi1 omitState1 fit omitGood1
  rw [omitEdge2] at checked
  exact checked

private def omitGroup3 : List Step := [⟨433585,[0,0,0,48930558,0,0,0],[96257640,96845799,97391964,97860926,0,0,0]⟩,⟨468962,[0,0,0,48930558,0,0,0],[96047238,96726602,97314761,97860926,0,0,0]⟩,⟨546165,[0,0,0,48930558,0,0,0],[95509467,96593403,97272767,97860926,0,0,0]⟩,⟨588159,[0,0,0,48930558,0,0,0],[94870543,96097626,97181562,97860926,0,0,0]⟩,⟨679364,[0,0,0,48930558,0,0,0],[94082093,95549907,96776990,97860926,0,0,0]⟩,⟨1083936,[0,0,0,48930558,0,0,0],[93610608,95166029,96633843,97860926,0,0,0]⟩,⟨1227083,[0,0,0,48930558,0,0,0],[92784006,94837691,96393112,97860926,0,0,0]⟩,⟨1467814,[0,0,0,48930558,0,0,0],[92085630,94251820,96305505,97860926,0,0,0]⟩,⟨1555421,[0,0,0,48930558,0,0,0],[91109496,93641051,95807241,97860926,0,0,0]⟩,⟨2053685,[0,0,0,48930558,0,0,0],[90221882,93163181,95694736,97860926,0,0,0]⟩,⟨2166190,[0,0,0,48930558,0,0,0],[89147254,92388072,95329371,97860926,0,0,0]⟩,⟨2531555,[0,0,0,48930558,0,0,0],[87946538,91678809,94919627,97860926,0,0,0]⟩]
private def omitLo3 : List ℕ := [0,0,0,48930558,0,0,0]
private def omitHi3 : List ℕ := [87946538,91678809,94919627,97860926,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState3 : Saved := eval% run omitState2 omitGroup3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge3 : run omitState2 omitGroup3 = omitState3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood3 : Exact (referenceRun [1] [2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo3 omitHi3 omitState3 := by
  have fit : fits omitLo2 omitHi2 omitGroup3=true := by decide +kernel
  have checked := run_exact omitGroup3 [1] [368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo2 omitHi2 omitState2 fit omitGood2
  rw [omitEdge3] at checked
  exact checked

private def omitGroup4 : List Step := [⟨2941299,[0,0,0,48930558,0,0,0],[86610230,90887837,94620108,97860926,0,0,0]⟩,⟨3240818,[0,0,0,48930558,0,0,0],[85379035,89851048,94128655,97860926,0,0,0]⟩,⟨3732271,[0,0,0,48930558,0,0,0],[83566042,89111306,93583319,97860926,0,0,0]⟩,⟨4277607,[0,0,0,48930558,0,0,0],[82062449,87843649,93388913,97860926,0,0,0]⟩,⟨4472013,[0,0,0,48930558,0,0,0],[80258885,86534462,92315662,97860926,0,0,0]⟩,⟨5545264,[0,0,0,48930558,0,0,0],[79269819,85804149,92079726,97860926,0,0,0]⟩,⟨5781200,[0,0,0,48930558,0,0,0],[76792188,85051019,91585349,97860926,0,0,0]⟩,⟨6275577,[0,0,0,48930558,0,0,0],[72763709,83067765,91326596,97860926,0,0,0]⟩,⟨6534330,[0,0,0,48930558,0,0,0],[68234548,79298039,89602095,97860926,0,0,0]⟩,⟨8258831,[0,0,0,48930558,0,0,0],[65034802,76493379,87556870,97860926,0,0,0]⟩,⟨10304056,[0,0,0,48930558,0,0,0],[63058460,75338858,86797435,97860926,0,0,0]⟩,⟨11063491,[0,0,0,48930558,0,0,0],[60526915,74121951,86402349,97860926,0,0,0]⟩]
private def omitLo4 : List ℕ := [0,0,0,48930558,0,0,0]
private def omitHi4 : List ℕ := [60526915,74121951,86402349,97860926,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState4 : Saved := eval% run omitState3 omitGroup4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge4 : run omitState3 omitGroup4 = omitState4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood4 : Exact (referenceRun [1] [11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo4 omitHi4 omitState4 := by
  have fit : fits omitLo3 omitHi3 omitGroup4=true := by decide +kernel
  have checked := run_exact omitGroup4 [1] [2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo3 omitHi3 omitState3 fit omitGood3
  rw [omitEdge4] at checked
  exact checked

private def omitGroup5 : List Step := [⟨11458577,[0,0,0,48930558,0,0,0],[57929648,71985492,85580528,97860926,0,0,0]⟩,⟨12280398,[0,0,0,48930558,0,0,0],[53672021,70210046,84265890,97860926,0,0,0]⟩,⟨13595036,[0,0,0,48930558,0,0,0],[49090097,67267057,83805082,97860926,0,0,0]⟩,⟨14055844,[0,0,0,48930558,0,0,0],[43211147,63145941,81322901,97860926,0,0,0]⟩,⟨16538025,[0,0,0,48930558,0,0,0],[37932029,59749172,79683966,97860926,0,0,0]⟩,⟨18176960,[0,0,0,48930558,0,0,0],[33635737,56108989,77926132,97860926,0,0,0]⟩,⟨19934794,[0,0,0,48930558,0,0,0],[29039950,53570531,76043783,97860926,0,0,0]⟩,⟨21817143,[0,0,0,48930558,0,0,0],[24878595,50857093,75387674,97860926,0,0,0]⟩,⟨22473252,[0,0,0,48930558,0,0,0],[20625814,47351847,73330345,97860926,0,0,0]⟩,⟨24530581,[0,0,0,48930558,0,0,0],[14447850,45156395,71882428,97860926,0,0,0]⟩,⟨25978498,[0,0,0,48930558,0,0,0],[3414373,40426348,71134893,97860926,0,0,0]⟩,⟨26726033,[0,0,0,48930558,0,0,0],[0,30140406,67152381,97860926,0,0,0]⟩]
private def omitLo5 : List ℕ := [0,0,0,48930558,0,0,0]
private def omitHi5 : List ℕ := [0,30140406,67152381,97860926,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState5 : Saved := eval% run omitState4 omitGroup5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge5 : run omitState4 omitGroup5 = omitState5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood5 : Exact (referenceRun [1] [26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo5 omitHi5 omitState5 := by
  have fit : fits omitLo4 omitHi4 omitGroup5=true := by decide +kernel
  have checked := run_exact omitGroup5 [1] [11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo4 omitHi4 omitState4 fit omitGood4
  rw [omitEdge5] at checked
  exact checked

private def omitGroup6 : List Step := [⟨30708545,[0,0,0,48930558,0,0,0],[0,21869985,60848951,97860926,0,0,0]⟩,⟨37011975,[0,0,0,48930558,0,0,0],[0,18890606,58881960,97860926,0,0,0]⟩,⟨38978966,[0,0,0,48930558,0,0,0],[0,15794409,57869572,97860926,0,0,0]⟩,⟨39991354,[0,0,0,48930558,0,0,0],[0,5770710,55785763,97860926,0,0,0]⟩,⟨42075163,[0,0,0,48930558,0,0,0],[0,0,47845873,97860926,0,0,0]⟩,⟨50015053,[0,0,0,48930558,0,0,0],[0,0,44119602,97860926,0,0,0]⟩,⟨53741324,[0,0,0,48930558,0,0,0],[0,0,37451229,97860926,0,0,0]⟩,⟨60409697,[0,0,0,48930558,0,0,0],[0,0,36046411,97860926,0,0,0]⟩,⟨61814515,[0,0,0,48930558,0,0,0],[0,0,33163414,97860926,0,0,0]⟩,⟨64697512,[0,0,0,48930558,0,0,0],[0,0,28651292,97860926,0,0,0]⟩,⟨69209634,[0,0,0,48930558,0,0,0],[0,0,0,97860926,0,0,0]⟩]
private def omitLo6 : List ℕ := [0,0,0,48930558,0,0,0]
private def omitHi6 : List ℕ := [0,0,0,97860926,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState6 : Saved := eval% run omitState5 omitGroup6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge6 : run omitState5 omitGroup6 = omitState6 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood6 : Exact (referenceRun [1] [69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo6 omitHi6 omitState6 := by
  have fit : fits omitLo5 omitHi5 omitGroup6=true := by decide +kernel
  have checked := run_exact omitGroup6 [1] [26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo5 omitHi5 omitState5 fit omitGood5
  rw [omitEdge6] at checked
  exact checked
private def insertLo0 : List ℕ := [0,0,0,0,0,25097302,755236864]
private def insertHi0 : List ℕ := [224588574,328091061,423499582,513156510,599126247,679779908,755367936]

private theorem trimOutside (x n q : ℕ) (upper : n ≤ q) :
    (FourthWindow.trim x n).testBit q = false := by
  unfold FourthWindow.trim
  split
  · rename_i zeroRight
    have exactIndex : n+(q-n)=q := by omega
    have bits := congrArg (fun v : ℕ => v.testBit (q-n)) zeroRight
    simpa [Nat.testBit_shiftRight,exactIndex,show q-n+n=q by omega] using bits
  · simp [Nat.one_shiftLeft,Nat.testBit_mod_two_pow,show ¬ q<n by omega]

private theorem clipExactWindow (win : Window) (lo hi q : ℕ) :
    (expanded (clip win lo hi)).testBit q =
      (R87SeedMask.seedBits (expanded win) lo hi).testBit q := by
  rw [R87SeedMask.seedBits_at]
  by_cases within : lo ≤ q ∧ q < hi
  · simp only [decide_eq_true within,Bool.true_and]
    exact clip_bit win within.1 within.2
  · simp only [decide_eq_false within,Bool.false_and]
    by_cases reached : max lo win.offset ≤ q
    · have high : hi ≤ q := by omega
      have outside : hi-max lo win.offset ≤ q-max lo win.offset := by omega
      simp only [clip,expanded,Nat.testBit_shiftLeft,decide_eq_true reached,Bool.true_and]
      exact trimOutside _ _ _ outside
    · simp [clip,expanded,Nat.testBit_shiftLeft,reached]

private def cutInterval (a b : ℕ) (s : Saved) : Saved :=
  (List.range 7).map (fun j => if j=3 then rankPair (clip (row (unpack s) 3) a b) else (0,0))

private theorem rankInterval (a b : ℕ) (s : Saved) (j : ℕ) (hj : j ≤ 6) :
    row (unpack (cutInterval a b s)) j = if j=3 then clip (row (unpack s) 3) a b else empty := by
  simp only [cutInterval,row,unpack,List.getElem?_map,List.getElem?_range (show j < 7 by omega),
    Option.map_some,Option.getD_some]
  by_cases eq : j=3
  · subst j
    simp only [if_pos rfl]
    exact unpack_pair _
  · simp [eq,empty]

private theorem selectInterval (s : Saved) (ref : List ℕ) (a b : ℕ) (lo hi : List ℕ)
    (known : ∀ q, q ≤ ceiling → a ≤ q → q < b →
      (expanded (row (unpack s) 3)).testBit q = (lookup ref 3).testBit q) :
    Exact (R87SeedPartition.intervalSeed a b ref 3) lo hi (cutInterval a b s) := by
  intro k hk q cap lower upper
  rw [rankInterval _ _ _ _ hk,R87SeedPartition.intervalSeedAt _ _ _ _ _ hk]
  by_cases eq : k=3
  · subst k
    rw [if_pos rfl,if_pos rfl,clipExactWindow]
    exact R87SeedMask.clipped_seed_exact _ _ _ _ _ (known q cap)
  · simp [eq,empty,expanded]

private def selectedState : Saved := cutInterval 48930558 97860926 omitState6
private def selectedRef : List ℕ :=
  R87SeedPartition.intervalSeed 48930558 97860926 (referenceRun [1] lowWeights) 3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood0 : Exact selectedRef insertLo0 insertHi0 selectedState := by
  apply selectInterval
  intro q cap lower upper
  have pinLo : limit omitLo6 3 = 48930558 := by decide
  have pinHi : limit omitHi6 3 = 97860926 := by decide
  exact omitGood6 3 (by decide) q cap (by simpa only [pinLo] using lower)
      (by simpa only [pinHi] using upper)

private def insertGroup1 : List Step := [⟨75588028,[0,0,0,0,0,25097302,755236864],[192439262,300176602,403679089,499087610,588744538,674714275,755367936]⟩,⟨80653661,[0,0,0,0,0,25097302,755236864],[156497369,273092923,380830263,484332750,579741271,669398199,755367936]⟩,⟨85969737,[0,0,0,0,0,25097302,755236864],[114043503,242467106,359062660,466800000,570302487,665711008,755367936]⟩,⟨89656928,[0,0,0,0,0,25097302,755236864],[72807214,203700431,332124034,448719588,556456928,659959415,755367936]⟩,⟨95408521,[0,0,0,0,0,25097302,755236864],[24435947,168215735,299108952,427532555,544128109,651865449,755367936]⟩,⟨103502487,[0,0,0,0,0,25097302,755236864],[0,127938434,271718222,402611439,531035042,647630596,755367936]⟩]
private def insertLo1 : List ℕ := [0,0,0,0,0,25097302,755236864]
private def insertHi1 : List ℕ := [0,127938434,271718222,402611439,531035042,647630596,755367936]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState1 : Saved := eval% run selectedState insertGroup1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertEdge1 : run selectedState insertGroup1 = insertState1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood1 : Exact (referenceRun selectedRef [103502487,95408521,89656928,85969737,80653661,75588028]) insertLo1 insertHi1 insertState1 := by
  have fit : fits insertLo0 insertHi0 insertGroup1=true := by decide +kernel
  have checked := run_exact insertGroup1 selectedRef [] insertLo0 insertHi0 selectedState fit insertGood0
  rw [insertEdge1] at checked
  exact checked

private def insertGroup2 : List Step := [⟨107737340,[0,0,0,0,0,25097302,755236864],[0,89208586,235675774,379455562,510348779,638772382,755367936]⟩,⟨116595554,[0,0,0,0,0,25097302,755236864],[0,51048374,205804140,352271328,496051116,626944333,755367936]⟩,⟨128423603,[0,0,0,0,0,25097302,755236864],[0,18998352,179471977,334227743,480694931,624474719,755367936]⟩,⟨130893217,[0,0,0,0,0,25097302,755236864],[0,0,149891569,310365194,465120960,611588148,755367936]⟩,⟨143779788,[0,0,0,0,0,25097302,755236864],[0,0,124325677,293671357,454144982,608900748,755367936]⟩,⟨146467188,[0,0,0,0,0,25097302,755236864],[0,0,89051595,270792865,440138545,600612170,755367936]⟩]
private def insertLo2 : List ℕ := [0,0,0,0,0,25097302,755236864]
private def insertHi2 : List ℕ := [0,0,89051595,270792865,440138545,600612170,755367936]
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

private def insertGroup3 : List Step := [⟨154755766,[0,0,0,0,0,25097302,755236864],[0,0,55619130,243807361,425548631,594894311,755367936]⟩,⟨160473625,[0,0,0,0,0,25097302,755236864],[0,0,24617471,216092755,404280986,586022256,755367936]⟩,⟨169345680,[0,0,0,0,0,25097302,755236864],[0,0,0,193963151,385438435,573626666,755367936]⟩,⟨181741270,[0,0,0,0,0,25097302,755236864],[0,0,0,177526038,375704421,567179705,755367936]⟩,⟨188188231,[0,0,0,0,0,25097302,755236864],[0,0,0,146367717,365714269,563892652,755367936]⟩,⟨191475284,[0,0,0,0,0,25097302,755236864],[0,0,0,103471607,337843001,557189553,755367936]⟩]
private def insertLo3 : List ℕ := [0,0,0,0,0,25097302,755236864]
private def insertHi3 : List ℕ := [0,0,0,103471607,337843001,557189553,755367936]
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
private theorem insertGood3 : Exact (referenceRun selectedRef [191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028]) insertLo3 insertHi3 insertState3 := by
  have fit : fits insertLo2 insertHi2 insertGroup3=true := by decide +kernel
  have checked := run_exact insertGroup3 selectedRef [146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028] insertLo2 insertHi2 insertState2 fit insertGood2
  exact transfer_rows (insertEdge3) checked

private def insertGroup4 : List Step := [⟨198178383,[0,0,0,0,0,25097302,755236864],[0,0,0,59483121,301649990,536021384,755367936]⟩,⟨219346552,[0,0,0,0,0,25097302,755236864],[0,0,0,20490098,278829673,520996542,755367936]⟩,⟨234371394,[0,0,0,0,0,25097302,755236864],[0,0,0,0,254861492,513201067,755367936]⟩,⟨242166869,[0,0,0,0,0,25097302,755236864],[0,0,0,0,230305219,497028361,755367936]⟩,⟨258339575,[0,0,0,0,0,25097302,755236864],[0,0,0,0,208965775,488644794,755367936]⟩,⟨266723142,[0,0,0,0,0,25097302,755236864],[0,0,0,0,168688015,475688917,755367936]⟩]
private def insertLo4 : List ℕ := [0,0,0,0,0,25097302,755236864]
private def insertHi4 : List ℕ := [0,0,0,0,168688015,475688917,755367936]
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
private theorem insertGood4 : Exact (referenceRun selectedRef [266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028]) insertLo4 insertHi4 insertState4 := by
  have fit : fits insertLo3 insertHi3 insertGroup4=true := by decide +kernel
  have checked := run_exact insertGroup4 selectedRef [191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028] insertLo3 insertHi3 insertState3 fit insertGood3
  exact transfer_rows (insertEdge4) checked

private def insertGroup5 : List Step := [⟨279679019,[0,0,0,0,0,25097302,755236864],[0,0,0,0,136624893,448367034,755367936]⟩,⟨307000902,[0,0,0,0,0,25097302,755236864],[0,0,0,0,86700096,443625795,755367936]⟩,⟨311742141,[0,0,0,0,0,25097302,755236864],[0,0,0,0,25417130,398442237,755367936]⟩,⟨356925699,[0,0,0,0,0,25097302,755236864],[0,0,0,0,0,382342829,755367936]⟩,⟨373025107,[0,0,0,0,0,25097302,755236864],[0,0,0,0,0,354307761,755367936]⟩,⟨401060175,[0,0,0,0,0,25097302,755236864],[0,0,0,0,0,336745657,755367936]⟩]
private def insertLo5 : List ℕ := [0,0,0,0,0,25097302,755236864]
private def insertHi5 : List ℕ := [0,0,0,0,0,336745657,755367936]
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
private theorem insertGood5 : Exact (referenceRun selectedRef [401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028]) insertLo5 insertHi5 insertState5 := by
  have fit : fits insertLo4 insertHi4 insertGroup5=true := by decide +kernel
  have checked := run_exact insertGroup5 selectedRef [266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028] insertLo4 insertHi4 insertState4 fit insertGood4
  exact transfer_rows (insertEdge5) checked

private def insertGroup6 : List Step := [⟨418622279,[0,0,0,0,0,25097302,755236864],[0,0,0,0,0,318612998,755367936]⟩,⟨436754938,[0,0,0,0,0,25097302,755236864],[0,0,0,0,0,312439879,755367936]⟩,⟨442928057,[0,0,0,0,0,25097302,755236864],[0,0,0,0,0,293527440,755367936]⟩,⟨461840496,[0,0,0,0,0,25097302,755236864],[0,0,0,0,0,260668787,755367936]⟩,⟨494699149,[0,0,0,0,0,25097302,755236864],[0,0,0,0,0,240130356,755367936]⟩,⟨515237580,[0,0,0,0,0,25097302,755236864],[0,0,0,0,0,218958946,755367936]⟩,⟨536408990,[0,0,0,0,0,25097302,755236864],[0,0,0,0,0,211758926,755367936]⟩,⟨543609010,[0,0,0,0,0,25097302,755236864],[0,0,0,0,0,189723496,755367936]⟩]
private def insertLo6 : List ℕ := [0,0,0,0,0,25097302,755236864]
private def insertHi6 : List ℕ := [0,0,0,0,0,189723496,755367936]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState6 : Saved := eval% run insertState5 insertGroup6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertEdge6 : run insertState5 insertGroup6 = insertState6 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood6 : Exact (referenceRun selectedRef [543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028]) insertLo6 insertHi6 insertState6 := by
  have fit : fits insertLo5 insertHi5 insertGroup6=true := by decide +kernel
  have checked := run_exact insertGroup6 selectedRef [401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028] insertLo5 insertHi5 insertState5 fit insertGood5
  rw [insertEdge6] at checked
  exact checked

private def insertGroup7 : List Step := [⟨565644440,[0,0,0,0,0,25097302,755236864],[0,0,0,0,0,167024847,755367936]⟩,⟨588343089,[0,0,0,0,0,25097302,755236864],[0,0,0,0,0,151517458,755367936]⟩,⟨603850478,[0,0,0,0,0,25097302,755236864],[0,0,0,0,0,143649803,755367936]⟩,⟨611718133,[0,0,0,0,0,25097302,755236864],[0,0,0,0,0,94817178,755367936]⟩,⟨660550758,[0,0,0,0,0,25097302,755236864],[0,0,0,0,0,51937952,755367936]⟩,⟨703429984,[0,0,0,0,0,25097302,755236864],[0,0,0,0,0,43117621,755367936]⟩,⟨712250315,[0,0,0,0,0,25097302,755236864],[0,0,0,0,0,25228374,755367936]⟩,⟨730139562,[0,0,0,0,0,0,755236864],[0,0,0,0,0,0,755367936]⟩,⟨757602647,[0,0,0,0,0,0,755236864],[0,0,0,0,0,0,755367936]⟩]
private def insertLo7 : List ℕ := [0,0,0,0,0,0,755236864]
private def insertHi7 : List ℕ := [0,0,0,0,0,0,755367936]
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
  have checked := run_exact insertGroup7 selectedRef [543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028] insertLo6 insertHi6 insertState6 fit insertGood6
  rw [insertEdge7] at checked
  exact checked

private theorem bitViaTerminalSlice (w : Window) (mask a width i : ℕ) (v : Bool)
    (inside : i < width)
    (computed : FourthExchange.GlobalLow.slice w.bits w.offset a width = mask)
    (exactBit : (expanded w).testBit (a+i) = v) : mask.testBit i = v := by
  calc
    mask.testBit i = (FourthExchange.GlobalLow.slice w.bits w.offset a width).testBit i :=
      congrArg (fun bits : ℕ => bits.testBit i) computed.symm
    _ = (expanded w).testBit (a+i) := FourthExchange.GlobalLow.bit_slice w.bits w.offset a width i inside
    _ = v := exactBit

private def terminal : Window := row (unpack insertState7) 6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem mask_exact :
    FourthExchange.GlobalLow.slice terminal.bits terminal.offset 755236864 131072 = modelMask := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem result (i : ℕ) (inside : i<131072) :
    modelMask.testBit i = R87SeedPartition.intervalBranch 48930558 97860926 755499007 3 lowWeights highWeights (755236864+i) := by
  apply bitViaTerminalSlice terminal modelMask 755236864 131072 i _ inside mask_exact
  have clipped := insertGood7 6 (by decide) (755236864+i) (by change 755236864+i≤755499007; omega)
    (by change 755236864≤755236864+i; omega) (by change 755236864+i<755367936; omega)
  change (expanded terminal).testBit (755236864+i) = _ at clipped
  simpa only [selectedRef,shared_reference,lowWeights,highWeights,R87SeedPartition.intervalBranch] using clipped

private def canonicalStep (cap : ℕ) : ℕ → List ℕ → List ℕ :=
  fun (w : ℕ) (rows : List ℕ) => (List.range 7).map fun r =>
      @Nat.casesOn (fun _ => ℕ) r (rows[0]?.getD 0) (fun j =>
        let x := rows[j]?.getD 0
        let y := rows[j+1]?.getD 0
        if w ≤ cap then y ||| ((if x.log2 ≤ cap-w then x else x % (1 <<< (cap-w+1))) <<< w) else y)

private theorem ref_fold (cap : ℕ) (seed ws : List ℕ) :
    R87RankSplit.ref cap seed ws = ws.foldr (canonicalStep cap) seed := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [R87RankSplit.ref, List.foldr_cons, ih] <;> rfl

private theorem branchCanonical (cut cap rank : ℕ) (upper : Bool) (lo hi : List ℕ) (q : ℕ) :
    R87SeedPartition.branch cut upper cap rank lo hi q =
      ((let step := fun (w : ℕ) (rows : List ℕ) => (List.range 7).map fun r =>
      @Nat.casesOn (fun _ => ℕ) r (rows[0]?.getD 0) (fun j =>
        let x := rows[j]?.getD 0
        let y := rows[j+1]?.getD 0
        if w ≤ cap then y ||| ((if x.log2 ≤ cap-w then x else x % (1 <<< (cap-w+1))) <<< w) else y)
    let x := ((lo : List ℕ).foldr step [1])[rank]?.getD 0
    let part := if upper then (x >>> cut) <<< cut else x &&& ((1 <<< cut)-1)
    let seed := (List.range 7).map (fun j => if j = rank then part else 0)
    ((hi : List ℕ).foldr step seed)[6]?.getD 0).testBit (q)) := by
  unfold R87SeedPartition.branch
  rw [ref_fold cap (R87SeedPartition.seed upper cut (R87RankSplit.ref cap [1] lo) rank) hi,
      ref_fold cap [1] lo]
  all_goals rfl


private theorem intervalCanonical (a b cap rank : ℕ) (lo hi : List ℕ) (q : ℕ) :
    R87SeedPartition.intervalBranch a b cap rank lo hi q =
      ((let step := fun (w : ℕ) (rows : List ℕ) => (List.range 7).map fun r =>
      @Nat.casesOn (fun _ => ℕ) r (rows[0]?.getD 0) (fun j =>
        let x := rows[j]?.getD 0
        let y := rows[j+1]?.getD 0
        if w ≤ cap then y ||| ((if x.log2 ≤ cap-w then x else x % (1 <<< (cap-w+1))) <<< w) else y)
    let x := ((lo : List ℕ).foldr step [1])[rank]?.getD 0
    let part := (((x >>> a) &&& (2^(b-a)-1)) <<< a)
    let seed := (List.range 7).map (fun j => if j = rank then part else 0)
    ((hi : List ℕ).foldr step seed)[6]?.getD 0).testBit (q)) := by
  unfold R87SeedPartition.intervalBranch
  rw [ref_fold cap (R87SeedPartition.intervalSeed a b (R87RankSplit.ref cap [1] lo) rank) hi,
      ref_fold cap [1] lo]
  all_goals rfl

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem canonicalResult (lo hi : List ℕ) (loFixed : lo = [69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) (hiFixed : hi = [757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028])
    (i : ℕ) (inside : i<131072) :
    modelMask.testBit i =
      ((let step := fun (w : ℕ) (rows : List ℕ) => (List.range 7).map fun r =>
      @Nat.casesOn (fun _ => ℕ) r (rows[0]?.getD 0) (fun j =>
        let x := rows[j]?.getD 0
        let y := rows[j+1]?.getD 0
        if w ≤ 755499007 then y ||| ((if x.log2 ≤ 755499007-w then x else x % (1 <<< (755499007-w+1))) <<< w) else y)
    let x := ((lo : List ℕ).foldr step [1])[3]?.getD 0
    let part := (((x >>> 48930558) &&& (2^(97860926-48930558)-1)) <<< 48930558)
    let seed := (List.range 7).map (fun j => if j = 3 then part else 0)
    ((hi : List ℕ).foldr step seed)[6]?.getD 0).testBit (755236864+i)) := by
  have loEq : lo = lowWeights := loFixed.trans rfl
  have hiEq : hi = highWeights := hiFixed.trans rfl
  have bits := congrArg₂
    (fun lo hi => R87SeedPartition.intervalBranch 48930558 97860926 755499007 3 lo hi (755236864+i)) loEq hiEq
  exact (result i inside).trans (bits.symm.trans (intervalCanonical 48930558 97860926 755499007 3 lo hi (755236864+i)))

end HighBand

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro lo hi loFixed hiFixed i inside
  exact HighBand.canonicalResult lo hi loFixed hiFixed i inside
