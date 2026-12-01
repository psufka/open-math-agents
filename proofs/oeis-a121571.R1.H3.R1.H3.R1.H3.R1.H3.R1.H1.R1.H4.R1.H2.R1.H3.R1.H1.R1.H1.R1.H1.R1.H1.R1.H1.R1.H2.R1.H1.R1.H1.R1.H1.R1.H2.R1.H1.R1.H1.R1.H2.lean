import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
namespace OMACheckpointPartition
open FourthQuotientCount R87RankSplit

private def rankWindow (rows : List ℕ) (start stop : ℕ) : List ℕ :=
  (List.range (6+1)).map (fun k => if start ≤ k ∧ k < stop then lookup rows k else 0)

private theorem rankWindow_at (rows : List ℕ) (a b k : ℕ) (within : k ≤ 6) :
    lookup (rankWindow rows a b) k = if a ≤ k ∧ k < b then lookup rows k else 0 := by
  simp [rankWindow,lookup,List.getElem?_range (show k < 6+1 by omega)]

private theorem refAppend (cap : ℕ) (seed left right : List ℕ) :
    ref cap seed (left ++ right) = ref cap (ref cap seed right) left := by
  induction left with
  | nil => rfl
  | cons w ws ih => simp only [List.cons_append,ref,ih]

private theorem rankWindow_split (rows : List ℕ) (a b c k : ℕ)
    (ab : a ≤ b) (bc : b ≤ c) (within : k ≤ 6) :
    lookup (mergeRows (rankWindow rows a b) (rankWindow rows b c)) k =
      lookup (rankWindow rows a c) k := by
  rw [merged _ _ _ within,rankWindow_at _ _ _ _ within,
      rankWindow_at _ _ _ _ within,rankWindow_at _ _ _ _ within]
  by_cases lo : a ≤ k
  · by_cases middle : b ≤ k
    · have notLower : ¬ (k < b) := by omega
      simp [lo,middle,notLower]
    · have before : k < b := by omega
      have below : k < c := by omega
      simp [lo,middle,before,below]
  · have notMiddle : ¬ (b ≤ k) := by omega
    simp [lo,notMiddle]

private theorem checkpointSplit (cap a b c k q : ℕ) (previous suffix : List ℕ)
    (ab : a ≤ b) (bc : b ≤ c) (within : k ≤ 6) (bounded : q ≤ cap) :
    (lookup (ref cap (rankWindow previous a c) suffix) k).testBit q =
      ((lookup (ref cap (rankWindow previous a b) suffix) k).testBit q ||
       (lookup (ref cap (rankWindow previous b c) suffix) k).testBit q) := by
  have eq := ref_congr cap (mergeRows (rankWindow previous a b) (rankWindow previous b c))
      (rankWindow previous a c) suffix
      (fun j hj => rankWindow_split previous a b c j ab bc hj) k within
  rw [←eq,ref_merge _ _ _ _ k within q bounded]

private theorem checkpointAll (cap k q : ℕ) (before suffix seed : List ℕ)
    (within : k ≤ 6) :
    (lookup (ref cap (rankWindow (ref cap seed before) 0 (6+1)) suffix) k).testBit q =
      (lookup (ref cap seed (suffix ++ before)) k).testBit q := by
  rw [refAppend]
  have eq := ref_congr cap (rankWindow (ref cap seed before) 0 (6+1))
      (ref cap seed before) suffix (fun j hj => by
        rw [rankWindow_at _ _ _ _ hj]
        simp [show j < 6+1 by omega]) k within
  rw [eq]
end OMACheckpointPartition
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
private def modelMask : ℕ := 0x80000000000000000000000000000000000000000000000040004000040000000000000108000000000020000000000000000000000000040000000000400000000000000000000000080000000000040000000000000000000000000000400000000000000040000004000000000000000000000000008000000002000000000000000020000000020002000008000000000010000000000040000000000000000000000000000000000000000000000000000000001000000000000000002000000000020000000000000000002000200000000000000000000000000000000000000000000000000000008000000000000400000000000000000000000000000010000000040000000800020000000000000400000000000000000000000000100000440000000000000000020001000000000000000000000000000008000000000000000010001000000000000000000000000000000000200000000000000000000001000000000000000020000000000000000002000000400000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000004000000000000000220000000000000000000000000000000000000000000000000000000002000000000008000000100000000000000000000000000000000000000000000000000000000100000200000000010000000000080000000000000000000000000000000000000000000002000000004000000000000800000000000000020000000000000000000000000000000000000000000000000000000000000000020200100000000000000000000000000000000000000000000000020000000000050000000000000008000008000000000000800000000010000000000000040000000000008000000000000000240000000000000000000000000000400000000000000000008000000000000002000000000000000000000000000000000000000004000000000000010000000000002000400000000000100000800000000800000000000000000200100000000000000100000000000000020000000000000000000000000010000000000000000000000000000002000000000000008000004000000000000000000000000000000000000000000001200080000000020000000000000000000000000100000000040000000000000000000000020001800000000000000000000000000020000000000000080000000000010020000000000000000000000000000000000000100000000000000000000000000040000000000000000000100040000000040000000000000000004000200004000000000000000000000000000000000000000001000000000000000000000000008800002000008000000000000000002400080000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000080000000020000000000000000000310000020000000000000000002000000200000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000100000000010000000000000000000000000000000000020000000400000000000000000000000000000000000004000000000000000000000000000100000000000000000000000000000000000000020002040000000100000002000000000000000000000004200000000000000000000000000010000000000000000000000000000200000000000002000000000000000000004004000200000000000000000000000000000000000000000000000000000800000000000000000100010000000000000000000000000000000800000000000000002000000000000000000000000000008000001020000010000000000000000000800000000000000000000000000000c0000000000000000000004000000000000080000000000000000000008000000000000000000000000000800000000008000000000000000000000000000000000000080000000800000000000000000400000000000010000000000000000000000040000000000000000000002000000080000000000000080000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000040000000000000000000000000000000000004000000000000100000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000080010000000000000000000000004000000000000000000010000000000000000000040000000000000000000000000000000000008400000000000020000000000004000100000000000000000000000000000000000000000200080000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000010000800000000000000000000000000008000000000000000000000000000000000800000000000000000000000000000004000000000000000000000000000000000000000000800000000000002000000000000000000000000002080000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000008000000000000000000000000000000000000000000000000208000000000000000000000000000000000000800001000001000000000000000000000000000000200100400000000000000000000000000000000000000000000000000440000000002000000000000000000080000000000000002000000000010000000000000000000000020000100000000000000000000000000000000000000000000800000000000000000000000000000000000010000000000000010000000000000000000000000000000000000000000000000001000000000000000040000000020000000000080004000000002000000000000000000000000000000000000040000000000000000000001000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000008000000000000400000000000000000000000000000000000000000000000000040000000000000000000000000000000000000820000000000000000000080000002000000000800000001000000000800000000008000000000000002000000000000000020000000000000000000000000000004000000000000000040000000000000000000000000000000000000010000000000040000000000000000000000000000000000000000000000000000000404000020000000000800000000000000000000000000100000001000000000000800000000000000000000000000000004000000000000000000000000000000100000000080000000000000002000000000000400000000000000000000000000000000000000000000000020000000040000000000000000000400000000000000000000000080000000000000000004000000000000000000008000000008000000000100000000000000000040000000000000000000000000000000400000000000000000000100000000000000000000000000010000000000000000000000001000000040000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000200000000000000000010000000000000000000000400000000014080000040000000000000000000000000000100000000000010000000000000000000000000100000000020000000000004000000008000000000000020000000010004100040010000000004000040000000000008000001000000000000000000000000000000200000000000004000000000000000400040000000000008000000000002000000000000000000000000000000000001000000000000000000000000000000020000000000000000000000008800000000020002000000000400400000000000000000010000008000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000002000000000000000000000000000000000000000008000000002000000000000000000000000000000000010000000000000000000000000000010000000004000000000000100000000000000000000000000000000024000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000800200080100000400000000000008004001000001000000000010000000004040000002000000040000000000000000000000000000000000000004004000080000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000c2000010000000000080000000000000000000000000000000000000000080000000000001000000000000000000000000000000000080000000000000000000000000000000400000008000000000000800000020000000000000000000000000000000800000000000000000000000004000008000000000000000000020800000000000000000000000000000001000000000000000000000000000004004000000000000000000000080000000000000000000000000000000000000000000000008000000000000000000000100000000000008000000000000000100000000020040000000000000000000000000000000002000800000000000000000000000100000000000000000000000000002000000000000000000000000000000000000000000000000000800000000000000000000020010000040000000000000000000000000000000000000000000000400000000400000000000000000000000000000000000000004000000000010000400000000000000000000000000000000000000000000000000000000000000000000000000001000000008000800002000000000000000024000000002000000000008000100000000000000000000000000004000000000080000000000020000080000000010000200000000008040000000000000000000000000000004000000000004000080000000000000000000000020000000000000000000000400000000000000000000000000800000000000000000400000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000200002000000000000000000000002000000000002000000000000000000000000000004000000000000000000000000000000000100004000000000800002000000000000000000008400000100000404000000400000000000000000000000000000000000000000000000000000000800020000000000000000000000000000000000000000000000000400400000000000000000000000000000000800000000400000000000002000000000000000000000000100000000000000080000000000000400000000000000000000000100080000000080000200000002000040000000000002004000000000000000000200101000000000001000000001000800000000004000000000000000000000000000000000008000000000000000000000100000000000000000000000000000000008000000000000002000000000000000000000000000000000000000000000000000000000000008000000000000100000000000000020000000000010000000000002000000000000000000000000000000000000000000800000000000000000000000000000000000000000002000000000000002000000008000000000000000000000000008000000000000000010000000c0000000000800000000000000000000000000000000000000000000000000100000000000000000000100000000000200000000000000000000000000000002008000000000000000000010000000000002000000000000000000008000000000000000080000000000000001000000000000000000000040800020000000000000000000020080000000000000000000000000000100000000010000000000000000000000000000000000000000000000000000000000000000080000000000208008000001000000000400000000000000000400000000000000000000200000000000800000008000010000000100000000000000000000000100008000000000400000000000082000000000050000000000000000000000000000400000000000000040000000000000000000000000200000000000400000000002000000000000000000000000010000000000000000001000000000000000000000000000012000009000010000000040000000000000000000000000820000000001000000000000004000000000000800400a000000200000020000000000000000000000000000000000000000000000000000000000000000100001000000000000000000000000000008000000000000000000000000000100040000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000800000000000000020000000000010000000000000000000100000000000000000008000000002000000000000000000000000000000000000000000000000000000001000000000008024000000000000800000000000800000001000000001000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000400000080000000000000000040001000000000000000020000000800000008000000000800000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000400000000000000000001000000000000008080000000000000000000000000004000000000000000000000008000010000000000000000000200000000000000000800000000000020000000000000400000000000000000000000000000000000000000000000000000000800000000010000000000000000000001040000000040000000000000008000000000000000000080004000000000000000800080000000000000000000000000400010000000000000000000000000000000000000000000000000000000200000000000000000020000000000000000000000000001000000000001000000000000000000000000000000400000000880000000000000080000000000000000000400000000000000000000000000000010200000000000000000000002000000000000000000000000400010000000000000000000000000004000000000000000000000000002000100002000000000000200000000000008000000000000000000000800000000000000000000000000010022000000020000000000008004000000000000000000100004000000000000000000000001008000000000000000000004000000000002000000000000000000000000080000004000000000008000004000000000000400000000002000000000040020000000000000000020000000000000000000004000000000002000000000000000000000000000000000000000000000000004000000000000008000000000000000000000000000000000000100000000000400000000000000000080000000000000000000000800000000010200000000000000000000000000000000000000000000000000002000000800040000010000000000021800004000000000000000000000000000000040000000000000000000000000000000000000002000000000000000004000000000000000000000000000000000000000040004000000000000000000000000000000000000000000000000000000000000002800000000000002000000000000000000000000000000020000000010020000000000000400040000010000000000000000000000002000000000000008000800000000200000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000004000000000000000000000000000000000000000000000000000000000000000400000000000800000000000000002100000000000000000000000000000000000000000000000000000000000000400000000000000080080000000020020800000000000000000000000001000000000000000000001000400000000000000000000000000000000000000000000000000000000080000000000000000000001000000000200000000001000000000000000000000000000008080000000000002000002000000000000000000008000000000000000000000000000400000000080000000000000010000000000000000000001000000000200000000000000800000000000140000000000008000400000000000000000000000000000020000000000000000000000000000003000000000000000001000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000820000000000000000000400000002000000000000000000000000000000000000000000000000000000001000000000000004000000000000800000000000000000002000000000000000000000000000000000000000000000000000000000000000000020000010000000000000000000000000000000000402100000000000000000000000000000000000000000000000000000000000000000000000000000000000000080010020800000000000000000000000000000000000000000000000000000020010000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000080000000000000001000000000000000000000000000004010000000000000000000000000000000000000000080000000000000008000080000400020010000000004000000000000000000000000000000000000020000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000080000402800000000080000000000000000000000000000000000000000000000000000400000000000000000000000000080000000000000000000000000000000000000000000100000000004000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000100000004000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000040000000000000000000000140000000000010000000000000000000400000000000000008000001001000000000000000000000000000000010000000080000004000000000000010000000000002000000000000000000000200000000000010000000001000000000000020000000000040000000000000000001000000000000008100000030000000000050020000000000000080000000000010000000000000001000000000200000000000000100000080000000000000000000000000000000000010000000000004000000000000000000000000000000000000000000100000000000000000000000002200000000000000000000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000000800000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000000000800000002000000240000000000001200000000000000800080080000000000000000002200000000800000000100000020000000000000000100000000000000000000000000800000002000000000000000000000000000000000000000100010000000000000000200000000000000000000080000000000000080000020000000200040000000042000000000020400000000000000000000000000000008000000040000010000000000000000010200000000000004000000000000000000000000000800000000200000000000000002000000000000000000000000000000000004000040000004000000000000000000000000000002000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000080000000000000008000000200001080000000000000000000000000000020000000000000020000100000000000000000000000000000000800000010000000000000000000000000000000000000000000000000000000000000000004000000001000000000000000000000000040000000000000000000000000000000000000000000000000020000000000000000000000000000000000000200000000000000000080000208000000000000000000000000000001000000000000000000000100020000000000080000000408000000000000000000000000000010000000000004000000000000800000000000000000000000000000000000000000000020000000000000000000000000000000000002000004000000000000000000000000000000000000000000001000000000080000020000000000000000000000000000000000000000000000000000000000000000000000080000000000000000008000000000000000100000000020000000000000000000800000000000000000000000000000000000000400000002000000000000000000000000000000001000000000000000000000000000000000000000000000000000000008000000004000000000000000000000000000000000000000040000000200000000080000004000000010000000400000000000000000000040000000040000800000000000000000000000000000000000000000000000000000000040000000000000000000000000008000000000000000000000000000000000000000000000000020000000000000000000008020000000000000000000000000010001000002000000000000000000800000000000000000000000000000800000000000010000000000000000000000000000000000000040000000000000000000000800000000000100000000000000400000000080000000000000000000004000000000000100000000000000000000000004040000000002000000000000001000000000000000000000010000000000000000000000000000000000000000000000000000000008000000000000080000000000000000800040000000800000000000800100000000000002000000000000008000000000000000000000000000000000400001000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000010000000000000000000000400080000000000000000000000002002100000100002000000000048000000000002040000000000000000200000060000000000010000000000080000000000100000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000080000020000000800010000010000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000080000000000000000000002000000002000000000000000000040000000020000000009000800000000000000000000000000000000000000000000400000000000000000000000000400000000000000000000000000000000008000000000000000020000000000000000000000000000000000000000020000008000000000000000000000000002000000000000084000000000000800000000000000000000000000020000000004000000000000000000000000000000000000000041000000000000000000000000000000000000000000000000000000202000000000000000000000000000100000000000000000000000000000000000000001000000000000000000101000000000080000000000000000000000000000000000800000000080000000000000004000000000000000000000000000000020000000000000000000800000000000000010000000000000000000000000000000000000000010004020000004000100000400000000000000000000000000000000040000000000000000200000000004000000001000000000000000000000000000000000080000000000000000000000000000000000000000000001000000000100000000000000000000000000001000000000080000000000000000000000000000020001000000000000000000000000000000000000000000400000000000000002000000000000000000000200000000000000000000000000000000000000000001020100000000000000000000000000000000000020000000000000040000000000000000000000000000000000000000000000000000408000000000000000000000000000000000000000000000020000000000000000000000000000000010000000000000000000000000000000001000000002001000000000000000000000000000000000000020000000000000000000000800000000000080000000000000000000000000000000000020000000000000000000000000000000000000000000040000020000000000000000200000000000000000000000000000000080001000001000020000400000000004000041000000000000010000000000000000000000000000000000000000000000000400000000000100000000002000000040000000000000000000040000002800000000000000000000000000000000000000000000000000000000000000000000000000000000000200002000000000000000000000008000000080000000000000000000002000000000000000002000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000800000000000000080000010000000000000000000200000000000000800000000000000000000000000000000100001000020000000020000000001000000000000004000000000000000000020020000000000000100042000000000000000000000008000002000001000000020004000000000000000000000000010000000200200200000000000010000000000100040000000000008010000000000100040020800000400040000000080000004000000000000000000000000000000002040080000000010000020000200000000000000200000000000000000000000000004808000200000000000002000000000001008000000000200000000002000080000000008000000000001000000100000400000010000000000000000000000000000000000220000000000000000000000001400000000000000000000000000000010020000000000060000000000008000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000001000004000000000000000020000000001004000000800000000000000000000000000000000000000000000000000000010000000000000008100200480000000000000000000400000000080001000000000000000000000020000000000000020000040000000000000000000000000000000000000000000000040000000000000009000000000000000000020000000008000000000000000000000000000000000000000060000000000000000000000004000000000000000000000008000000000000000000000000000000000000000000000000000000004000000000000410000000000002000000000000000008000100000000000000000000000000000000080020000000000000000000000000100200000000000000000000000000000000040000100000000000000000400000000000000000000040000000000000000000000000000000000004000000000000000000000002000a400000000000000000000000000000008000000000000000000004000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000400080000000000000000001000000000000020000000000000020000000000000000000000000080000100000000000000000000000000000000000002000000000000000000000000020020000000000000000000000000001000000000000000010000000000000000000000000000000000000000040000000000000000000000000a00000000100000000000000000000000040000000000000000000000000000000040008000000000200000000000000000080000000000000000002000000000000000000000008000000000000000000010000000000000100000000000000000000000800000000004000000000000000000000008000000000000000000000000000008000000001004000000100000000000000020000000000000000000000000024000000000000000000000000000100000000000040000000000000000000000000001000000000100000002000002000000000002000200000000000040000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000008000000000008000000000004000200000000000000000000000000000000000000000000000000000000000000040000000000000000000200000000000000004000000000000001400000000000000010000000000000000000000000000400000000000000000000004000000000000000000000200000000000000000000000000000000000000000000000000010001400000000000000000000000000000000000000000000000100000000000000400000000000000000000000000000000000400000000000000020000000000000000000000000000000000008000000000000000000000000000000004020000000000000000000000000000000000000800000000000000000200000000000000000000080000000000000000000000000000000000000000000000000000004000000000000000000010002000000000100000000000000000000100000000000000000000000000000200200001000000200000000000400000000000000000000020008000000000000000000000000400000000000000008000000000000800000000000000000000000000000000000000000000000000000000840000082000000000000000100000000000400000000000000000000000000400000000040000000000000000000000000040000000000000000000000000000000000008000002000000000000000008000000200000000000000000000000000000200000000000008000800000000000000000000000000000000000000080000000000000000000000000004000000000000000000010000000000000000000000000000000200000000000000000000000048000000001000030002000000004000000000440000000000000000000200000000000000000400000000000000000000100800000000000000100000000001000400000000000080000000000000400000000000000000000000000000000000000000000000000040000000000200000000000000000000000200000000000001000000000000008000000000000000000000000002000000000000000000000002010000000000000040000000000000000000000000000000000000000000000000010000000000000000000000000000000004000000000000000000000000000000000000000000000000000100000000000000000000000000048020000000000044010000000000000000000000400000000004000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000400004400000000000000000200000000000000000000080000000000000000000000000000000000000000000000000800001000002000040000000000002000000000000000000000000000080800000000000000000000000000000000000000000000000000000000000000000000800200000000000000000000000000000000000800000080020000000000010080000000000000040020000000000000002000000000000000000000000000000000000000000000000000000000000000000040000000002000040000001000004000000000000000000000000000000000000000000000004000000000000000000000004100000000000000000000000000100000020000000000000000000000000000000040000000000100000100000000000000000000000000000000000000000000000000040000000000000000008000000000000101000002000000000000000000000000001000000000000000000000000000000a00000000000000000000000000800000000000002500000040002400000000000080000000080000000000000000000000000000020000000000000080000010000010000000020000000000000000000000020000000000000000000000000000000000000000000000000000008000000000100000000000000000008000000000000000000000014000000000000000040000001000000002000000000000000000010000000000000000000000200000000000000000000000000000000000000000000000000080000000000000040000001000080000000000000000000000000000000000000000008040000001000000000000000000000000000000000000004000000000000000000000000000000002000000000000000200000000000000000000004000000000000000000000000000000200000000000000000000000000000000800040000000000100008000000000000000000001000000000000100000000000001000000000000000018000800000000000000004000004000000000000800000000001082000000000000400000000000000000000000000000002000000000000000000100000000000000000000000000000008000000000000000000000008000010010000000000010000000000010000000000000000000000400000000000000000400000000000000000000000000000000200000000000000000000000400000100000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000010000000000000008000000000000000000000200000000810000000000000000000000000000000000000040000000000000000000000000001000000000000008000000000000000000000000000000002800000000000000000000000000000000000100000000000000000000100000000002000000000000000000021000000000000000000000000000000000000000000000004000000080040000000000000000000000000000000000000000000000000200004100000000000000000080060040000000000000000000000400000020000000000000000000002000000000000000000000000000000000000010000000000000000000000000040000000400001000000000000000000000000000880000000000000080000000000000000000000080000000000000000008400400000000000000000000000020000000000000000000000000100000000000000000000004000000000020000000000000000000000000000002000000000000002000000000000008000000000001000040000000000000000000000000000000000000040000000020010008000000000000000080000000000000000000000040000000000000200040000080000000000000000000000000000000000000001000000000000000001000000000000000000000000000000000000000000010000100000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000400000008000000000008000000000000000080000000000001000000400000000000000102000020000000000000000000000000000000000000000000000000000000004002002080000000000000000000002000110000020000020080000080000000000000001000000000000000000800000000000000000400008000000000000000000000000800000000000000000000000000000000000000000000000000000001000000000000000000400000100000000000000000002000000004000000000000080000000010040000000800000040000000000000040000000000000000000000000000000000000000000000000000010000000000000000001000000000000000000000000000000000000000000000010000000020000000000000000000010000000000000000000000000000000000000000000000000000000080000000000000020000040000000001000a000c20000400000000000020000000000000400000000000000000000000000000000000000001000000000000000000000000020100000000000000000000000000000000080000000000000000000000000000000020000000108000000000800000000000020000000000000000000000000000000000100000000000000000000000000000000000000000000004000000000080000000000000200000000000040040000000000000000000030000000000000000080000000008000000000000100000000000000000000000000000000000000000004000000000000010000000000002000000000000000000000000000000800000020000400000000008000000000000040000040000000000010000000000000000000000000000000000000000000000000020100000000000000000000000000000008000000000000000000000000100000000000000000000000000000000000000000000000000000080000000000000000010001000004000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000400000000040000000400000000000000000000000000000000000000000000c0000000000000000000000000000000000000000010000000000000000000000024000000000000000100000000000000000000000001000000200000000000000001000000200000000000000000008000000000000000000000000000000020000000000000000040002000004002001000000000000000000000000000002000800100000000000020040000000000000000000000000000000820000000000000000000004080000000000000000000080000000000000000000000000001000000010000000020000000000000000200000000000040001000000402000000000000000000000000000000000008000000000000000000000000000008000000000000000000000000004000200000000010000000000002000000000000000002002100000000000000000001000000002400000000000000000000000000000000000080000000000000000000000000000000000100040000000000000001000000000000000000000010000000000000000000000000000000000000000000000000000000000000080000000000008000000000000000000000000000000000000000000010000000000000000000000000000000000000100000001000000000000000000000000100000000000000000000000000000000080400000000008000020000000800000000000000000000000000000000000000000000000000000000004000200800000000000020080000000000000000000000000000040000000000000000000000000000000000000000000108000000004020000000000000080040000000010000000000000000000000000000000000000000000000020000000800000000000000000000000000000000000000000000100000000000008000000002000000000200000000000000000000000000000000000002000000000000000010000002000000100000000000000100000000000000000000000000000000000000000000000000000000004000000000000000000000080000000000000000000000000000000000000200000000000000000000000004000000040000000000000000004000201000000000000000000100000000000000000000000000000000000000080000000000000000000000000000000002000000000000000000000080000010000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000400000000820000000000010000d000000000000000000000000000000000000080000000000000004000000000000000000000000000000000000000800000000200000010000000000040001000000000000000000000000000002000000000000000000000000000000000000000000000800400004000000020000000000000000000000004001000000000000000200000000000020800000000000300000000000000000000000080020000000000000000000000000000000000000000000000000400000000020000200000000000000000000000400000000000000000000400000020000000000000000000000001000000000000000000000000000000000000000000000000000000082000000000000000000000000000000000000000000000000000000000000000000818000000000000000000000000001000000000000000000101000000000000000000000000000000800000100008000000000000080000000000000200000000000040000200000000000000000000000000000000000000000000000000100008000000200000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000120000000040000000000000000000000000400000000000000000000000000000000000000000200040000000000000000000000000000000000000000040000000010000000000000000200000040000040000000000000000000000004000000000000080000000000000000000000000000000000000000000020000000000000000000000000000000000000000008000000000000000000000004000000000000000000000000000000040000000000000000000800000000000000000000000000000000000000000000000000100000000000000100000000000000000000000000000004000000000000000000000000000000000000000000220000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000800000001000000000000000000400000000000001000000000000000010008000000000000000000000000000000000000000000000000000008040000000100000800000000000000000000100000000000000000000001000800000000000000000000000000000002000000000010000000000020000000000000000000000800000000000000000000000000000008000000000000000000000040000000000000000000000000000000000000000100000000000000000000000200000000000002000000000000000080000000000000000000000000000000000000000000000000000000000000004000000000000000000000040000000010000000000010000000000000000000000000000802000000000000000000000008000000000000000800020000000000000000000000001000000000000000000000200000000000000000000000000000000000000000000000000000000000000000002000000400020000000010020000000000001800000000000000000000000000000002000000000000000000000000000000000000000000000000020000001000000000000004000000000000800000000000000000000000000000000000000000000004004000000000000008000000000000000000000000400002000008000000400000000000800000000000000008000000000000000000000000100000000000000080000410000000000000008000000000000002000000000000000000000000000000000000000200000000000000000000000000000000000040000008000000800000000000000000000000000400000000080000000000000080100000000000000000000001000000000000400000000000000000000000000080000000000000000000000000000000000000000010000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000020000000000000000000000000000000000000000000000000000000800001200010000000000080001000000000000000000000000000000000000000000000000080000004000000000000000400000000000100000000400000008000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000800000000000000000000000000800000000008000000000000000002000000000000000000010000000000000000000000000000000000000000000000400000000000000000000000000000000000000000014000000000000000000000000000000000004000080000000000000000000000000000000000000000000000000000000000000080000000000000000000000001000000000020001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000001100000000000200140000000000000400000000000000000000000020000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000200000000000000000004080000000000000000000080000000800000000000000000010000000000010900000000000000000004000000000000000000000008000000000008020000000000004000000000000000000000100000000000000800000000000020000000001000000000000000000000000200000000000000040000000000000000040000000000000000000000000000000000000000000100000000000000000000000000000000000000040000000000000000000000010000000000000010000400040000000000080000000000000000000020000000000000000000000000000000800010000020000000000000000000000000000000000000000000100000002004000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000008000000000000000000000000010000000000000000000000000000000000000000000000000000000800010001000000000000001000000000000000000000000000000080000000000000000000000000000000020000000000000000000000001000000000000000000000000400000000000000000000000000010010000000000000000000000000000001000000000000000018000000000000000000000000000000000000000000000000000000020000000000200020000000000000000000000000000000000000000000000000000000000000000002000000000000000080000000080000000000008000000000400000000000000000000000000000000000000000000000000400000200000001000000800000000000100000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000400000000040000000000000000000000000040000000000000000000000000000000001000000200000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000100000100000200000000000000000440000000000000800000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000040020000000000000000000000000000880000000000000000000020080000000000000000000000100000000000000000000000000040880000000000000000000000000080000001000000200000000010040000000000000000000000000000000000000000000000002000000000000000000000000001000010000000000000000000000000200000000000000000000000000401000000000100081020000020000000000000000000000000000000000000000404000000000000000000000000000000010000000000000000400000002008000000000008004000000001000800000000000000000000000000000000000000000800000000400000000000000002000000400000080200000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000100000000000000000000000000800000000000010000000004000000000000000403000000000000008000000000000000000000000000000000008000800000000000000000000000000000000000000000000000000000140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000040004800000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000008000000000000000000000000000020008000000000000001000000000000000000000000100000000000000000000000000000000800000000080082000000000000c00000000000000000000800000000004000800000000000800040000000000000000000000001000000000000000000000008000000000000000000000000000000000000000000000000000100004000400000000010000000000002000000000000000000040000000000080000000000000010000000000000400000000000000400000000000002000400000080000000000000000004000000000000000000000000000000000001000000000400000000000000000000000000000001000000000000000000000000000000000000000000000000900000000040000000000000000802020000000000000000000010000000000000000000000000000000010000080000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000002000000000000000000000000000000000000000000000000000008000200000000020000800000040120000100000000000000008000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000100000000000000000000000040000000000000040000000200000000000040000000000008000000000000008000000000008000000000000000000000000080004000000000000014000000000002010004000000802000000000000000000000000000000000000000000000000000000000800000000010000000000000010000000000000000000000000000000000000000020001000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000080000000000202000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000800000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000004000000000000000000020000000000000010000002000000000000008000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000041000001000000000000000000000000000000000000000100400010000000000000020000000000000000000000000000000000000000000040010000000000000000000000000000000000080000000000000000000000010000000000080000000000000000000000000400000000000000000000000000000000000000000000000000080000010000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000800020000000000800000000000000000000000000000000000000002000000000010000000000001000000800000000000000000000000000008800004000000800000000000000000000000000000000001000000000082000080000000000000000000002000000000000000000000000000000000000000000000000400000000000000000001000000000000000000000000000000000000001000000004200000000000000c00000000000000000000000000000000000000000100000000000000400040000000080000000000000000000000000000000000000000000002000000001000000000000000200000000004000000000000000000000004000000000004002000020000000000000000004000020000000000000000000000000000000000000000004000000000000000000004000000000000000000000000000000000000200000000000000000000000200000000000000000000000008000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000100000000000000000002000000000104000000000000000000000000000000000800010000000000000240000000000000000000000000000000020000000000200000000000004800000000000040000000000000000000000000000000000000000000000008000080000000000000020100000000000000000020000000200000000000000000004000000000000000000000000008000000000000000000000000000002000000000000008000000000001080000000000000000000000000000200001000000000000000004000000000000000004000000000a00000000000000000000000000000020048000000000000000000000000000000000000008000000020000000000000000000000000000000000002000000000000000000000000020000010000000000000100000000000000000000000010000000000000000000000000000000000000000000000012000000000000000000000000000000000000000000100000000000001000000000000104000020400000800000000000000000000000000000000200000000000000000100000000000000000000000000000800000000000000000000000000000a00000000080000000000000000000000000040000000000000000000000020000000000000000000000000200000000000000000001000000000000000000000000000000000002000800000000400000000000000000000000000000000008000001000000080000000000000000000000000000000000000000000000000000000040000000010000100000000000020000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000200000040000008000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040800000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000800000000000000100000000800020000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000100000010000000000000000002000000000000000000000000000100010000000000000000000001000080000000000000004000000000000000000000000000000000000000000000001000000000000000000000100000002000000000080040100000000000000000000008020800000000000000002000000000000000004004000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000800000000000400000000000000000080000000000000000000000000000000000000000004001200000000000008000000000000000001000000000000000000000000000000000000000000000000000004000002000000000002000000000000000000000000000000000000000000000000000000000000000000000001000001000000000000010008000000000000000400000200000040004020008000000000000000000000000000000000000000020000000000000000000000000020000000000000000000000000000000000000000000000000000000000000080000000000010000000040000004000020000000000000000000000000000010000000000000000040000201000000000000000000400000000000100000000000000000000000000000800000000000000000800000000000010000800000000000400000000000000000000000000000000000000000000000000000002000400000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000001000000000000800204000000000000000000020000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000001000000000000000000000000000000040000082010008000000000000000000000000000000000000000000000004000000000000000000000000000000200000000004000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000800040000000000000000400000000000000000000000000000000000000004000000000000000001000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000020000000000000000000000000200000040000000000100000400000000000000000000000004000000000000100000000000000000000000000000000000000000000000000000000000000000000000021000002000000000000010000000000000000000000020000000000600000000000000010000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000100000800000080000000000000000000040000000000000001020000000000200000002000000000200000000100000000000000000002000000100000000000000000000000000000000000000000000000000000000004002000000000000000000000000000004000000000000000000000000000000000000000000008010000000044000000000000000000000000000000000000000000000000140800000000000000000020020000002000000000800000000000000000802000000000000000000000040000000000800000100000000000000000200000100000010400000000000000000000080000000200000000000000000000000000000000000000000000010000080000000000000000000000000000020000000008008000000000000000000800000000000000000000080000000000000000000000000000000000000000000000000200000000000000020000000000000000000000000000000000000000000080004000000000000000000000000000000000010080000000200000000802000000000000008000000000001000000000000000000000000000000002000000000000000000000000000000000000002000000000000000000000000084000000000000000000000000000000000000000002000000000000400000000000000000000808000000000000000000400200000000000000000000000000000080000000000000000000000000020000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000080000000048000000000010040000000000000010000000000000000000000000000100000000000000000000000400000000000000000000000000000000000000000000000000400000000000000000101000000000000000000000000000008100010200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000400000000010000000100000000000000000000000000002000080800000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000008000000080000000000000000400000000000000000000000000000000000000000020040000000000000000000000000000000040000000000000000000000000000000000000100000000000000000000000000000000000400000000000000000000000000000000000000000000200000100000000000000000004002000001000000000000000000000000000004000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000020000000000000000000000004000000000000000008000000200000000000000000000000008000202000000000000000000000000000000000000000000000000000002020000000000000000400000000000000000000000000000000000000080000000000000040080000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000040000000000400000000000000000000000000000000001000000000000004000000000000000000000000000000000000000000000000000400000000000040000000000000000000000400400000000800400000000000004000000000400000800000000001000000000000000000000000400000000000000000000000040000000004000000000000000000000000000000000000000000000000000000000000000000400000004000000000000000000000400000000000040000000000000000000000000000000000000000000000000000000000000000004000000100000000008000000000000000000000000000000000000000000000000000000000000000000000000800000000000000400000000000000000000000000000000000000000000000000100000000000080000000002000004000020100000000000000000000400000000000000000000000000008000000000000000000000000000000000000000000010000000000200000000000000000000400000200000000400000000000000000000080000008001000000000000000000000000000000000000000000000000000000000000000000002000000041000000000000000000000000000000000000000000000000020000000000000000000000000000000004000000000000004000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000040000100000000000000000000000000000000000000000000000000000000040000000000000000000042000000000000000400000000000000000400000000000000000000000000000000000000040000000000000000000000000000000020000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000200000100020000000000000080000000000000000000000000100000000000000000000000004000000000000000000000000000008000000004000000000000000000000000000000800000000000000000000100040000000000000000000020000200002008000000000000000000000000000000200000000100000000000000000000000000000000000000000000000001000000000002008000000000000008100000000000000000000000000000000000000000000000020000000000000000000000000900000000000000000000000000000000000000000410010000000000000400000000000000000000000000000000000000000000000000000000010000000000000004020000000000000000000000000000000000040000808000000000008000000020000000000000000000800000000000000400000000000004000000000000008000000000000000000000000000000000000000802000000000000008000000000001900100000001000000000000000000000000000000000000400000210000000000000000000000000001000000000000000000000000000000000001080000000000000000000100000000000000080000000000000001000000000000000000000000000000000000000400000000000000000000000000000000200000000400000008000000000000000000000000004800000000000000000000000000000000000000000000000000000000000000000000000000010000000040000040000000000000000000400000000000000000000800000000000000000000000000080000000000000000000040000000000000000000000000000000000040000002000000100000000000020000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000200000000000000080000000000000000000000000000008000800000000000000000000000000000000000000000000000000000000000000000000004000080000000040800000000000000000000000000000000000000000000000080000020000000000000000000000000000000000000000000000020000100000000000000000000000000000000000000100000000000000000024000000000000000000000220820000000000000000000000000001000000000000000000000000000000002000000000000400000000100002000000000000000000002000000000000010000000000001000000000000080000000000000000000000000000001000000000000000000000000000000000000400000000000000020000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000100000000000400000000000000000000000000000000000000000020000201000000000000000020020000000000000400000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000400000000000000000000000000200004000400000000000000000004000040002000000000000000000000000000000000000000000000000002000000000000000000020000000002000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000020000800000000000000000000040000000000000000000000000000000000000000000000000004000000000000000000000000000000000000002000000000000000000000000000100000000000000000000200000000000000000200000000000000000000000000000080002000400000000000000000000000000000000000000000000000000000000000000000000000000000200000000004000000000000000000000400000000000000040000000000000000000000000000000000000000040000010000000020040000000000084000000000030000000008011000000000000000000000000000000000002000001000000200000040000000000002000000000000000000000000000000000080000000000010000002000000000000000000000000000000000000000000000000000000000000000000000000000000084000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000004000000000000000000000000000000000000008000000000000000000000000000000000000000000000800000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000020000000000000000100000000000000000000000004010004800000000000000000000000000000000000000000000000000000000000000000000000020000001000000000080100000000000000001000000000000004000000000000000000000000008000000000000000000000000000040000000000000000000000000000000080000000000000000000000000000000000000000000000000800000200000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000001000010002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000220000000000000000200000400000000000000100000100000000000000000000004000000000000000008000000000000000000040000000000000000000004000000000000000000000000000000000000000000000011000000008000000000000000000000000000000000000000000000000000010000000000000000000002000000000000000008280000000000000000000000000000000004000400000000000000000000000000000000000810000000000000000000000000000000000000000000001820018000200000000000080000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000400040000000000000000000000000000000000000000000001000000000000000000000002000040080000000000000000000000000000008000000000000000000000000000000000000000000000000000000000001000000001002002000000000000000084000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000200000000040000000000000000000040020000000000000000000000000000000001200002000000000000000000000000000000000000000000000000000000000040000000000000000000000000000018802080000000000000000080000000000000000200000000400000000000000000000010000000000000000000000000000000000000000000000000000000408800800000000020000001000004000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000002000000000000000000000000000000000000000002020000000000000000000000000000000000000000000000080000040000000000000000408000000000000400000000000000000000000004000000800000000000000000001000000000000000000000800000000002000000000000000000000400000000000000000000000400000000000001000000040000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000010000000000000000002000000000000000000000000000000080004000000000000000000000000000000000104000000014000000000000000000000000000000000000000000000000000000008000000000000020000000000004000000000000000000000040000000000000000000200000000000000000000020000000000400000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000020000000000000000000000008000000000000000000000000020800080000000000000000000000000000000000000000002000000000000000000000000000000000000000010000000000000000000000000000000000000000002000000000000000001000000000200000000000000000000400000000000000008000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000200000000000000000000000000000800000400000000000000040000400000000000000000100000001800000000000001000000000000000000000000000000002000000000000000000020000000000000000000000000000400000000000000000000000020000000000000000400002000000000000030000000000008000000000000000040000000080002000000000000000000000000000000000000000000000000000000000000000000200400200000000000000000000000000000000000000000000000000000000000100800000000000000008008000000000000000000040000040000000000000000000100000000000000000000001000020000000000080000000000000000000000000000000000008000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000100000000200000000000000000000008000000000000000000000000000000000000000400000000000000800100000000000000000000008000000000000000004080000020000040000800000000000100000000000000000000000100000000000400000001000000000000020000000000000000000000000000000080000000000000000000000000080000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000001000000000100000010000000000000000100000000000000000000000000000000000400000000000020008000000000000000000000000000000000000000000000000000810000000088000040800000000008000000000000010400000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000080008000800000000000000000000000000090000000000000000000101201000000000000000000000000000000000000000000800000100080000000000000200000000002040000000000000000000000000000000100000000000000000000000400000000000000000000000000000000000080000000000000400000000000000000000000000000000000000000000000000000400000000000000000000010000000000000000000000000000000400000200000000000080000000000002000000000000000000210000000000000000000000000000000000000000000008000000010000000040000000000400000000000001000000000000000000000000000004000000000000000000001000000000000400000000000000000000080001000000000000000000000000000000000800000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000800000000000000000180000000000000000000000000000000000800000000000400000000000002000000000000000000000000000000000000000000000000001000000000000000000000000000000000000080000000800000100000000000200000000000000200000000000000008000000000000000000000800000002000202080000000000000008000000000200000000000081000000000000000000000000000000000080000000000000080000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000008000004000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000100000000000000000000000000000000080000000000000000000000000010000000000000000000000000000000200000000000004000000000000000000100000000000000000000000000010002100000000000100000000000000000010000000000000000000000000100000000000000000000000000002000000000000000000000000000000000000000000000000010000100000000020000000000000200100000000000000000000200000000004000000000000000000000000000000000000000000000000100000002000000040000008000000000001000000000000001000000000000002000000400010000000000040000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000040000000100000100000000000000000000004000000020000000000000000000020000000c0000000000000000000002000000000000000000000000080000000200000000000000200000000000000000208001000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000800000000010000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000400000000000000000010000000001000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000800100000000000000000000000000000000000400000000000000008008000000000000000000000000000200100000000000000000000000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000002400000000000000200000000000000001000000000000000000001000000000040000000000000000000000000000000010420000008000004000000420000000000000088000000000010000000000000000000000000000000600010000000000000000100000000004000200000000800000000000000000000000400000020000000000000000000100000000000000000000000000001000000000000000012000000001000080000000000000000000000000000004000000000000000800001000000000000080000000000000000000000000000000000100100000000000000002008000000000000000020000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000200000008000000040000000000000000100000000000000000000000000000000000000000000000000002000000200000000000000000000400000000000000000000000008000000000000000000000000400000000010000000000000000000000000000000000000000000000000000000000000000000000000000000400000040000000100000000000000000004008000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000100000200200000000000000000000000000000000000000020000000000000030040000000000000000080000000000000000002000000002000000000000000000000000000001000000000100000000000000001000080000000004000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000020080000000000000000000000000000000000840000000000000000000000000000000000000000000000000000000008000000000200000000000180000000000000000000000000000000000200000000010000080000080000000000000000000000000010000080000000000200000040000000800000000000000000000000000000000000000000000002000000000000000000000000000000000000020004000000000000000100000000000000080020000004004000000000800000000000000000000000004000000000800000000082010000000010009000000000001000000000000000000000000000000000001020000000000140002000000000000000000000000000000000000000000040000000000004000000000000000000000000000000000000000000000108000000000000000000000000000000000000000000000100000000000102000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101000008000000000000000000000000000000000000004002000000000010000000000000000000000000000000000800000000040400000000000000800000000000000000000000000000400000000000001000000000000200000000000100000000000000000080000000000000000000008000000000000000000000000000000000000000000000000000000000000001000000000000000000000800008000000002000000000020000000000006000000010000000200000000000200000000000000000000000000000000004000000000000000000000000000000000001000000000000000000000000000000000400000000000000000000200000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060000000000080000000000000000000000000000000000004000000000000400000000000000000000000000000200000000000000000000000000010000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000001000400000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000008000000020000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000400000000000000000000000000040020000000000000000000000000000000000008000208000000001000000000000000000000100000000000400000000000000000000100000000000000000000080000000400020020000000000000010000002000000040000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000002000000000000000000000000000200000000080000000000000000000000000000000000020000000000000000000000000000040000000000000800000000000000000000002000000000020000010000000000000000000008000000000000000000000000000000000002000000001000000000000000000400000000000000000000000000000000000000020000000000000000080000008080000000000000000000000000000000000000000000000000000000001000000000000000100000400000000000000000000010080000000000000000000000000000000000004000000000000000000000000000000200000000000000000000000000000000000000000000000000040000000000000002000200000000000000000000000000000000400000000000000000000000000000000000000000008000000000000000001000000004000000000080010000000000000008000020000400000000000000800000000000000000008000000000000000000000000000004040200000000008000000000000000000000000000000000000000000000100000000000000000000000000000400000000000000000020000000000000000000000000000000000100000000000000080000010000010000000040000000000008000004000000000008000000000002000000000400000000200000000000000000000000000000000000000000000000000000000020000000002000000000100000000000000000000000000000000001000000000000000000000800000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000004000010000000000000080000000000000000000000002000000000000000000000000000000000010400000000000000000000000000000000000020000000000000020008000000000000000000000000000000000000000008000000100000000000000010000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000080040000000000000000000000000000000000001200000000000000000000000000000000000000000000000040000000000000000000020000000000000000000000000400000000060000000000800080000000000010000000000000000400000000000000000000000000000000000000000000008000000000000000000000000000000000000000081000000000000000000040000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000008008000000040000000000000000000000000008000000000000000000000000000000000000000000000010000000020800000000000000000000000000000000000000000000800000000000000000000000100000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000010000000000000800000000800000000000000004000000000000000000000000000000000000000001000000000001000000000000001000000000000000000000000000000000000000010000000000002000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000800000100000040000000020100000000002004000000000000000000000000000000000000000000000000000000000002000000000000000000010028000000000000000000000000000010200000800080000000000000000000000000000000000000400000000004000000000000000000000000000000000000004000000000000000000800000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000200108800000400000000000000000200000000000000000000000000000000000000000000000200000000000000000000000001000000000000000000000000000040000000000001000000000000000000000800000000000000000000000000080000008000000000000100001000000000000000000000000000000000000000000000008000080000000000020200020000000040000000000000000040080000100000000000008000000000002000000000000000100000000000000100000080000000000000004100000000000000000000000000000008000000001000000000000800010200000040000004000000000000000800000080000100000000000000000000100000000000000000000000000000000000000000000800000400000010000000000000002000000000008000000000000000000000000008000000000000000080000000000000000000000000000000000000000000000000000000100000000000000200000500000000040001000000000000000000000000000000000088000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000008000000000000000000002400000410000000000000000000008014002000000202000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000002000000000000000000000020000000200020000000400000000000000000000000000000000000000000000000000000000010000000000000000000000000004000000000000000000000000000000000020000000000040000800000000000000000000100000080000000000000000000000004000000000010000400000000000000400000000000000000000000000000000008000000000000000000000000000000000020000010000000000000000000000000001000000000000100000000000000000000000000000004000000400000000800040004000008000000000000000010004000000000010000000080000000000000000000000000000008000000200000000000000000000000000000000000000000000000000000000000000004000000000000000000000000010000000000000080020040000000000000000000000000000008000000000000004000010000000000000001000000000000000000008000000000000002800000000000008200000800001000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000020000000040000000000000000000000000000000000000000000000000400000000000040000000000000000004000000000102000000000000000400000080200000000610800000000000000000000000000010000000000000000000000000040400c0000000000100000000000020000000000000001080000000000000000000000000000000000000000000001000000000000008000000008000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000100000000000008000000000000400000000000100000000480000001000000004000002000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000020010000000800001000000000000000000000000000000000000000000000000000000000000020000000000008000000000000000000000000000000000000000000000000000000000000000010000000000000000080000000000000000000000000000000000000c000000400000000000000000000000004000000000000000000000000000000000000004000040000000008000800000000200000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000300000000000801000000000000000000000000000000008008000000000000000000000000000000000000000000000000000000000002000000000000000001000000000000000000000000000000000000004000040000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000040000000000800000000000000000000008100000000000000000000000000000000000000000100000000000000000000000000000080000000000000000000000000000000000000000400000000000000000000020000008010000000000000000200000001000000000000000000000080000000000000000000000000000000000000000000000000000000000020000000008000000000000000000100000000000000000020000000000000400000000000001000000000000000000084000000000014000000000000000000000000000000000000000008002000000000000008000008020001220000008000000000000000000000800000000000000000000000000010000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000001040000000000000000000000000000000008000000000000000000000000000000000000000000000200000000000000000000000000000010000000020000000000000000000000000800000000000000000000000000080000000000000000000000010000000000000000000010000800000000400000000000400000000000000000000000000200000000010010000000000000001000000000004000000000000000000000008000400000000200000000000000000000002000000000200200000a000000000400001000000000000004000000000000800000000000000200000000000000000000000000000000000000000000000004000000000000000000002000000000000000000000000000000000000000000000000000080000000000000002000000000040000000000000000022000008200000000000000000000000000000000800000000400000800000000000000000000000000000000000000000000000000008000040000000003000000000000000000010000000000000000000000001400000000000000000000000000000000000800000000020000028000000100000000010000000000003580004000000000000004000000000000000000800000000000000000080000000000000200000000000060000000000000000000000000000000000000000000000000000000020000000000000000000000040000000000000000000000000000008010000000000000000000000000000000000080000040000000000000000000000000400000100000000000000000000000000000000000000000000000020000000000000008000000000000000020000000000000400000000000000000000000002000000004000000000000000000000000100000000000000000000020000100002000000000010008000000000001040000000000000000000040000000000000000001010800000200000000000000000000000000010000000000000000000000000000000000020000000000000000000000000000000000080080000010000000000000000000020000000800000002000000000000000100000000000000000000000000000000400000000000000000000010080000000000000000404000000000000200000000000000800000000080100000000000000000000000000000000000400080000000000010000000000000000082000000000000000000000000000008000000000200000000000200000000000000000000000000000000000000000000000000000080000200000000000000000000000000000000000000000000000000000000000200000000000000010000000000000000000040002000000000000000000000000000000000000000000000800000000000802000000100000000000000000000000000000000000000000000000000000000000000000200000000000000040000080000020000000000000000000000000000000000000000000000000000000000000104000000000000000000000000000000000200000000000000000000000000000800000000000000000000000000000000080000000000000000000010000000000000000800001000000000000004000000000000000000000000000000010000000000000040000000000001000000002000008040000000000000000001000000000000001000000020000000004000018000800000000000000000000000000004000000000000000000000000000000000000000000000000000000002000000000000008000000000001020000000000000010000000000001000000000000000004000000020000000000000000000008000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000400000000000008000000000000000000000000008000000000000000000000000000000000000000000000100000000000002000000000000001000000008000000020000000000000000000000000000000000000000000000000000000008400000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000042000000000000000000000000200000000000000000000000000000020000000000000081000000000810000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000801400000800000000000008000000000000000400000000000080000000000000000000400000000000000000400000000000000000040000000000000100000000000020000000000000000000000000000000000000000000000000000000000800000000800000000020000000000002000000000000000000000000000000000000000000000000000000000000020000000200001000100020000400000000000000000000000000000000000000000000000000000000000080000000400000000000000002000000000000000000000000000400000000000000001000000000002000000000000000000000104000000000000000200100000000000000000000000000000000000000100000000000000000000000000000000000000000008000000000000000000000008004000100000020080000000000000000000000000000100000000000000000000004000001000004000800000000000000000400000000000000000000000000400010000000000000000000000000000000020000000000000000000020000000000000000000000000000000000000004000000000000000000000000000200000000020000000028000000000000020000000040000000000000000000040000000000000000004000000000080000000000000000000000000000000001000000000002000000000000008000000000041000000000000000000800010000000008000000000000008000000000000000080008000000000000000000000000000080000004000000000000010008000000002000000000000000080008000000000000000000000000000000000000000000000000000000000002000000000000000000800002000000000000000100000000000000000000000000000000400000000000000020000080000000000000400000000000040002000008000000000000010000000800000040000000000008000000080000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000002000008000008000000000000800400003000000000000000000000000000000000020000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000040000001000a000000000000000000000000000000000000000000000000000000000002100000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000001000000000000000000000004000000000000000000000000000000000000006000000000000000000000000000000000008008001000010000080000000000000000000000000000000000000000020000000000002000000000000000000000000000000000000004000000000100000000000000000000000000004000000000000000060000000000000000000000000000000000000000000000004200000000000000000000000000000000000000000000000000000002008000000000008000000000001000000001000000000000000000000000000000000000082000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000040000200100000000000000000000000000000000020000000000000020000000000440000000000000000008000000000000000000000000018000000000000040000080000008000000000000000000004000000000000000000000000000800040000000001000000000000000000000000000000000000000204000000000000000000000200000000000000004000000000010000800000000000000000000000000000000000000000000000000000000000000000000000000000020000000011000000000000000000000010020000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000110000008000000000000000000000000000000000000000000000000000000000008000000000000000000000000000001000000000000000000004000000000000000000000000000000000000000000000000000000200000000000000000000000000000100000000021002000000000000000000000001000000001010000000000000000000000000400000000010000000000000400000000001008000000000000000200080000000000000000020000000000000001000180000000000000000000000000000400000000000000000000000040000000000000000080000000000000000000000000000000000000000000000000000000000808000400000000000000000000000000000000002000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000000000000001000000000000200000000000000010000000000000000010000000000000000000000000000000000000008000000400000120000000000004000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000002000000000000001000000008000000000000000000000000000000000000000000000000000080000000000000000000000000000000010000100000000100000000010000000000000001000000000000000000120000000000000000000000000008000000000000000000000000000000000000000200000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000200000000000000000000000000000000000000040000000000000000001000000000100000000008000000000004000000000000000000040000000000000000001000000000000000000000200000000000000000000000000000000000000000000400000000000000000000000000000000000000000000008000000000000000000000000000000000000004000000000000000000000000000000000010000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000400000000000000000000000000000020000000000000000000000000000000000000200000000000020000000020000000000200080000000000000000000000000000000000800000000000000000020000000004000000000000800020800000000000c0000000040000000000000000000000800000000000000000000000000000000000000000000000000000100020000000000000000000000000000000000000040000000000000002000000000000000800080000000000000000000000000000000000000000000000000000000000200000000000000000000000001000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000002000000000000000040000000000400000000000000800000002000000000000000000000200000000000200000080000000000000000000000000000000000000000000000000000000040000000000000000000000800000000000000000000000000000200004000000000000120021000000000000008000000000000000800000000000000000000400000000000000000000000000000000000400000000040001000000008000208000000000000000000000000000000000000082000000800040000000000000000400000000000000000002000000000000000000000000000000000000000000000000000002000000000000000001000000040000000800000000000000040008000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080200004000000080000000000000000000004000000000000000000000000000000000004000000000000000000000000000000000000010000000000400000000800000000000000000000000000000000000000100000020000002000000000000000020000000000000000020000001008000000000000000440000000000000000000000000000010000000000000040000008000008000200000000000000000000000000000000000800000800000000000000000000000000000000000000000000000001000000000800000008000000000000040000000000000000000000000002000000000000000000000000000000000000000000000000001000000008004000004000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000400000000000000000000000000000010000000000000000000000000000000080000000000000000000020000000000000001000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000200000000040000000000000000000000000000000000000000000000004000100000800000020000000200000000000000000000000000000000000020000000000000000000000008000020000000000000000000000000000000000200000000000002000000000000000000000000000002080000400200000000005000004000000800000000000000000000000000000000000000000000010000000000000000000200000000000000000000000010000000000000000000000000000000000000000000020000000000008000000000000000000000010000040000000000002000000000000000000000000000000000000000000000000000000000000000000040000000000000000100000000000000000080000000000000000000000000080000200000000000000000000100000000000000000000000000000000010000000000000000000000000000000000000000200800000000000001008000000000000000000800000000000008000000000000000000000000000000000000000000040000000000000000000000000000000000100000000000000000000000000000000000000000800000000000000000010000000000000000000000000000000000000000000000400000000000000000000000000400000000000000000000000000000000000000000000000000000000000100000000000040000001000000000000000000000000000000000040000000000000000001000000200000020000000000002000000000040000000000000000000000008000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000080000000000000000000000080000000000010000000000000000000000000000000000000000000000000000000001000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000080002000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000002000000000400000000000000000080000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000080000000000000000008000200000000000000000000000040000000000000000000000000000000000000000000000000000000000000000020000000040000000000000000000000000000000000000000000000000000000000280000000000000000000000000000000000000000400000000000000000800000000000000000000000000010000000040800000000000000200000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000080004000010000100000000000008000000000000000000000000000100000020100008000000000000000080000000000000010000000000000000000000010800000000000000000000008000000000002000000000000000000400000000000000021000000000000001000000000000000008000000000000004000000000800000000000002000000000010c000000000000000000000000000800000000000000000000000000000000000000a000000000020004000000000000000000000000000000000000000000000000000000001000000000000000000000000100001080000000000000000000000000000000000000000000000000000800000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000208000000800000004000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000010000000000000400000000000000000000008000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000100000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000008000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000001000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000009000000000000000004000000000000000000800000000000000000000000000000000004000000000000000000000000000000800000000000000000000000000000000000000000000000000000080000000200000000000000000000000000000000000000000200000000000000000800000000400000000000000000000000000000000000000000000400000000000000040000000000000000000000000000000000000000000000400000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000040400000000001000000000004000000000000000000000400000000008000000000000000000000000100000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000400800000000000000000000000000000000040000000000100010000000000000000000000000000030040000000000000000000000000000000000000000000000000000000010800000000000000040010001000000000000040000000000080000000000000000000000000000000000000000000000010000000000000000000000040000000000000000000010800800001008000000000000020000000000004100000000000080000000000000008000000000000000040000000000000000000800000000000008000000000000000000040000000000000000000000040000000000000000000000000000000000000000000000000000000000004000000000000800001000000000000000000000000100000000000000000800000000000000000000020000080008000000000000000000000020000000008000000000000000000000000000000000000000000000000000000020000000000000000000000000000000800100000000000000000000000000000000000000000000400000000102000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000800000000000000000000000000000000002000000000000000000000000000000000000000000000000002000000000000000000020000000000000000000000000000000100080000000040001000000000000000000000000000000000000000000000000000000000010100100000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000001000000000000000000008000000000800100000000020010000040000004000000000000000000001000000000000000001000000000000000000000000000000000000000000000000020000000000000000002000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000020000000000000080000000000040000000000000120000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000008000000000000000000400000000000000000000000000000010000000800000080000000000000000000000000000000000000800000000000000000000000000000000000000000100000000000000001000000000000000000000000000100000000800000000000000200000000000020000000000000000000000000000000080000000000000000000008000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000110000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000004000200000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000040002000800000008000040000000000000400000000080000000000200000000000000000000000000080000000000000020004000000000000000000000000000000008000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000100000000010000000000000000000000000001000000000100000000000000000000000000000000000000000001000000000000000000000000000000000040000000000000000080000000000400020000000010000000000000000000000000000000000000000100000000000000002000000008000000000000000000400000000100008000000000000000000000000000000000000000000001000000000000000000000000000000000000000000400000000030440020000001000000000000000000080000000000000000000001000000001000000040000000000000000000000000008002000000000000000000000000000000000000000000000000000000000040000000000000001000000000004a00000100000000000000000000402000000000000000000000000000000000000000000000100400000000000000000000000000000000000002000000000000010000200000000000000800000000000100000000000000100000000000000000000008000000000000000100000000000000000000000000000000000100002000000000000000004000000000000004000000000080000000000080000000000000000008000000000000000010000000001000000000000000000000000000200000000000000000000000004000000000000000000000000000000000000100000000000800000000000000000000000000000000000000000000000000000000400002000200001000000000080200000010000400000000000000000000800040800000000000000010000000000040000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000100004000000000000000000000000000000010004000000000000000000000000400200000000000000000000000000000000000000000000000000000000000000000000000000000000000000080008000000000000000000000000000000000008000000000000000000000000040000000000000000000003000000000000000000010000000000010000000000000000000080000800000000000002000000000000400000000000000000400000000000000000008004000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000010000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000820000000008000000000000000000004400000000020000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000002000000000000000010000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000004800000000002000000000000000000000000000800000400000000000000000000100010000000000000000000000001000000000000000000080000000000000000000000000000000008000400040000000002000000000000000000000000000000000000000000000000010000000000000000000000100080000000000000000000000000000000000000000000000020000000000000000000000000000004000000000000000000000040100000000000000000040000800000000800000000000000000000000000000000000000000000000400000000010001102000000000200000000000000000000100000000000000000002000000000000400000000100010000000000000000000000000000000000000000000000000000000000000000000000000400080000000000000000000000000000000000020000000000000000000000000000000000000000080000000000000400100200000000000000000000000000080000000000000000000000000000000000014000000000000000100000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000002000000000000000000000000000080000000000000000000000000000000000000020000002000008000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000200000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000001002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000002000000000000000000000000000000000000010000200000000040100000000000000000000000000000000000100010040000000000000080000000010000000000080000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000002000200000010000000000000000000400000000000000000000000000000000000000042000000000002000000000000000000000000800000000000000000000000000000000010000000000000000000100500020000000000000000000000000000000100002000000000000000000000000000000200020000000000100000000000000000000000000000000000000000000000000000000000000000000000000002000000000010000000000000000000000010000000000000000000000000000040010040000001000000000000000000000000080000000000000000000010000000100000000000000000000000000000500100000000000000400000000010000000002000000000020000040000040000000000020000000200000000000000000000000000000000000000000000000040400000000004008000000008000000000000000000020000000040000000000000000000000000000000000000008000000000000022000000000000000000000000000000004001000000000000020000040010000000000000020000000000000004000000000000000040800000000200000000000000000100000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000200000000080000000000800000000000000000000000000000000000000010020000000000000200000080001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000200000000000000000000000000000000002000000000000000010002000000000000000000000000000000000000000000000000000000000000008100000000000000000002000000001000000000000000002000000000000200000000400000400200000000020000000000000201000000000000000000008000000000104000000000000400000002000080000010000000000000010000000002000040000400008000002000001000000000000080000000000000000000000000402000000000000004000000000000000000000000000000000440000000000000000000008000000004000000000010000010000000008000000000000000000000000000000000000000000002000000000200000000000000000000200004000000000000020000000010000000000000000000000000001000400000000000000800200004000000000008000000000000100000000000002000000000000000000000000000000000000100000000020000000000000000000000000000000000800000000008080000020000000000001010000000200200000000000000000000000000000000000000000000000000000000004000000010000000000000000000000000000004000000000000000000000000000000000000000000000100000000000000000000000000000000000000800002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000800000000000000000001000000000000000100000000000000000000000000000000000000000000000000200000010002000010000000000000000000000000000000004000000000000000000000001000000000000000000000000000000200000000000040000000004000000000000000000000000040000000020000000100000008000000020000001000000000000000020000000000000080000000000010000000000000000000000040000000000022000000000000000000000000000000004000000000000000020000000000000801000000000000000000000000011000000000000004000000000000000000000010200000200000000000000000000000200000000000000000000000000000000000000000000000001000000000000000000000000000000000000402000000000000000000000020000000000000000800008000000000000000000000000000000000000000000000000000000000000000000000000000000100400000100000000000800000000000000000000000040000000000000000000000100000000000100000000080000000000000000000000000040000000000000000020000000000000000000000000000000000000000000000000000000000800000000000000000000008000800200000000000000000000018010000000000000000000000840040000000000000000000000200400000000000200000000000000060000000000400080000000400010040000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000800000000000200000000000000000000000000000080000600000000000000080000000010000000800000200000008000000000000000010000000000000000000000000000000000000000000000000000000408000000000000020000000000004000000000020000000000000000000000000000000000000000000000000000000000000000000000000010000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000008008000000000000400000000000000000000000000000000020000400000000000000000000000000000000000004000000000000000000000000000100000000080000000000800000000000000000000000000000000000400000000000000000000000000000000020000000000000400000000004000000000000000000000200000000000000008000000000000000000000000000000000000000000000000200000000800000000000000400200000000000000000000000400000100000000000000000000004000000000000000000000000040000000080000000000000200000000080040000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000004000004000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000100000000000000000000000000000000000000000000000000000040000000000000000000000400000000000010000000000000000000020001000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000200000000000002000000000000200000000000000000000000102000000000000000000020000000000000004000000010000000000000010000000000000080000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000001000000000000000400000000002000000408000000000000000000000000000000000090001000000000000000000000000000000000000000080000000010000000000400000002000000000000000000000000000000000000000000000000000000000200000000000010020000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000800000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000004000000000000000008000000010000000000000040000000000000000000000000000000000000000000000000000002000200000000000000000040000004100001000000000000100000000000000000000000000080000000000000000040080000200000000000000000001000000000000002020000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000020000000100000000000010000000000080000000000000000000003000000000000000000001000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000084000000000000000000000002000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000880000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000400010000000000000080000000000000000100000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000002000000000000200000041000000000000000400000000040000000000000000000000000000000010000000001000000000000000000000000000000000200000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000020000000040000000000000000000000000000000000000000840000000000000000000000000000000000008000000000000000000000008040000000000000000000000002100200000000000000000000000000020000000000000000000002024000000000000000000000000000000000000000200040000000000010000000000000000000000000080000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000008000000000000000020000028000000000000000040000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000100200000000000000000000000000000080000000000000000000000000000000000000001000100000000000000000000000000000000000000000008000000000000000000000000000000000000040800000000000000040000000000000000000000800000000000800000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009100000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000200000000000020000000000000000100000000000400000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000400000000000000000000000010000800000000000000000000000020010000000000008000000010000000000000000004000000000000000000000000000000000000000000000000008000000000000000004000000000000040000000000000000000000000000080006000000000000000000000000000000000000000400200000000000000000000000000000000000000000000000000000000100000000000400020000000000000000000000000000000040000000000000000000000000080800000000000000000000002000000000000000000040004000000000000000000400000000080400000000000000000000000000000002000000000000000000000800000000000002000000000000400000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000100000000001000000000008000000000000000000000000000000000000210000000000000000000000000000000000000000000000000000008100000000000000400000000000080000000000000000000000000000000000000000800004000100000001000000002000001000000000000400000000000020000000000000000200000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000004000000010200000000000000000000000000000000000000800000000000000000020000000000000000000000000000000000000400000000000001000000000000200000400040020000000000000800000800000000000000000000000004000000100000000200000000000080000000000000000008000000000000000000000000000000000000000400000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000020000000000000000000100000000000200000000000000000000000000000000000000000000000100000000000000000000000000002000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000100000000000000000000000400000000000000000000000000000000000000000080000000000004000000400000000000000000000000000000000000000400000000000000000000000040000000000000000000000000000010000000000000000000000000000000000020000000000000000000000000000000000000000000000008400080000000000001000000000000000000000000000000000000012002000000000000000000001000000000000000000000000000800000000000000000000000020000000000000000000010000000090000000000000000000000000000000000000002004000000002000000040000000000000000000000000000000000001000000000000004000000000000800000000000500000000000000000000000000000000000000000000000800000020000000000000000000000000000000000000000000000000008000000000080000000000000000000800000000000000002000000000800000400000000000040000000000040000000000000000000000000010000000000000000000000000000000010000000000000000000000000000000000000000000000000000200000000000000000000040000000000000000000000000000000000000010000000000000000000000000000000000000000040000000000000000000000000000100000008000000000001000000000000000000010000000008000000000104000000000000000000000000000000000000000000000200000000000000000000000000000000000040020000000000000000000000000000000000000001000000000000000000000000000000200000000000000000004100000000000000000004000000000000000000000000008000000200000000000000000000000000000008000000100000000000000000000040000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000010000c0000000000000000000000000000200000000000000000000000000000000000000000000000000000008000000000000000100000000000000000000000000000000000000000020010000000080000000001000000200000000000000000000020000020010000000002000000000022000100004000400000000200000000000008000000200080020000000000004000000000000000000000000000000000000800000002000000000000000802800800000000000000000000000000000000000100000800000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000020000000000000000000000000000000102200000000000000000000000020000000010010200040000400000000100000000000040400000000000080000000000000000000000000000000080000000000000000000000000000000000000000000000000000010400800000001000000000000000000000000000000000001000000000000000000000000000002000000000000000000000000000000000000000000000020040000000000000000000000000000000000000000008000080000001000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000010800000000000000000000000000000000120000000000000000000000000000002000000010400000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000001000000000002000000800000801000000006008000000000000000000000000000000800000000000000000000000004000000000000010000200000002000000000000001000000000000000000000000040000000000800000000000000000000000000000000000080000000000000000000020000040000000000000000000001000080010000000000000000000000000000000000000000000002000000000000000000000000000000008000000000000000000000000000000000000000000000000004000200000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000180000800200000400000200000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000002000000000000000000001000000000000000000000000000000000000000000400000000000080000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000100000000000002000000000000000000002000000000000020000000000020010000000000000000008000000000000000000000014000000000000040000000000008000000000000000000000800000000000000000080000000000000000000000400000000000000082200102000000000000000000000000000000000000000010000000080000000000000000000000000000000000020004000000000000000480000000000000020000100000000000000000000000008000000400000000000000000000000000000000000001000000000004000008000800000000000000000001000000000000000000000000000000000000000000000000000000400000008000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000400080000000400000004000000000000000000000000000040000100000000000000000000000000000000000000000000044000000004000000000000000000000000000080000000000000008000000000000000000080000000000000000020100000000000000000000000000000200000000000400010000000000000000000000000000000000000000000040000000000000020000000000000000000000000002040000000800000000040000000008000000000000000000000000000000000000008000000000000000000000000000080001000000000010000000000004000000000000010000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000400000000000000000000001800000000008000000000000000000020000000000000000010000000000000000000000000000000000010000000000000000000200000000000000000000000000000000000000000000000000000000000000000200000040000000000000004000000000020000000000000000000008000002000000000000000000004000000000004000000000000000000000000000000000000000820002000000000000008000000000001040000000000000000000000000000000000000010000000100200000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000008000040000000000004001000000000000000000000000000000000000000000000000400000000000000000000080000000000004000000000000800000000000010000000000000004000000000000000000000000004000000000000100004000000000200000020000001000000000000020000000000000000000000000000200001000000000080000000000000000000000000000000002000000000000000400000000000000200000000000000000002080000000000000000000000000000000000000000080000000400000000000000000000000000000000000000000000000000000008000000801000000000000000002000000000000000000000100000000000100000000000000000000000000000000000000000000000000000040000000000000000000000800000000000000000000000000000000000000000000000000008000020000000001000000000000000004000000000000200000000000000000000000000000000000000000008000000000000000100001000000004000000000000200000000000000000000010000000000000002000000000020000000000000000000000000000000000100400000000010000000000000000000000000000000000000000000000200000000400000800000010008108000000080000001000000000000000000100000000000000000002000000000000000200000000000002000000004000000000000000000000000000040000000000000080000000000000000000000000000000000000000000000000009000000800000000000000001000000000000000000000000000000040800040000000010000000000000001000000002000000000000000000000000000840000000000000000000000000000000000000000000000000000000800000000000000000000000000800000000000200900000002000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000001000000004000000000000020000000020000000000000000200000004040040000000000000000200000800000000000000000000100004000000000500000000000080000000800000000000000000000400040000000000000000000000000000000004000000000008000000080000004000000800000000000000000000020001000000000000000000000000000000000000000000000000000000000800000000010002000000000000400000000000000000000000200005000000000004000000000800000000000000002000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000020000000000000000000000000000000000000000000000000000000800000400004000002000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000001000000002000000400008000000000000100000010000000080000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000800400000000000000000000001000000000010008000020000000000000000000000000000000000800000000000800000000000000000800000000000000000000000002000000000080000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000010000000000000200000000000000000000000000010000000100000000000000000000000000000000000000000000000000040500000100000000000000000000000000400000000000010000000000000000000000000000000040000000000000000000000410100000200000000000000000000000000000000000000000000000000000000000000000008000000000100000000000000000000000000000000020000000000004000000000000000000000000000800000000040000000000000000000020000000000200000008000000000000001000000000080000000000000000000100000000000000000000010200000000000000000000000000000000100000000000000000000100000000000000000000000000000002000000000000000000004000000000000000000080000000000000000000000000000000002000000004000000000000000000000410000000802000000000000000000000000000040200400000000000000000040000800000000200400000000000000000000000800000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000100000000000000400000000000000000800000100000000000000000000000800000000000000000200000080000080000008000200000000000000000000000000c00801000020000000000000000000000000000100000001000000000000000000000000000000000000000000000000000000000000000000000200000000000000000040000000000100008008000000000000000000000000000000000000000000000000010000000000000000000020010000000000000000000000000002000000100040000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000200010000000000000000000000000000000000000000080000000000000000000000000004000000040020000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000040000000000000000100000000000000000000000010000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000080000040000000000000200000000000000000000000000000000800000000000000000000000201000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000100820000000000040000000000000000000000000000000000400000000000000000000000000000004000000000000000000000000000000000000004000000000000000000000008000000000000000000000000000000000000000000000000000400000000000000000000000010000000000000000000000000000080000000000000000000000000002200000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000100000000000000000000000000000000000000000000000000000000000040000000000000000000000200000000000000000000000000000000400108000000000000000000000000040000000000800000000000000000200000000400000000000000000000000000000000000000000000008000000000000004000000000000000000002000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000008000001000000000000000000000000000000000000000000000000000000000000000000000000000100000000020100000000000000100000000200000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000004004000800000000000800080000000000000000000000000000102008000000000000000000008000000000000800000000040000000000000000000000000000002200000020000000000000000000000000000000004000000000000000000001000010000004000100000000010000000000000000000001000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000020000000004000000000000000000040000000020000000000010000000000000000040000040000000000000000000000800000000000000001000000000000000000000010000000000000000000000010000000000000000000000000000000000002004000000000200000800000000000000000000000000800000000000000000000000000000000000000808000000000000100000000000200000000000000000000000000100000000000000000000000000002000000000000000000000000000000000000000000000000000040000000000000000000000000010000000000000000000008020000000000000000000000000000000000000000000000000000000000010000000000000040000000000000000000000900000200000000040000000000000000800000000000000000100000000020000000000000000000000000000800008000000000000000000000000800000000000000000000000000000000000000000008000000000000000000010000000000000000400000000000004000000000000000000000080000000100000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000040000000000000000000000004000000000000000000800000000000000000000000000800000000000000000000000000000000000000800000000000000400004000000000000000000000000000000000004000000000000000000000000004000200000000100002000000000080000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000040000000020000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002004000000000000000000000000000900000000000000000000000100000000000000000040000000000000000000080000800000000010000000000000000000100020000000000001000004000000000000000000000000000000000000000000000000000000000000000000000000002010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000002010000000004000000000000000000000000004000000000000000000000000000002000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000800000000000000000000000000000000000000000000000000000000000000000000000000000000100100000000000000000000000000000008000100000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000200000080200000000000000000000000000000000000000040000000000040000000000000000001001000000080000000000000020000000000000080010000000010000000000000010000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000020000000000080000000000000000000000000000000000020000000000000000000000000000000000000000000400000000000000000000000000004000000000002000000000008000008000000000000000000000000000000000000000000100008000000000200000000000000000000000000000000000000080001000000000000000000000000000400000000000000180000000000000000000000100100000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000002000000000000000010000000000000000002000004000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000800900000000000000000000000000000000000000001000000000000000000000000002000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000008000000800000000000800000000000000000000000000000000000000800000000000000000000000000000000000000400200004000000000051000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000400080000000000000000000000000000080000000000000020010000000000000004000020000000000000000000000010000000000000000000040000000000000000000000000000000000000000002000000000000000000000000000800000000000000000000000000000004000000000000000000000000000000000000000001008000000000000000000000008000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000c020000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000400000000000000000000000080000100000000000000000000000001000000000200002000000000040000000000000000000000000000000000000004000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000100100000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000080000000000000000008000000400000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000200001000000000000400000004000020000000000000000040002000000000000000000000000000000000000000000008000000000000000000000000000000000020000000000002000400400040000000000000000000000000000000000000000000000000000000000000008000000000000000000001000000180000000810000000000000020000008000040000000000000000000000000000000000000000000000000000000000001000000040000000000000000000000000000000000000000000000000000000000000000000400000000000000000000008000000000000000000002000000042000000000000000000000000000000008000000000000000000100004000000040000000000000000000000000000000000000020000000100000000000000000000000000000000000000400000000800400000000014002200000000001000000000000000000040000000000000000000000000000000001000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000002000000000100000000000000000000000000000000000000400000000400000000000000000000000000000000000000000002000200000001000000800000000000100000000000080001000000000000000000000000000000000000000000000000000000000000000000000000000000000001008000000000000000000000100000000000000000000000000000000800000000040002000000000000000400000000000000100200000000000000400000020000000000020000002000000010000000000400000400000200000000000000c100000000001100000000000000000000040000000000000000000000000000000000000000000000000000020000000000100000000800000000000000000000000000000000000000000200000000010000000000008000000000000800000000000000000000400000000000000000000000000000000000000008000000000000000000000000000000000080000400000000000000000000010010010000000400000000000000000000000000000000000400800000000000000000000000000000000000000000000000000000000000000000000000000000001002000000000000080000000008000000000000000000000000000000000000000000000000000000004000000000000100000000000010000000000000100000000000000000000000000000100000000000000000000000000000000000000000000040000000000000000000220000000000000000000000000000000000000000000000000000000002000000000000000004000000000000000000000000000000000040000000000000020000000800000000200000000000400000000010000000000000000000000000000000001000000001000000000000000000000000000000000000000800000000000000000000020000000000000010000000000000000200000000000000000000000000000000000000000000000000000080000010000002000000000000000200000000040000000000000000000000000040000000000000400000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000040000000040000000000000000000000400000020000000000000000000000002000000000000000000000000000000000000001000200000000000040000002000000000000000000000000000000000000000000000000000000000000000000000008000040000000000000400200020800000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000080000000000000000000000000000000400000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000001000000000008000100000000000000000000000000000000000000000000400002000000000000000000000000000000100000000000000000000040000000000800000000000200000000008000000001000000000000000000000000000400000000000000000000000000000008000000000000000000000000004000000000000000100000000000000000000000000000100080004000000000000000040000004000000000800000000000000000010010000000000000000010000000000000000000000000000000000008000000008002000000002000000000000000000000000000000200000000000000001000000000000004000000000000800000000000000000000000000000000800000000000000000000000000000000010000000000000001000000000080000000000000404001000000000000000000000000000020000000000000020000000000000000000000100040000002800000000000000000000000020000000000000000000000000000008200000000000200000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000040000000000000000000000000000000000000000000000004000000000000000000000000000000000000080000000000000000000000000002000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000200000008000000000000000800000000200000000000000000004000000000080000000000000000000080000000000000000000000000000010010000000000000000000000000000020000000000000010000000000000000000000020000000000000000000000002000000000000000000000008000000000000400000800000000000081000000000000004000000001020800000000000008000000000000000000000000000100000000400000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000002002000000004000000000000000000000008000000000000000000000000000000000010000000000000000000000000000000000000000000001000000000000000000000000000000000800000000000000000000000000000000000000000000000000000040000000000000000020000000000000000000000000020000000000000000008000000000000000000000000008080000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000100800000000000000000000000020000000088000000000000000000000000000000000008000020008000000000004000000000100010000000000002000000000000000000000080000010000000000000000000000000000000000000041000000000000000000000000000000000000000000002000000004000000000000000000000000000000000000000000001000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000001080000000000000000000000000800000000000000000010000000000810000000080000000000000000000000000000000000000100010000800000040080080000000000010000000000040020000000081000000000000200000000000040000000000002000000000800000000000000800000000000000000000000000000240000000000000000000000000001000802100000000000100000000040000000000040000000000000100000000000000040000000000400001400000000000000000000000000000000000000000000000000000008000000000000004000008000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000004080000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000080000000000001000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000800000000000000040000000000000000000000000000001000000001000000001000000000000000000000000000000000000010000000000000000000000010000000000001000000000000000000000000020000000000000000000000010200000000000000000000000000000040000000000000000000000000000008000000000000010010000000000000000000000000000008000004800200000000000000000000000000000000000000000040000000000000000000000000000000001000000000000000000000000000008002400000000000000000000000100000000000000000002000000000200000000000000000000000000000000000000000000000002010000000000000000000000000000000000000000002000000000000000000400000000000000000000000000000800000000000000000000000000000000000000000040000000000000000000000000001000000000000040000000000000000000000000000000000000000000000000000000000000000000000020000040000000020000000000000000000000000000200000000000000000000000000000000000000080000000000000000000000000040000080000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400010000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000022008000200000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000004000000000000200000000000040000008000000000000020000000000000000008000000000000000000000000000000000000000004000000000000041000000000000000000000001000000000000000000000000000000000000000000000040000000000000000000000000000400000000000000000000000000000000800000000000000000000000000000000000000000000020000000000200000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000008000000000000000000000000000000000000000020010000000000000000000000000000000000000000010000000001000000000000000000000002000000000000000000000000000000000000002000000000000000000010000000000000000000021000000000000000000000000000000000040000400000004000000000008000000000000000000000000000000000000000000002200008000000008000080004001000000200000000000000000000000000000000000000004000000000000000000000000000000000000000000020000000000000008000400000000000000a280000000000000000000000000000002000000000010000000000000000000000000400020000000000000100000000000000000000000000000001000080000000000000000020000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000400000008000020000000000000000000040000010000000000000000000000000020000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000010000100000080000000000000000000000000000000002000000000000000000000000000000001000000000000200000000000000000000000000000000000000008000000000000000000000020000000000000000040000000000800001081008000008004000000000000000000000000000001000000010000000000000000202000000000000008000000000001000000000000000000000000000000000000000004000000000020002000000000010000000005000000000000000000000002000000000000000000000002000010000000000000000000000000000000000000000000000008000400000000000000000000000000000000000000000000000900000000000000000000024000000000000000000000000000000004100000200000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000010000000004008000010000000100110000000000000000000000000000400000000000001000000000000000000000010000000000000000000000000000000401020000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000008000000000000000008800008000800000000100000000000000000000000000000000000000000000000000000000080000000800000200000000000040000000000000004000000000000000000000000000000000000020000000000008000010000000000000000004000000000000000000000000000000001000000000000200000000000000000000000000000100000000000000000000000000000000000000000000080148000000000000000000000000000000000000000000000002000002000000000000000000080000000000000000000000000000001400200000000000000000000000000000400000000000000000000000000000000080000000000000000000000000000000002000000000002000000000000000000000000000000000000000000800000000000800000000000000200000000040000000010100000000000000000000000000000000000000000000002000100000080000000000000200000000040040000000000000000000008000010002000000000000000400000000000000000002000000000000000000000000000000000000000000000004000000000000000000000040000000000000000000000040000000000100400002000000000001000000000000000000000000020000000000000000000000000080004000008000000000000000400000000000000000080080004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002100000080000000000000000000000000000000000000000000110000000000000000000000000000000000000000400200000000000000008001000000000000000000000000000000020000000000000000000000000000000000000004000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000080000000000000000400000000000000000000000000000000000000000000000000000000000000040040000080000000000000000000000000000000000000000000000000000028000000000000000000004000080000000000000000000000000000000000000000004000000002000000000000040000000000000000000000000000000000080000000000000000400000000002000000000000000000000000000000000000000000000000000000000000010000000000000000080000000000020000000000000000000000000000000000000000000000000000000000182000000000000000000001000000000000000000020000000000000000000000000000000000000014000000000002000000000000000000000000000000000000000000000000040000000000000000000000000000040000000000000000000000000000000000000000400100000000000000000000000000100010000020000000000000010000000000000000000000000000000000000000000000000000000000000000000000040002000000000000000100000000000000000000001000000000800000080000000000000008000200000000800000000000000000000001002000000000000000800000000000004000000000000000000000000000000000000000000000000000000000002080000000000000000800000000000000000000000000000000000400000000000000000000100000000000000000000000004000000000000000004000000180000000400000000000000000000000000000100048000000000000000000000000000040000000000000000000000000000000000000000040000000004000000000000000000800008000200410000000040000000000000040000000000000000000000000000000000000000000000000000000000020000000000000000000000400000000000000000000000000000000000000000000004020009000000020000100000000000000000000000000040000000000000000000100000000000001000020000002000000000000000000000000000020000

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
  (List.range 7).map (fun j => if j=2 then rankPair (clip (row (unpack s) 2) a b) else (0,0))

private theorem rankInterval (a b : ℕ) (s : Saved) (j : ℕ) (hj : j ≤ 6) :
    row (unpack (cutInterval a b s)) j = if j=2 then clip (row (unpack s) 2) a b else empty := by
  simp only [cutInterval,row,unpack,List.getElem?_map,List.getElem?_range (show j < 7 by omega),
    Option.map_some,Option.getD_some]
  by_cases eq : j=2
  · subst j
    simp only [if_pos rfl]
    exact unpack_pair _
  · simp [eq,empty]

private theorem selectInterval (s : Saved) (ref : List ℕ) (a b : ℕ) (lo hi : List ℕ)
    (known : ∀ q, q ≤ ceiling → a ≤ q → q < b →
      (expanded (row (unpack s) 2)).testBit q = (lookup ref 2).testBit q) :
    Exact (R87SeedPartition.intervalSeed a b ref 2) lo hi (cutInterval a b s) := by
  intro k hk q cap lower upper
  rw [rankInterval _ _ _ _ hk,R87SeedPartition.intervalSeedAt _ _ _ _ _ hk]
  by_cases eq : k=2
  · subst k
    rw [if_pos rfl,if_pos rfl,clipExactWindow]
    exact R87SeedMask.clipped_seed_exact _ _ _ _ _ (known q cap)
  · simp [eq,empty,expanded]
private def checkpointSaved (s : Saved) (a b : ℕ) : Saved :=
  (List.range 7).map (fun j => if a ≤ j ∧ j < b then rankPair (row (unpack s) j) else (0,0))

private theorem checkpointSavedAt (s : Saved) (a b j : ℕ) (within : j ≤ 6) :
    row (unpack (checkpointSaved s a b)) j =
      if a ≤ j ∧ j < b then row (unpack s) j else empty := by
  simp only [checkpointSaved,row,unpack,List.getElem?_map,List.getElem?_range (show j<7 by omega),
    Option.map_some,Option.getD_some]
  by_cases inRange : a ≤ j ∧ j < b
  · simp only [if_pos inRange]
    exact unpack_pair _
  · simp [inRange,empty]

private theorem selectCheckpoint (s : Saved) (ref : List ℕ) (a b : ℕ) (lo hi : List ℕ)
    (known : ∀ k, k ≤ 6 → a ≤ k → k < b → ∀ q, q ≤ ceiling →
      limit lo k ≤ q → q < limit hi k →
      (expanded (row (unpack s) k)).testBit q = (lookup ref k).testBit q) :
    Exact (OMACheckpointPartition.rankWindow ref a b) lo hi (checkpointSaved s a b) := by
  intro k hk q cap lower upper
  rw [checkpointSavedAt _ _ _ _ hk,OMACheckpointPartition.rankWindow_at _ _ _ _ hk]
  by_cases inRange : a ≤ k ∧ k < b
  · simp only [if_pos inRange]
    exact known k hk inRange.1 inRange.2 q cap lower upper
  · simp [inRange,empty,expanded]
private def omitLo0 : List ℕ := [0,0,16738455,0,0,0,0]
private def omitHi0 : List ℕ := [33476769,33476830,33476840,0,0,0,0]

private theorem omitGood0 : Exact [1] omitLo0 omitHi0 seed := init _ _

private def omitGroup1 : List Step := [⟨10,[0,0,16738455,0,0,0,0],[33476660,33476779,33476840,0,0,0,0]⟩,⟨61,[0,0,16738455,0,0,0,0],[33476373,33476721,33476840,0,0,0,0]⟩,⟨119,[0,0,16738455,0,0,0,0],[33475949,33476492,33476840,0,0,0,0]⟩,⟨348,[0,0,16738455,0,0,0,0],[33475131,33476297,33476840,0,0,0,0]⟩,⟨543,[0,0,16738455,0,0,0,0],[33472727,33475674,33476840,0,0,0,0]⟩,⟨1166,[0,0,16738455,0,0,0,0],[33470045,33473893,33476840,0,0,0,0]⟩,⟨2947,[0,0,16738455,0,0,0,0],[33465183,33472992,33476840,0,0,0,0]⟩,⟨3848,[0,0,16738455,0,0,0,0],[33457257,33469031,33476840,0,0,0,0]⟩,⟨7809,[0,0,16738455,0,0,0,0],[33450821,33465066,33476840,0,0,0,0]⟩,⟨11774,[0,0,16738455,0,0,0,0],[33442263,33462595,33476840,0,0,0,0]⟩,⟨14245,[0,0,16738455,0,0,0,0],[33423631,33456508,33476840,0,0,0,0]⟩]
private def omitLo1 : List ℕ := [0,0,16738455,0,0,0,0]
private def omitHi1 : List ℕ := [33423631,33456508,33476840,0,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState1 : Saved := eval% run seed omitGroup1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge1 : run seed omitGroup1 = omitState1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood1 : Exact (referenceRun [1] [14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo1 omitHi1 omitState1 := by
  have fit : fits omitLo0 omitHi0 omitGroup1=true := by decide +kernel
  have checked := run_exact omitGroup1 [1] [] omitLo0 omitHi0 seed fit omitGood0
  rw [omitEdge1] at checked
  exact checked

private def omitGroup2 : List Step := [⟨20332,[0,0,16738455,0,0,0,0],[33393474,33443963,33476840,0,0,0,0]⟩,⟨32877,[0,0,16738455,0,0,0,0],[33368660,33426351,33476840,0,0,0,0]⟩,⟨50489,[0,0,16738455,0,0,0,0],[33335186,33419149,33476840,0,0,0,0]⟩,⟨57691,[0,0,16738455,0,0,0,0],[33286995,33392877,33476840,0,0,0,0]⟩,⟨83963,[0,0,16738455,0,0,0,0],[33252632,33370958,33476840,0,0,0,0]⟩,⟨105882,[0,0,16738455,0,0,0,0],[33196222,33358514,33476840,0,0,0,0]⟩,⟨118326,[0,0,16738455,0,0,0,0],[33116805,33314548,33476840,0,0,0,0]⟩,⟨162292,[0,0,16738455,0,0,0,0],[33017671,33279097,33476840,0,0,0,0]⟩,⟨197743,[0,0,16738455,0,0,0,0],[32846542,33215414,33476840,0,0,0,0]⟩,⟨261426,[0,0,16738455,0,0,0,0],[32674383,33107968,33476840,0,0,0,0]⟩,⟨368872,[0,0,16738455,0,0,0,0],[32574293,33043255,33476840,0,0,0,0]⟩,⟨433585,[0,0,16738455,0,0,0,0],[32461713,33007878,33476840,0,0,0,0]⟩]
private def omitLo2 : List ℕ := [0,0,16738455,0,0,0,0]
private def omitHi2 : List ℕ := [32461713,33007878,33476840,0,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState2 : Saved := eval% run omitState1 omitGroup2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge2 : run omitState1 omitGroup2 = omitState2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood2 : Exact (referenceRun [1] [433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo2 omitHi2 omitState2 := by
  have fit : fits omitLo1 omitHi1 omitGroup2=true := by decide +kernel
  have checked := run_exact omitGroup2 [1] [14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo1 omitHi1 omitState1 fit omitGood1
  rw [omitEdge2] at checked
  exact checked

private def omitGroup3 : List Step := [⟨468962,[0,0,16738455,0,0,0,0],[32342516,32930675,33476840,0,0,0,0]⟩,⟨546165,[0,0,16738455,0,0,0,0],[32209317,32888681,33476840,0,0,0,0]⟩,⟨588159,[0,0,16738455,0,0,0,0],[31713540,32797476,33476840,0,0,0,0]⟩,⟨679364,[0,0,16738455,0,0,0,0],[31165821,32392904,33476840,0,0,0,0]⟩,⟨1083936,[0,0,16738455,0,0,0,0],[30781943,32249757,33476840,0,0,0,0]⟩,⟨1227083,[0,0,16738455,0,0,0,0],[30453605,32009026,33476840,0,0,0,0]⟩,⟨1467814,[0,0,16738455,0,0,0,0],[29867734,31921419,33476840,0,0,0,0]⟩,⟨1555421,[0,0,16738455,0,0,0,0],[29256965,31423155,33476840,0,0,0,0]⟩,⟨2053685,[0,0,16738455,0,0,0,0],[28779095,31310650,33476840,0,0,0,0]⟩,⟨2166190,[0,0,16738455,0,0,0,0],[28003986,30945285,33476840,0,0,0,0]⟩,⟨2531555,[0,0,16738455,0,0,0,0],[27294723,30535541,33476840,0,0,0,0]⟩,⟨2941299,[0,0,16738455,0,0,0,0],[26503751,30236022,33476840,0,0,0,0]⟩]
private def omitLo3 : List ℕ := [0,0,16738455,0,0,0,0]
private def omitHi3 : List ℕ := [26503751,30236022,33476840,0,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState3 : Saved := eval% run omitState2 omitGroup3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge3 : run omitState2 omitGroup3 = omitState3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood3 : Exact (referenceRun [1] [2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo3 omitHi3 omitState3 := by
  have fit : fits omitLo2 omitHi2 omitGroup3=true := by decide +kernel
  have checked := run_exact omitGroup3 [1] [433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo2 omitHi2 omitState2 fit omitGood2
  rw [omitEdge3] at checked
  exact checked

private def omitGroup4 : List Step := [⟨3240818,[0,0,16738455,0,0,0,0],[25466962,29744569,33476840,0,0,0,0]⟩,⟨3732271,[0,0,16738455,0,0,0,0],[24727220,29199233,33476840,0,0,0,0]⟩,⟨4277607,[0,0,16738455,0,0,0,0],[23459563,29004827,33476840,0,0,0,0]⟩,⟨4472013,[0,0,16738455,0,0,0,0],[22150376,27931576,33476840,0,0,0,0]⟩,⟨5545264,[0,0,16738455,0,0,0,0],[21420063,27695640,33476840,0,0,0,0]⟩,⟨5781200,[0,0,16738455,0,0,0,0],[20666933,27201263,33476840,0,0,0,0]⟩,⟨6275577,[0,0,16738455,0,0,0,0],[18683679,26942510,33476840,0,0,0,0]⟩,⟨6534330,[0,0,16738455,0,0,0,0],[14913953,25218009,33476840,0,0,0,0]⟩,⟨8258831,[0,0,16738455,0,0,0,0],[12109293,23172784,33476840,0,0,0,0]⟩,⟨10304056,[0,0,16738455,0,0,0,0],[10954772,22413349,33476840,0,0,0,0]⟩,⟨11063491,[0,0,16738455,0,0,0,0],[9737865,22018263,33476840,0,0,0,0]⟩,⟨11458577,[0,0,16738455,0,0,0,0],[7601406,21196442,33476840,0,0,0,0]⟩]
private def omitLo4 : List ℕ := [0,0,16738455,0,0,0,0]
private def omitHi4 : List ℕ := [7601406,21196442,33476840,0,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState4 : Saved := eval% run omitState3 omitGroup4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge4 : run omitState3 omitGroup4 = omitState4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood4 : Exact (referenceRun [1] [11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo4 omitHi4 omitState4 := by
  have fit : fits omitLo3 omitHi3 omitGroup4=true := by decide +kernel
  have checked := run_exact omitGroup4 [1] [2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo3 omitHi3 omitState3 fit omitGood3
  rw [omitEdge4] at checked
  exact checked

private def omitGroup5 : List Step := [⟨12280398,[0,0,16738455,0,0,0,0],[5825960,19881804,33476840,0,0,0,0]⟩,⟨13595036,[0,0,16738455,0,0,0,0],[2882971,19420996,33476840,0,0,0,0]⟩,⟨14055844,[0,0,16738455,0,0,0,0],[0,16938815,33476840,0,0,0,0]⟩,⟨16538025,[0,0,16738455,0,0,0,0],[0,15299880,33476840,0,0,0,0]⟩,⟨18176960,[0,0,16738455,0,0,0,0],[0,13542046,33476840,0,0,0,0]⟩,⟨19934794,[0,0,16738455,0,0,0,0],[0,11659697,33476840,0,0,0,0]⟩,⟨21817143,[0,0,16738455,0,0,0,0],[0,11003588,33476840,0,0,0,0]⟩,⟨22473252,[0,0,16738455,0,0,0,0],[0,8946259,33476840,0,0,0,0]⟩,⟨24530581,[0,0,16738455,0,0,0,0],[0,7498342,33476840,0,0,0,0]⟩,⟨25978498,[0,0,16738455,0,0,0,0],[0,6750807,33476840,0,0,0,0]⟩,⟨26726033,[0,0,16738455,0,0,0,0],[0,2768295,33476840,0,0,0,0]⟩,⟨30708545,[0,0,16738455,0,0,0,0],[0,0,33476840,0,0,0,0]⟩]
private def omitLo5 : List ℕ := [0,0,16738455,0,0,0,0]
private def omitHi5 : List ℕ := [0,0,33476840,0,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState5 : Saved := eval% run omitState4 omitGroup5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge5 : run omitState4 omitGroup5 = omitState5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood5 : Exact (referenceRun [1] [30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo5 omitHi5 omitState5 := by
  have fit : fits omitLo4 omitHi4 omitGroup5=true := by decide +kernel
  have checked := run_exact omitGroup5 [1] [11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo4 omitHi4 omitState4 fit omitGood4
  rw [omitEdge5] at checked
  exact checked

private def omitGroup6 : List Step := [⟨37011975,[0,0,16738455,0,0,0,0],[0,0,33476840,0,0,0,0]⟩,⟨38978966,[0,0,16738455,0,0,0,0],[0,0,33476840,0,0,0,0]⟩,⟨39991354,[0,0,16738455,0,0,0,0],[0,0,33476840,0,0,0,0]⟩,⟨42075163,[0,0,16738455,0,0,0,0],[0,0,33476840,0,0,0,0]⟩,⟨50015053,[0,0,16738455,0,0,0,0],[0,0,33476840,0,0,0,0]⟩,⟨53741324,[0,0,16738455,0,0,0,0],[0,0,33476840,0,0,0,0]⟩,⟨60409697,[0,0,16738455,0,0,0,0],[0,0,33476840,0,0,0,0]⟩,⟨61814515,[0,0,16738455,0,0,0,0],[0,0,33476840,0,0,0,0]⟩,⟨64697512,[0,0,16738455,0,0,0,0],[0,0,33476840,0,0,0,0]⟩,⟨69209634,[0,0,16738455,0,0,0,0],[0,0,33476840,0,0,0,0]⟩]
private def omitLo6 : List ℕ := [0,0,16738455,0,0,0,0]
private def omitHi6 : List ℕ := [0,0,33476840,0,0,0,0]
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
  have checked := run_exact omitGroup6 [1] [30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo5 omitHi5 omitState5 fit omitGood5
  rw [omitEdge6] at checked
  exact checked
private def insertLo0 : List ℕ := [0,0,0,0,0,0,0]
private def insertHi0 : List ℕ := [68284840,154254577,234908238,310496266,0,0,0]

private def selectedState : Saved := cutInterval 16738455 33476840 omitState6
private def selectedRef : List ℕ :=
  R87SeedPartition.intervalSeed 16738455 33476840 (referenceRun [1] lowWeights) 2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood0 : Exact selectedRef insertLo0 insertHi0 selectedState := by
  apply selectInterval
  intro q cap lower upper
  have pinLo : limit omitLo6 2 = 16738455 := by decide
  have pinHi : limit omitHi6 2 = 33476840 := by decide
  exact omitGood6 2 (by decide) q cap (by simpa only [pinLo] using lower)
      (by simpa only [pinHi] using upper)

private def insertGroup1 : List Step := [⟨75588028,[0,0,0,0,0,0,0],[54215940,143872868,229842605,310496266,0,0,0]⟩,⟨80653661,[0,0,0,0,0,0,0],[39461080,134869601,224526529,310496266,0,0,0]⟩,⟨85969737,[0,0,0,0,0,0,0],[21928330,125430817,220839338,310496266,0,0,0]⟩,⟨89656928,[0,0,0,0,0,0,0],[3847918,111585258,215087745,310496266,0,0,0]⟩,⟨95408521,[0,0,0,0,0,0,0],[0,99256439,206993779,310496266,0,0,0]⟩,⟨103502487,[0,0,0,0,0,0,0],[0,86163372,202758926,310496266,0,0,0]⟩,⟨107737340,[0,0,0,0,0,0,0],[0,65477109,193900712,310496266,0,0,0]⟩,⟨116595554,[0,0,0,0,0,0,0],[0,51179446,182072663,310496266,0,0,0]⟩,⟨128423603,[0,0,0,0,0,0,0],[0,0,179603049,310496266,0,0,0]⟩,⟨130893217,[0,0,0,0,0,0,0],[0,0,0,310496266,0,0,0]⟩]
private def insertLo1 : List ℕ := [0,0,0,0,0,0,0]
private def insertHi1 : List ℕ := [0,0,0,310496266,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState1 : Saved := eval% run selectedState insertGroup1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertEdge1 : run selectedState insertGroup1 = insertState1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood1 : Exact (referenceRun selectedRef [130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028]) insertLo1 insertHi1 insertState1 := by
  have fit : fits insertLo0 insertHi0 insertGroup1=true := by decide +kernel
  have checked := run_exact insertGroup1 selectedRef [] insertLo0 insertHi0 selectedState fit insertGood0
  rw [insertEdge1] at checked
  exact checked
private def finishLo0 : List ℕ := [0,0,0,0,0,24835158,754974720]
private def finishHi0 : List ℕ := [0,0,150022641,310496266,465252032,611719220,755499008]

private def checkpointState : Saved := checkpointSaved insertState1 3 4
private def checkpointRef : List ℕ :=
  OMACheckpointPartition.rankWindow (referenceRun selectedRef [130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028]) 3 4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishGood0 : Exact checkpointRef finishLo0 finishHi0 checkpointState := by
  apply selectCheckpoint
  intro k hk ka kb q cap lower upper
  have sameLo : limit insertLo1 k = limit finishLo0 k := by
    have cases : k = 3 := by omega
    rcases cases with rfl <;> decide
  have sameHi : limit insertHi1 k = limit finishHi0 k := by
    have cases : k = 3 := by omega
    rcases cases with rfl <;> decide
  exact insertGood1 k hk q cap (by simpa only [sameLo] using lower) (by simpa only [sameHi] using upper)

private def finishGroup1 : List Step := [⟨143779788,[0,0,0,0,0,24835158,754974720],[0,0,124456749,293802429,454276054,609031820,755499008]⟩,⟨146467188,[0,0,0,0,0,24835158,754974720],[0,0,89182667,270923937,440269617,600743242,755499008]⟩,⟨154755766,[0,0,0,0,0,24835158,754974720],[0,0,55750202,243938433,425679703,595025383,755499008]⟩,⟨160473625,[0,0,0,0,0,24835158,754974720],[0,0,24748543,216223827,404412058,586153328,755499008]⟩,⟨169345680,[0,0,0,0,0,24835158,754974720],[0,0,0,194094223,385569507,573757738,755499008]⟩,⟨181741270,[0,0,0,0,0,24835158,754974720],[0,0,0,177657110,375835493,567310777,755499008]⟩]
private def finishLo1 : List ℕ := [0,0,0,0,0,24835158,754974720]
private def finishHi1 : List ℕ := [0,0,0,177657110,375835493,567310777,755499008]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState1R0 : ℕ × ℕ := eval% rankPair (rankAfter checkpointState finishGroup1.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState1C0 : rankPair (rankAfter checkpointState finishGroup1.reverse 0) = finishState1R0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState1R1 : ℕ × ℕ := eval% rankPair (rankAfter checkpointState finishGroup1.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState1C1 : rankPair (rankAfter checkpointState finishGroup1.reverse 1) = finishState1R1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState1R2 : ℕ × ℕ := eval% rankPair (rankAfter checkpointState finishGroup1.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState1C2 : rankPair (rankAfter checkpointState finishGroup1.reverse 2) = finishState1R2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState1R3 : ℕ × ℕ := eval% rankPair (rankAfter checkpointState finishGroup1.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState1C3 : rankPair (rankAfter checkpointState finishGroup1.reverse 3) = finishState1R3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState1R4 : ℕ × ℕ := eval% rankPair (rankAfter checkpointState finishGroup1.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState1C4 : rankPair (rankAfter checkpointState finishGroup1.reverse 4) = finishState1R4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState1R5 : ℕ × ℕ := eval% rankPair (rankAfter checkpointState finishGroup1.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState1C5 : rankPair (rankAfter checkpointState finishGroup1.reverse 5) = finishState1R5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState1R6 : ℕ × ℕ := eval% rankPair (rankAfter checkpointState finishGroup1.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState1C6 : rankPair (rankAfter checkpointState finishGroup1.reverse 6) = finishState1R6 := by decide +kernel
private def finishState1 : Saved := [finishState1R0,finishState1R1,finishState1R2,finishState1R3,finishState1R4,finishState1R5,finishState1R6]
private theorem finishEdge1 (k : ℕ) (h : k ≤ 6) :
  row (unpack finishState1) k = row (unpack (run checkpointState finishGroup1)) k := by
  have point : row (unpack finishState1) k = rankAfter checkpointState finishGroup1.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨finishState1R0.1,finishState1R0.2⟩ : Window) = rankAfter checkpointState finishGroup1.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState1C0.symm).trans (unpack_pair _)
    · change (⟨finishState1R1.1,finishState1R1.2⟩ : Window) = rankAfter checkpointState finishGroup1.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState1C1.symm).trans (unpack_pair _)
    · change (⟨finishState1R2.1,finishState1R2.2⟩ : Window) = rankAfter checkpointState finishGroup1.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState1C2.symm).trans (unpack_pair _)
    · change (⟨finishState1R3.1,finishState1R3.2⟩ : Window) = rankAfter checkpointState finishGroup1.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState1C3.symm).trans (unpack_pair _)
    · change (⟨finishState1R4.1,finishState1R4.2⟩ : Window) = rankAfter checkpointState finishGroup1.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState1C4.symm).trans (unpack_pair _)
    · change (⟨finishState1R5.1,finishState1R5.2⟩ : Window) = rankAfter checkpointState finishGroup1.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState1C5.symm).trans (unpack_pair _)
    · change (⟨finishState1R6.1,finishState1R6.2⟩ : Window) = rankAfter checkpointState finishGroup1.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState1C6.symm).trans (unpack_pair _)
  exact point.trans (rank_match checkpointState finishGroup1 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishGood1 : Exact (referenceRun checkpointRef [181741270,169345680,160473625,154755766,146467188,143779788]) finishLo1 finishHi1 finishState1 := by
  have fit : fits finishLo0 finishHi0 finishGroup1=true := by decide +kernel
  have checked := run_exact finishGroup1 checkpointRef [] finishLo0 finishHi0 checkpointState fit finishGood0
  exact transfer_rows (finishEdge1) checked

private def finishGroup2 : List Step := [⟨188188231,[0,0,0,0,0,24835158,754974720],[0,0,0,146498789,365845341,564023724,755499008]⟩,⟨191475284,[0,0,0,0,0,24835158,754974720],[0,0,0,103602679,337974073,557320625,755499008]⟩,⟨198178383,[0,0,0,0,0,24835158,754974720],[0,0,0,59614193,301781062,536152456,755499008]⟩,⟨219346552,[0,0,0,0,0,24835158,754974720],[0,0,0,20621170,278960745,521127614,755499008]⟩,⟨234371394,[0,0,0,0,0,24835158,754974720],[0,0,0,0,254992564,513332139,755499008]⟩,⟨242166869,[0,0,0,0,0,24835158,754974720],[0,0,0,0,230436291,497159433,755499008]⟩]
private def finishLo2 : List ℕ := [0,0,0,0,0,24835158,754974720]
private def finishHi2 : List ℕ := [0,0,0,0,230436291,497159433,755499008]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState2R0 : ℕ × ℕ := eval% rankPair (rankAfter finishState1 finishGroup2.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState2C0 : rankPair (rankAfter finishState1 finishGroup2.reverse 0) = finishState2R0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState2R1 : ℕ × ℕ := eval% rankPair (rankAfter finishState1 finishGroup2.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState2C1 : rankPair (rankAfter finishState1 finishGroup2.reverse 1) = finishState2R1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState2R2 : ℕ × ℕ := eval% rankPair (rankAfter finishState1 finishGroup2.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState2C2 : rankPair (rankAfter finishState1 finishGroup2.reverse 2) = finishState2R2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState2R3 : ℕ × ℕ := eval% rankPair (rankAfter finishState1 finishGroup2.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState2C3 : rankPair (rankAfter finishState1 finishGroup2.reverse 3) = finishState2R3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState2R4 : ℕ × ℕ := eval% rankPair (rankAfter finishState1 finishGroup2.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState2C4 : rankPair (rankAfter finishState1 finishGroup2.reverse 4) = finishState2R4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState2R5 : ℕ × ℕ := eval% rankPair (rankAfter finishState1 finishGroup2.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState2C5 : rankPair (rankAfter finishState1 finishGroup2.reverse 5) = finishState2R5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState2R6 : ℕ × ℕ := eval% rankPair (rankAfter finishState1 finishGroup2.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState2C6 : rankPair (rankAfter finishState1 finishGroup2.reverse 6) = finishState2R6 := by decide +kernel
private def finishState2 : Saved := [finishState2R0,finishState2R1,finishState2R2,finishState2R3,finishState2R4,finishState2R5,finishState2R6]
private theorem finishEdge2 (k : ℕ) (h : k ≤ 6) :
  row (unpack finishState2) k = row (unpack (run finishState1 finishGroup2)) k := by
  have point : row (unpack finishState2) k = rankAfter finishState1 finishGroup2.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨finishState2R0.1,finishState2R0.2⟩ : Window) = rankAfter finishState1 finishGroup2.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState2C0.symm).trans (unpack_pair _)
    · change (⟨finishState2R1.1,finishState2R1.2⟩ : Window) = rankAfter finishState1 finishGroup2.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState2C1.symm).trans (unpack_pair _)
    · change (⟨finishState2R2.1,finishState2R2.2⟩ : Window) = rankAfter finishState1 finishGroup2.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState2C2.symm).trans (unpack_pair _)
    · change (⟨finishState2R3.1,finishState2R3.2⟩ : Window) = rankAfter finishState1 finishGroup2.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState2C3.symm).trans (unpack_pair _)
    · change (⟨finishState2R4.1,finishState2R4.2⟩ : Window) = rankAfter finishState1 finishGroup2.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState2C4.symm).trans (unpack_pair _)
    · change (⟨finishState2R5.1,finishState2R5.2⟩ : Window) = rankAfter finishState1 finishGroup2.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState2C5.symm).trans (unpack_pair _)
    · change (⟨finishState2R6.1,finishState2R6.2⟩ : Window) = rankAfter finishState1 finishGroup2.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState2C6.symm).trans (unpack_pair _)
  exact point.trans (rank_match finishState1 finishGroup2 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishGood2 : Exact (referenceRun checkpointRef [242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788]) finishLo2 finishHi2 finishState2 := by
  have fit : fits finishLo1 finishHi1 finishGroup2=true := by decide +kernel
  have checked := run_exact finishGroup2 checkpointRef [181741270,169345680,160473625,154755766,146467188,143779788] finishLo1 finishHi1 finishState1 fit finishGood1
  exact transfer_rows (finishEdge2) checked

private def finishGroup3 : List Step := [⟨258339575,[0,0,0,0,0,24835158,754974720],[0,0,0,0,209096847,488775866,755499008]⟩,⟨266723142,[0,0,0,0,0,24835158,754974720],[0,0,0,0,168819087,475819989,755499008]⟩,⟨279679019,[0,0,0,0,0,24835158,754974720],[0,0,0,0,136755965,448498106,755499008]⟩,⟨307000902,[0,0,0,0,0,24835158,754974720],[0,0,0,0,86831168,443756867,755499008]⟩,⟨311742141,[0,0,0,0,0,24835158,754974720],[0,0,0,0,25548202,398573309,755499008]⟩,⟨356925699,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,382473901,755499008]⟩]
private def finishLo3 : List ℕ := [0,0,0,0,0,24835158,754974720]
private def finishHi3 : List ℕ := [0,0,0,0,0,382473901,755499008]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState3 : Saved := eval% run finishState2 finishGroup3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishEdge3 : run finishState2 finishGroup3 = finishState3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishGood3 : Exact (referenceRun checkpointRef [356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788]) finishLo3 finishHi3 finishState3 := by
  have fit : fits finishLo2 finishHi2 finishGroup3=true := by decide +kernel
  have checked := run_exact finishGroup3 checkpointRef [242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788] finishLo2 finishHi2 finishState2 fit finishGood2
  rw [finishEdge3] at checked
  exact checked

private def finishGroup4 : List Step := [⟨373025107,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,354438833,755499008]⟩,⟨401060175,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,336876729,755499008]⟩,⟨418622279,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,318744070,755499008]⟩,⟨436754938,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,312570951,755499008]⟩,⟨442928057,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,293658512,755499008]⟩,⟨461840496,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,260799859,755499008]⟩,⟨494699149,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,240261428,755499008]⟩]
private def finishLo4 : List ℕ := [0,0,0,0,0,24835158,754974720]
private def finishHi4 : List ℕ := [0,0,0,0,0,240261428,755499008]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState4 : Saved := eval% run finishState3 finishGroup4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishEdge4 : run finishState3 finishGroup4 = finishState4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishGood4 : Exact (referenceRun checkpointRef [494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788]) finishLo4 finishHi4 finishState4 := by
  have fit : fits finishLo3 finishHi3 finishGroup4=true := by decide +kernel
  have checked := run_exact finishGroup4 checkpointRef [356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788] finishLo3 finishHi3 finishState3 fit finishGood3
  rw [finishEdge4] at checked
  exact checked

private def finishGroup5 : List Step := [⟨515237580,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,219090018,755499008]⟩,⟨536408990,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,211889998,755499008]⟩,⟨543609010,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,189854568,755499008]⟩,⟨565644440,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,167155919,755499008]⟩,⟨588343089,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,151648530,755499008]⟩,⟨603850478,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,143780875,755499008]⟩,⟨611718133,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,94948250,755499008]⟩,⟨660550758,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,52069024,755499008]⟩,⟨703429984,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,43248693,755499008]⟩,⟨712250315,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,25359446,755499008]⟩,⟨730139562,[0,0,0,0,0,0,754974720],[0,0,0,0,0,0,755499008]⟩,⟨757602647,[0,0,0,0,0,0,754974720],[0,0,0,0,0,0,755499008]⟩]
private def finishLo5 : List ℕ := [0,0,0,0,0,0,754974720]
private def finishHi5 : List ℕ := [0,0,0,0,0,0,755499008]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState5 : Saved := eval% run finishState4 finishGroup5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishEdge5 : run finishState4 finishGroup5 = finishState5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishGood5 : Exact (referenceRun checkpointRef [757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788]) finishLo5 finishHi5 finishState5 := by
  have fit : fits finishLo4 finishHi4 finishGroup5=true := by decide +kernel
  have checked := run_exact finishGroup5 checkpointRef [494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788] finishLo4 finishHi4 finishState4 fit finishGood4
  rw [finishEdge5] at checked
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
private def checkpointBranch (a b cap rank split first last : ℕ)
    (lo hi : List ℕ) (q : ℕ) : Bool :=
  let seed := R87SeedPartition.intervalSeed a b (R87RankSplit.ref cap [1] lo) rank
  let previous := R87RankSplit.ref cap seed (hi.drop split)
  (FourthQuotientCount.lookup
    (R87RankSplit.ref cap (OMACheckpointPartition.rankWindow previous first last) (hi.take split)) 6).testBit q

private theorem checkpointFull (a b cap rank split : ℕ) (lo hi : List ℕ) (q : ℕ) :
    checkpointBranch a b cap rank split 0 7 lo hi q =
      R87SeedPartition.intervalBranch a b cap rank lo hi q := by
  unfold checkpointBranch R87SeedPartition.intervalBranch
  dsimp only
  rw [OMACheckpointPartition.checkpointAll _ _ _ _ _ _ (by decide), List.take_append_drop]

private theorem checkpointRange (a b cap rank split x y z : ℕ) (lo hi : List ℕ) (q : ℕ)
    (xy : x ≤ y) (yz : y ≤ z) (inside : q ≤ cap) :
    checkpointBranch a b cap rank split x z lo hi q =
      (checkpointBranch a b cap rank split x y lo hi q ||
       checkpointBranch a b cap rank split y z lo hi q) := by
  unfold checkpointBranch
  dsimp only
  exact OMACheckpointPartition.checkpointSplit _ _ _ _ _ _ _ _ xy yz (by decide) inside

private theorem checkpointCanonical (a b cap rank split first last : ℕ)
    (lo hi : List ℕ) (q : ℕ) :
    checkpointBranch a b cap rank split first last lo hi q =
      ((let step := fun (w : ℕ) (rows : List ℕ) => (List.range 7).map fun r =>
      @Nat.casesOn (fun _ => ℕ) r (rows[0]?.getD 0) (fun j =>
        let x := rows[j]?.getD 0
        let y := rows[j+1]?.getD 0
        if w ≤ cap then y ||| ((if x.log2 ≤ cap-w then x else x % (1 <<< (cap-w+1))) <<< w) else y)
    let x := ((lo : List ℕ).foldr step [1])[rank]?.getD 0
    let part := (((x >>> a) &&& (2^(b-a)-1)) <<< a)
    let seed := (List.range 7).map (fun j => if j = rank then part else 0)
    let words : List ℕ := hi
    let earlier := (words.drop split).foldr step seed
    let chosen := (List.range 7).map (fun j =>
      if first ≤ j ∧ j < last then earlier[j]?.getD 0 else 0)
    ((words.take split).foldr step chosen)[6]?.getD 0).testBit (q)) := by
  unfold checkpointBranch
  simp only [ref_fold]
  all_goals rfl

private def terminal : Window := row (unpack finishState5) 6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem mask_exact :
    FourthExchange.GlobalLow.slice terminal.bits terminal.offset 754974720 524288 = modelMask := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem result (i : ℕ) (inside : i<524288) :
    modelMask.testBit i = checkpointBranch 16738455 33476840 755499007 2 37 3 4 lowWeights highWeights (754974720+i) := by
  apply bitViaTerminalSlice terminal modelMask 754974720 524288 i _ inside mask_exact
  have clipped := finishGood5 6 (by decide) (754974720+i)
    (by change 754974720+i ≤ 755499007; omega)
    (by change 754974720 ≤ 754974720+i; omega) (by change 754974720+i < 755499008; omega)
  change (expanded terminal).testBit (754974720+i) = _ at clipped
  have dropOrder : highWeights.drop 37 = [130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028] := by decide
  have takeOrder : highWeights.take 37 = [757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788] := by decide
  simpa only [checkpointRef,selectedRef,checkpointBranch,dropOrder,takeOrder,
    shared_reference,lowWeights] using clipped

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem canonicalResult (lo hi : List ℕ) (loFixed : lo = [69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) (hiFixed : hi = [757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028])
    (i : ℕ) (inside : i<524288) :
    modelMask.testBit i =
      ((let step := fun (w : ℕ) (rows : List ℕ) => (List.range 7).map fun r =>
      @Nat.casesOn (fun _ => ℕ) r (rows[0]?.getD 0) (fun j =>
        let x := rows[j]?.getD 0
        let y := rows[j+1]?.getD 0
        if w ≤ 755499007 then y ||| ((if x.log2 ≤ 755499007-w then x else x % (1 <<< (755499007-w+1))) <<< w) else y)
    let x := ((lo : List ℕ).foldr step [1])[2]?.getD 0
    let part := (((x >>> 16738455) &&& (2^(33476840-16738455)-1)) <<< 16738455)
    let seed := (List.range 7).map (fun j => if j = 2 then part else 0)
    let words : List ℕ := hi
    let earlier := (words.drop 37).foldr step seed
    let chosen := (List.range 7).map (fun j =>
      if 3 ≤ j ∧ j < 4 then earlier[j]?.getD 0 else 0)
    ((words.take 37).foldr step chosen)[6]?.getD 0).testBit (754974720+i)) := by
  have loEq : lo = lowWeights := loFixed.trans rfl
  have hiEq : hi = highWeights := hiFixed.trans rfl
  have bits := congrArg₂ (fun lo hi => checkpointBranch 16738455 33476840 755499007 2 37 3 4 lo hi (754974720+i)) loEq hiEq
  exact (result i inside).trans (bits.symm.trans
    (checkpointCanonical 16738455 33476840 755499007 2 37 3 4 lo hi (754974720+i)))

end HighBand
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro lo hi loFixed hiFixed i inside
  exact HighBand.canonicalResult lo hi loFixed hiFixed i inside
