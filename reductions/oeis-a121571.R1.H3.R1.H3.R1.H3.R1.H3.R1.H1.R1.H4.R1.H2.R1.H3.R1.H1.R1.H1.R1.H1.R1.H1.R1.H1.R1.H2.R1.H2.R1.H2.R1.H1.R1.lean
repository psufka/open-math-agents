import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic
import Mathlib.Data.Nat.Bitwise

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

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
private def oldMask : ℕ := 0xced5615b54ffab7a38b9f59991464b0228936c471e20ea384789f08cf0ed2c57ae7cdb73c994fc4b4117cf6ca1827d1c693beddea4c52ee846d746c607554854c4e8a4769391d1ec4c8f7af223a9aa59f715682d447fa47d1962ccf9658871068d274653405bd6105019b0913adf0e70620782017846b149af971f33e43e209b2b8e468b1cdbace5be441edf3991b912ff3c041ea41d4b36e6d30cf2b7d05430e48bb6f591e20f0ea706d9427f8378b7d8639b9345fa36e4b96768bed6dc173bcb257d2b81361bf315a72dc39624699324cf7a6789acac58b32bb2c8193f35ae9a708fd2e74eb00282c08cc9a279820547cc728150e5a436ce14c32e588744a3e6492b965ec4162ab1ddaca46af9eac0924fd7dc59ebd4edf785969858dc67bced9124ce08f58b613688c30e80e688c9c648eaa6697a21ccbee47c1ad65c377a3710698382ad8372759dd9a6e904afda1cd266508338c7dc3eceb3230220560faeb4d1d48ec7392fc8529d216243b8cb2842dc70e1fd6321751d0995d16f6dc3485bb3cc83d27810546583e38e6546ab12cabb6288b988c08f92e63a327c716183397edde8a4c91485fa2b8f920ef63ed6055c62984704b30278de4ffbf3e18fa0e287c135b4b624e3f45abf4e40f57f3e1023b962e3298a349d3ff41bb414977bdca467f979c3786117d078e7048ed53db904fd30a9a3c8188f3ceafa5a012a7f02a559a7f332e9da3c753cde057347beeb1a8de10f75fd3d44ff420a3ee149cba6e4127d97a474ceb266605f87d98edc465692850e64b6b5955a0a16a25d0307b9117cc105560eb265533d8b401798dbb3b19328335661881c5f00f6c690619f7da66fd33c7f49139377a210318d5c8f7af9030de9e7020c48db67db7ee14331a94cce2847ebb9299564a3b823ed736aae034fb9d2f9cea8f199538c8ca5b861ecdd027701e70beb3eef907dc4993aa8b1f629906a53966887f4b388f0cffb6758b78a18e07d3f1b4ad236007be3c89f42c131c450b15a5602a6570c40d4780788f5ca382e5e803d4542494363ac883f8ddcf93e1bc03916be0b457cb4946702e4df50cbe325276b99885ca7f20020f11c76f9748fee16d430637619f6aea26c86e4ec8d93658cb5e757d06c5903edf1a8a914b6ca59aa58f0080b4b08d19e5cb7beec946ec77c24ec91244cae2c56e414c944e49504bf09b02ca96321f1efe3063bf94220984ca53c54de06aaa4964b1a9798df0970c68ad9114544217d90834525f133d924418179bc2c2ed45ca3b1112fc7cc48cf4a2df45cce13e198de0ccceb84108b6ecad4f3b271e2fda58455063c427e3bde2d0a241df26b575974a4387c3b677bdb4c8cbf2ee39b6113adf59a93f718d7669f6eb8adf226d473883cce3d2bc66da64cdfe622ff7f88435ef91c430770665b96102bca7ce675b39575f194476252ee12facff2639bcb8d2d8d16cfbb5689b7ac13d6b8d8ce4c930f4d8006a25a2ac8d15c486ecc6e241f478fb98bba4c7ba48d27e6fe12dc41b8bfef3cc9876d033f40f41b65105129bde2c93a2b4dbc09de145ae3d6de8987de035679bb1e7dd9e34c1f478cb32e8bd9fa9b14209768b94bf0abbaf699b28bf7631e419a88f4c710950b10bf7c5c36b33a54db069d19a070678a2d8bbc2c04dfee7366cd1901396b74fd83134a94378b61e0fe42463b7ba8af22519674802311e2508582b2aaccc444f88a67ca34ec2362349d9e4c720e5484b243907f45340abb640373911b1b3668137992b4c886729451e0ee82e58833bb755a7c6a226bb3ef55abc650df8fb84637f617dc5bb61d57e8cebeecfcfab6318fbc6f3a496067614a0c605230c858c66a77c091050c7564b1683f8d8ee6923b8d00bfcfe13f4999dcebfd34eb91363ed75cde9b8ccfa4edd324b52cf0c61235b3a84d3ff6274e39d2cb8f23e42beef1e4c432b5bae8c8cc42092b3bed22fc4112e155b00615d3db80feafc232fd3d4eed25af22eb0ecb61ef6384abc1743cc379d7b8bfc23ce4599118c372315121e9b77aeed6b09a411474605f9bbe60fa1435893ae51225f02b7019ff90d2374a6fad66bae0e3b5375dadf292e26fb3aeaee736e95544e52e7e108dc5d1a09a2b6c588a064f0175320866ada30ecb00b0a36635d5b0ae9c63f10bbb8cd2a24831bd1319eb6183c51f94cda478ad90809def8c645349d1b5eceeb2610b443c76870ca39ae29e342b33cd1030442c260d32ffe6eb2d61835cc87bf8c84f7f5d169d326130a8d854441459eccd76bfd791c29e79a526050dda94948a8b6423b4d2aa463bd2ec5ce57470e1439d94701f9696381480f029c5d6a8e2e603d61c804bf4ed423d8961e855e13c914acd4b688d013c8c99c398650bb889ac1d1016b1b4bc1f0ccb2104add21763521440806ce37033191cec1a4f7d392e9d2755319d58c026f17e2a0d2d510f377739a12e99412de8ac21df60071391983a447502ef049cfaa26a389ab7fd006e371714d90f24816a729399612f8826dbc1060c634b192b8d941da6085741c007136448b2241985e4542abaa006514d33e7b1af99b02fbbc49c5bd7644fbf5fa1fa1eb9384e33eedbe3a298ddd93ba665bb6084ac569d352f0d5229b30d4e051ae5d66459b896c0fc6de6db1cd85943b482b09f21a73cbdd93a9479839f7241cd472dd1bdb48ba837da6cbb0dbd463d4b683b2d79c252e6399ebda53718f7b9cc8c7e0b271598faa4fa4374ad74cf02caea83ecf560499f36fd9eb259b7e5f974995b0f35e97ab1ff27d632095facfffaa3a0162d6c7f8e514b60409e849c8d8dd25263b28e299746145677c0283e1d361cd9a3b437b47d2e3d9189f6078a6308584b0d6e25fe888f1af040c72386f888fcf8381d5598823667093c7fc2629620af75f6ee405c01c2cfa624034db147db8604af335ab8e7aefe2e29a61e5ff86e9f1fa64ba42e2393bce526766258501c00c916fd1df9f660d04801465ae03f4de211613a4632b08ffddfe6633658059cab8e06651b1a983a7a3b0c9ccdaf6ca02171f040d6fe625038e49023eff000d6db50edbf55b6d8b14d4d349520ccabff10a7de15910cf05a65d42c27e882047a515e8ca222811a9996e655b4a61d24440073c9cb9c86492a7fb5205c364f094b4b020c3436d0e3ef7b0f13746838d6846a49591e9d5b6bd19c5444c7a1f037cf9c0f0ede8425abbc55dce79beb2d499142885a599486400aea31f823f75ceef7960038d24e15c639133af9503acfb2794fb66d08535cd356584620b884f0c83b209b9c9a49117af3883d4bea1b7d3666b46f502287b0cbc68e0671caf54514b0e080d0f6a1c6e9668c4b6a6d5b32c9b256fec8610878531c6b9c11cfff4ac2ef81751db86d589ae671630081af3ee57c285c2c7059c74ee1ef6c92a6f58e6ca709cc0a18c735051cb70cc042cee3ce5242541b8c24683a46d039613d7a79fe12fdfd68bf7502e5192d08f67f94ab06455fa6c86c6e3eb59a39aad937c5f90fc8240fec81bc46a6581f79eb1c1b84f3e050d59eeebe2f853a10e12711be13ccf9b56b1185f898f856d7686fb8753e4de663536ce282111ba5f6855a8233a21b1bf48490d495d6749d34f081755dca75c76a159057063b53601a18834e5f95bc301226a5adf15135845a0a364d256f83ef03861a2a6107db5fc7f9f81470ab75aca9c8c9d43681c2ac89e2385eea59a45d61d221942581ba9241b3e5bc25a1435da4040e20dd63cd8a3e44e0d7b1b9ccaf0ba7b1946a5ab1432a9b25de04ccd7bc8f9c80e7af735d90eb777e306f9f2b8b04b6311ae505bced50aa1b04588f6e5e83e46dcb7a43b922c4bd8eb5b2988af65b4ba75511f7c176b14f090652c3f737a7ee8b6661cf746190c5e07fa325331f9f07440335e4ba3061f860b5fb6242a62641f4e8fc473dc179619227503fcc7e6c8cf132085f6980a562f43c38d8c0df2da34b42e86de2fcc9a074efaa6259ba481846cf719b008f86150f368524e2dc782613745ecd14b251778dbc8fd35843203ee2f37734fa41145d7173878cd886c60a2fd310b40d79a4eb9f1dc1e635711fc79c96c19c6b3cdd86dd8779399cf0c5f16699113d8c7e06439187dd0c5b4c16d94e420de3c5bd57885a29799589aee337e2b1e23fd60af86d48084c83e237613813c82ee0b2a8682da72d97761b6e90478732ae10cd9522661c91ed9f4ac8e808344b75be16833f43c83ac8fd43d828c17807b1b567db6a8ba38a76cc32e62f78bc3b5a4f744e93669622772e5b7730e2ddda30499e95c92646054b4e87d758639118d78feaae60b55a241db8f200b6e9d25dfd4534669045e129134abc7dfe46ef990498c214d1b121dcdef23eb3e35b7216c974134dfca0cc57832a02d96d4c5cf19cdc142e16018d571bde8eeba9322896cec0895b49801de1725f90b388e44fce39746ce4934a1fbcd91a6fde3605c971ef0a33c9a35508e02628aa2cd6a290d15bab08c65893a98cc5b0849d646da0fbc5ce4648dccc826ac60b37899744685286a0a10840a312d1744953aef6941c2800f458aaeb818322c89df9fb0d005e387e9eb68dc2ec3bc30495c37d932e03a5c1e1bbf851b5dbcde47475b83c71545867a4e93d444c94a293210dd20f95a157c2f7246e36a7f1b9e646b70913ae29f3977bea31893e7013c1ba4d284cb19259d4af414e19ce129e9821c8abe00cc89e6ed3495a5df0711d7ecdd0c809d266d2bb28eb2625ad18ecdfd47c232f3431ccd4e5658393c28edf472913c0d06fda3789d88fdebe66b3dc1cd1b4e4df3110c824f290a6824df4cfe930cbbaa78f417e11b16fc877c90624fa9d80d41df60d21e4b62b8ff1bb9dc26f05e8ff0c80a681be0f3ce14196a759b798c02d1125357498034cd50106f9eaa1ca30418620f1bd638db8094e06c6f30e4d55a6b10b377f28c9efb216d9e05ede032fd54ae5e2242320899df1860c97c53a30e832627897028d167e535b2c27dfdd6144d9e07848f61255f02398692dda482a9902b1d133f84ff2553c6599b02f51510ec39f20e30ce9186403d6a095366019299dc4736503bdef905c171ad606dee7a3bb77b997d00a2d0c9204cb8d867d0ba10c8685518b1a6296404370fc75a81400dc29561c056698e31c75b842fd177fdf91eef99f569b168dd684ad2eec801b38f6648308cef21a00e4f1c8e4a6d2f6a7b8dcb33f10e6ac67ef4dc70f7dfc30e1a1e3ad394fc82364ef1d12f17c559e3591b46c47d1704d229d10ee47019f200202deb4166b31c7ba922687bdd9efa1f793b5df168594f19a99cf2c3aaa60547cb4b82110db66cc6f645d271dab82c1d356898e506490265323eb85e3c7733368f1b42214400f3906647f5ad9a19ceb906d8333d8387afa6c23057e8a516b5fb381cc9527f088177f1f4468a78ef866ee3145ac07b87f0af41860f5dd4e2e40b21ff983901737c40600cd00728f21d050a337189249d64d27c96281b82651fe4b98254ea226d313cc01dea2c7385aff23cd20861b528c56862062894774b8341030c5c987483597a0ff65e19a0b3d12b855e368830ced361c238934f8fa4ec43a07e8972ac9ab92c15695ce34e611320d4f6208637e5cbf6d335618843f2565b393fa6df868b23c8d9bbd362c86ec9e1ec8ace0770c20271136a97cb82c8b228d33558a9d289d73fd591d5910e7380b746cafe867f96283fdbeb9cf48b1c7ece11e63bf1291e68778034c8017e503a09d5f9655eb61cb925ea6749391ff6c992e24f604ceeb2e7541d8d81683e89aa983235c9432329d2482ad624f724dcd559ce7c0698d50a9c640c212926ed0e0baa31f57fbbdcbb5031ed19e353bc8b1c8f9473f399acadac27fc373bb3cd2dc757ec980cd913497c36340a97685f670581d6198b725376e48432ee10a32e9d4468e00e8118046e3320cb62d95f275ec1968a00e93581326d8e229cab2f285307cc2fe9d7bb5c7e10821bcaba16ac3f020f00cab9dec2208b540ece87d8e74ed85cfc32c400df924fd732ad21705efdce1b8b0ce10624b70b039905575337c2b98e1fbf04398cf6e052a34075cd966fdd43219ba04dc15071b7ac6bae37437812ee20cef829aad9a634af10912a3e4a9a33e13f85a6ed27e18266beac848010969ea2d43be58031fc6c6ef605b0f8ee36bdf8358d972eeb0384d08482e12a511b958c1ae3b2398edc661b552039d96838b23d5a9d17aa33223913648e46a02f8e499d842903e9b9a1b5630109bef958ce61654c04b0546cda064ac56fece9002adb5dee26a02419aabdeb5cf5e3778b4566a72e2b185cbd9f32a4bf8adf37c1b35074ceeae23b7902a85a7aa3fc118a46dbe6235620e71e67e202d099516e5c5218831dac8b25d40a42ef16e006a86e8881783f143f9104c8563900d78cd111b1309bccfd84659ffe861a247f82f70289ccf8f83c5212019766130873f98863ed6879df2e8602924500144dccbf11904e8b91a54aa21d91e74d2715298f454e03e727108c9b82c45137bf42d1e0c73c05bd9c84b8177823c1e04f61772d7a52ec482bb27d41ec720a6e112c6a8e6ee39f02ad80c7bf9407506a0bd5c5b09b8e080d41c520642d460c28f998897074c8766ac5588812468f1b4fd92abc151f71830640377d5d056d05036b9b93bba28cb854bca0897f27552e102f9c2e542ab907cdffd6c71563dd9d6dab375d2bc907e3179d63d4abdeaf0bbbacd9786e19f9fed59a6fcb95bda7decccc669bd0b7a5e366cda219de5de5d751c39d87df91b4f3c40c35c37eb360cf9ef7e4fdfbd0712759a30ec0d30c97b8cc9d39cfd4326b2b1404f20c773d6b93b06d93ba5f7d49b4b4ae392ad1932e74633c789cf9b7257358b9c42ba1e60b864185792310f84db9668f266f1884474f675d3baac12f68c141fea20bb83e219f6de83483264d2bfdc8792b4c754ed81b3f140c295bd5c63620f539e884b504a8c61c98746ec118439af6637e57ec5d16ed1a42d112dcc702695310ce9a7266e06d2eda2e40e72ab46c48fd61cc33488a3b0ff2ec249124fd33282497eb4dda78189c8405c32593d3cdd19ff59ba8d23af20997263011d40182fed98aeb8d000e91a1a938af0c0679f28523f582e1da2a45e6663c772494f6e51f10e164946f3263fd85557f992e7cad77ca06ceda9a3294a6efcf6c9efade8ffb9e9a2c14e7be8b10e8d619268c1d1b93eb9ed33710b2255576be281be49bb1edb97d1b9b7f4bdff4f19a72cc7ab27b3140fbc31c52d115752c6c724a5f98572979ce2fc5cbdbdf7484196fc64cc35e75c6b58ce800d5b116bccaa6fce3201c4a6922733c50c62477b6c285f2238a05b7d36ac26dce7ca310cbbfd8a3b99f1cbd477d228f94d299c7a75f860b950a61ff33de2eb54c330f9f96ce70d618b91cc996f00553e1c97aeb7cb52ddd5808f552df2c8d0b1eff54b9801dc645b2ec11ee81a622318b3fdc872162f49b3114377c53076d9aa66d6fb9dc4cdda4551611890c5eb22b46184a306d587a3411e196ed6659d050dc4286757c121d904030331f9cd66c57be598345d2120582734eecaa293a522adae7e795668b48deac3a6ea56dcd50c737f2c048327de43f5fedb3f52dd7052a5f708b80fd707a87947bbc608cc1fe9615122b8832e3a4f9e88bfc0cb24d52b7341fdf6cd22ec39f4afc52f3f4f725ca4f2fa1f743b6ef921349cd1de72d3520b88189294f348be88e14d93691792d98c7b1333f992fe26da7e186144cb667b055b002ef043b38a1e10a96dbf2789e648c5b04c91fec19c6a2e339e5d563ce1a6d9c5640412f2533ae48b01f55b1febacc4568550fb1c74ed7237b8f0f671b339adfe0bf9a5737bfb639c743f37e19bf364949ebd1b3694e244cdfb3b8cb0aed3d689835309a400784680c4bee83e18ae5e825c93354825adf3125280fc494ef00f5f7035d0fe10301139d8b37220702920e64430c08822e57b127bba715c8c50fa3023103e6f98a688c970d92f12fd85e10ea9c05b20fd538b0ae22a85891ee71c62501dcf60e107724760d996493263f2794e84033f9b3008e66d58972dcdcc563372f48fba24283600d3d4ed0eb6359a758d0036c7a86349b106d11b18915c44de50075ac0dc7fcf6418dc7d862863d835249b4eb17d95b073bcd21b290e25d7af514213d27f05d4362cb88bece1d7e09475df827ca3983715d24d45ee9da1cef7d128e99035c036e13fb7d71c80e4734e3ca7cecad7e648d867d47b3da67a0cd0a68c393b41926ae571e59578a685523451f6682f70dbf535419346d51b1fd98536f20339af2dc88a6176b23b9d528b72833de97e55db0819947ca4b9af5c1bdbd4e9c81f43b9fffeea2321c739af8bfe6701b05b456672d03a4cf3fec733e094fbdc663355338d05ee92769a7afa57ea82512cf1934e53feb1599d669026f79904d9296fbad9869f977d5317d60ec45141e3dea441d512ca7ce06dd31cebae2a241faac83161788e14f946af25f8e596168bc5f418ac4ebf2290d1de3cf2ea790f25fe64873c9bb089e2448aced6cd74475b6b21e5820c652319d16cc32d8cb7738585f2f732e74f0be6198744e1d518e65ca858fe0ad826da7567a8ee9a9176704b00f368d04689e0ae42e693f763e80da95f6f9f95014b3723c57105d84f6139b4d49f26fa5f32bf48ce5c73f75ba22876a61cef1af08a649134c129f8accff08898549686b2288bb445f06eb7020ba4f400c1d384148ac0dc53f033877804874332aca19fd3a3bac3961225a108c1f60f37b72f0db721fa772bf29a64b1279633ecb000cc8be6ee911baf23c87f39e9ec2145f5971a38057aed372397c4497e15568369289c565286fc0edc07c13a83110f30d02f2bf50ea9d6662324d626e6c593709e81c418a2bc31f45c85d3c1ff6049c80fcd52498167cad22738a98c4d9a7e6811b79c10261198e191d26cdb6a7f9218c9b536d8389dfb666e77867a53d3619a64af08f7cd17641f85cee1eb11090985a47ec110653823066e06e4c10ea86fb3f5ea3fc5beae1693ab09aa8e6a774eebf6f39671e3bc67dcf67d25dfae9db045dcb29a9ebd174b070ff9edfc96a34b3ea0d8267f825dc33e8fe8b32782cd3ae2827c539418147e872335e56b4e3132a8fa5d61435f69b9b99c3ee81d1b6badc42dbbd372923471e8a8839b3184a267f7b78aeacc823229e3ccae1f726c320cbee4e3f6e93449977c772a9f0e3d6c8cf39f4d50afe13671d5a4f6b469cf52f85ff44e1d79afdfc8edd3075e4a57cc6f6316bbb488350ef8cb585fe0691f2d538dd887243d4bf20c0244affc340cce674562226c546098dfebf1305e4baaaf98344ab6e615339ea5a024533b99870f73f9a27147f5948ae63c17cef42410036238d20f43333205464bc53c1ff1f68d9b7e5317b0089fa45e715498104943415651f8e79664cf756179b72fcab2b43d04e15712883fc1cdbce2479b2c85c34a823ea8bb844ec030e5e96ee87a87a8b781964701e7c4b8aceee421433902f00aa06338ab8898e4d599592bcb224239081b1fc0642248972deb1c7a69b97b5dca6df5d7bef1c07fdaf6f9f1b4fe8766a8b02dfeaddc70d312cd40aeb6a49db0c879e66cbf5295ffeacecf39414567d710f50bf0054817a43e27388d967ea7749940ee9f18f199642ce323cbf414e89ff5251265d9dc667710658f64f7ff18a5077c0bf1f98a392e3962ce459c7cfdf4a6b642bdaa7ede9b6c38a1ac69a6e40b5342927a8d787b88b8165c9b54f0ee680c236f913d85de61b51b664f07492383a88d5359e63c999098409c7558b5080294ee1539f6583ec2f61f5971c8aab339e3a3740ba4519471c39c3541d24f7cc34301a761cb2f25b7f5e2750b8c9a04e36bd191a82f5b6eceb31d2698331e1518966e07319513cfe0fb3340dd18dd6f13645134ee7b6d76cbfd03bb7660b42a10b9a4a88a0a3e24334a21669b40c080170b131051d90e67b332ef3d968921c159ad0d77e06c0333688de4d598189029cf887b077207a17d2bc0a61d8566e4907d4b92b59ab1441b79fe212a7e9783daad7c4214732cfb8594271f80775f6fa928b98c1baa2e02f9a719f678d6c09ce18411efb6c9247dc6210fb0a71c7b34d062eae109405cf87f2fa9f2df26b58194898b34f74021cdfe2ef450ce393910c8c621bbfcf904086f80f15dbac6b623bdd4a64d074457ee1666340ddc19b9c52eece5be34f35fef1378058a110e3fb519ac0bb00673b2b60fe9fcef3c669dccee6a32c415606d0c50b8933d9e1e1199742f19d44f93363125aef70112533f4cc6e3a45cad60cd8241b536b294fccb206a79c2f918426c62bb80ca02c42a2845357a8c26eb389dddb183b21ab61f867d97f9da634a5ccd7107b1982e2026849bf99f756e4ea7ad98e3fd03317d87d6561c70cda444f22ff75ff309f8c67892e949cb53bc13f7fbbf0d4fc30c31be88d23dc71af7c37c4ebbd4fe38690a7d82f10218cb8a5c40e9669d526c1f60be4cee9d430a999655c4e20398dbf9194c60b7863e4034298cf18591422c81454b560418ccdbef2104b827ec6b751c31f652b66eb0001c46ce79defa15fcaf85310d29e07efa320813bbe6eb174039f5e8ee4431732cf89e31e118f885d00ef0619233cc9bf51662136c532ec68a47d22f42593b189db1fa4aa8f772256b926c6e267288d9eedbe49770530ee731a5bf4f98e6eb7c9db48f083c1e507946d4809b66dff8cf3c284cfb938cb88f0d1bbd12c879c817e59e40d02d4c63194dfcc33ffba31183fa2cdf7ccb903dd699a359c198d37f918f01e38af4761795bf195c23db7659df54c6286614b9fd9c17d04b095b8bd2309277171a66eecb56bba35c70fb3e91e389da7f01b23ac9bb8659af4952a7cd5d9c338164ce56648a5cc73307e8b136598a2827e633593d01c87d5f3a06dfe5424ef56330eab645502e59723f28c1a56787218e32458a55e13dc2e932485a43f4c2827ac32ccd4c68810a233c7ac1659d2ad8d8b9e115b5d8586514720ab5f03d036d92016bc594ffcd20fbaccef37fca941306a30d593180d8f9e1ce8a43df951f13037fa1d7c9f27ebbe27ac7db6eb871af1d5475791edaa150ace0a2cf06b8dc966d19f1bc37827ad96a60b55be67c034e93265bee69724c2007a6c0c720958dfc8f04545ab24c22146ba39629dc330a34c194dc05502b5cf0a9b5376da9423885526219b91705c211c9ce4b041cea52ec201352ed06de499154ac94e40e6cc4dc363a9ac4c7f64930677308ff79f106f3dc12bbdfa3c783481b218af5a6388f0a9fde764f31e625bea75a776db21b8cd94281bf0cc6b10bd9d30d8e922423cd1275aa6bc7700db8ee5b7a2da2a62cd9e700820bff882e4e3664108192a2e45cda59a086d7cf567f45584151369a98854be2b770f1486e06c99d90e811cc6611691873755d5376278026dec7266b32a459ffe0d227fa65b4448f48e8b0b024d727699346aaedb6e2b8db8021e944757a9505b87334639e355d443b2f66c7b56e6e1c8baafb2f18a641f34ac88d6e15f96bd83b20f37871bb96dd834d8faf7424f17015f496abc61ffb28a59dbb495e9a2cc4fbc85a36bd8d39982b20b9840a032c9f98e088c9ceb1f378188e494da609ca214864d39791504d4b9eb7fa6f33f941a96ffa93696c71f253d72cc02e51b95e998cc54f0374362d9b9d836a8a5609a0aef2c127dfb006de33e5b3f94fc972a1bb7a3d3d6a5cceaed21e5c51dbbfdf9609dbb743ac5aeec5777a3137d5ff580d3b584570e7bf70de84e45c3b5d0fc844c5c642f2bad19265cd77278c3bd6402224bb4c4e8760c51e55d5f0ae06d14f08ee1e55224ab30da7d895c91a7fdd2bd8180344809201ecc0fda47d4ea122303c6590a1076191258b26493a4a5a08846734510dfd8401a04cd3155d80451f88580aec6eef3208f1ccdccb244c94a6df9c468eb28c2d9ae62b90f9535f03681cc98dc54c0506d49305da870167b3f2d876793478a1e9f74e603491a49520d64ab3327faa292a30132afcedf046c88369c20653a190724ff7c993359c99937ad7fe439267441fd3cd79881862de7aa758bf2ee1df79bf4a76be176b01d26a98f42a7017409bee77084c10f894ae922dbb9c384bb2bf912897026dbff8a259f74e99a745f200a2dc26e71964a4b70850814f2c204d27d7f857ee55c07f911d5ce26bd675928c9896b01f4d2e7bc60a33040c9293a3b4789387d8867e0361b3dff2c481d33c98277d33a5018964ec1eb6023783df2164ebfd188b25668774a4306560e92f00b10d9086d47228cdd53052b4189c6bc3b405249ba46f00c47ba92f84dafaddd288e8d9005b37d385acc80d69fd2bb3842c6678300404df75ea604a8406467c66d5b1051f3ca0371231c3807401638992625c69343b1a4feaac14877c41c846883e319709640e1acd1f06864c2b53b1c09900ef5780c4a892aed36c30190c82db61fc9ac19a63e2706198980e6997d8db884e0f8b6681231c807b37c1538bf4ffa1941aca98e22ca56c7970ad4567341330108af1e30a1c489f8e31f66d5b1462e636339c21ae6efe3463a5d9078d01b21c0a68fa9750c16ec5946b89518304d86c31869ec518661d23f1abae81d8b7fe61fe0d8309768b204a5842c8c01e993fb46182719dde483cb576d9bcd945e433299f69365c8421130e9702ca17c9580e07314d75653ddec0f817a04b88777dab0648421c74343aff248cea629938c2d872a649ff4ab694380f34b9a9a8afd24433312b11dd0af2b71bf8cf32dc3259bef0c010be44695088c14421daef09c36d963a9bb8ef53861466db08c36ea6e949a0f847ca332c2d069e83e175758511b0b44490758d8a4d741703a1455cc0d7e1e84aa91f70bb18237106f215613882cce88b75cf521e57fb77b1910cd615f4772c0bdd23a083cd1a394f430a2721b65c4264d61638018a7ea6a66e11e22034a328d980c58221e50917083058c7a7a655a67081fc41c64a807147bc7f4ddc3c5c7a0f3cc126da3d36979b580e65e058828f63ec61a91f60c73c66376b2e93e66d100c9bc5d0eea87f185ddc184307e1a97d03a4e1f28bb2184a4f3ab33ef8dcc1ea0945c999c4e413997930e4b6bb6e8b716ed4e7fad303abf104bd97a8d37fa395320f1406cb030b39d1b2881754e6707649c06f5fc6ae71a6208170c3987c8531a0bd332861e2ac2b15fb2b50c5f730a8b257d0732bbd4e7c727482e780ad874da434175452fd26c37c9b8565965f119133a938c8f2359596318c49052c2f3e83c022491c639d5201b4a56ebbda0484b6d599a3adfc865260e4cf2966230b380dde7bb626d4388a49a023b9bb1c80922e261849815c853613829fe46f92e1c32ef98780e2a130d8a264d314aafb9e1e81a268e508c432701c196cfa398c7d80a1a13b2c13b4d5df5a4ee4b10b600e33c605b917d8c49e6fff7caaf4f7c9b1ec38a1b8a9a2368fbac186b79c517e0d28ecf8b6081110fdcef26096edd45308d4d1e502d7ee78b55c699e0a8166139942e52625b1af5cd30e496b12c70a04ceb162b1a1d82962863bc040d64a73e031cf1b5d563350388a9004f6e03128d3c62364922979666e8a092ccfa91ea16a79101ace0767015ae7d8ee8675733ac9607f02f0d4be7b8612ee5d32ccd5d71f21628ed86f6f33e9d441a2d2b7231b573cc546f51fa2dcb4e2f726da4c3ff4c3a570b106e5ce22e0b5bcc8f85393063dcb3b686b42c7ce3c4a086632fd9898690232e2076107c0ef7da4f9a4ea22c98afab8083468f1bc3f80558940d8c3564e7c3718a01988908f639ec3c8a3929193e49fe048731d3848147696744daed58d91a249b18bb8f258624ac78175eb766f152d129ee44f91331c9fbc51fd17ccb8664c3e03a2474478d660ba0cd5aefc8539aac91b3c12e09e831b7e837421f34546ce980c8a169941fc281aa3ef74c6317a923e577c87ee1b372ed1ae3e021eabf8cdc5fa3fb9330059833e992518ec7675d8319d1e67df24c211e40643fea98b0f4ee426e8ca2efe73424d416579ca6b637897a4fa0e0c724bc04c4ae23fa574cc9a50093c87e86dac581324ad0db48e767a8fb9f813536d0a6dae2387dba30d802e0abb3ec80ab39d52432a1b9d7d24fda85635feca6c973c0174726343feb631ecf83c457bc7331ac3ce263ebd018ca1635533f4508262f3923e8af8e49f72c7f8941ef3473e510259ee2ae609848973d571973de58432c0425d947d883d4e8d33e51daec07712f65a44798e218c97eebdfa825982d4c36cb5313068c06df12a3fba98d521c72e59a5bc02b37e1fa84d91c6deb06a99f806d1e718b2bbf43430f4184bdc776c10b404300fe49fad91be266ba8e749be2c72061ba026f58f02f3183ae8d9f0ed23450d0c62c8e01177924c80a04c2ef3ccc69c5a209ab52d0ad152319d15c83659193656dd3669b6a021c828650a70493ac41f6047173744abcdce31b0f4c830ecb3c2b8d0c281e6c6019284cbecd3a8d94fb925e6317f3147a0e111e6016ccafdc87f54e76d107653a7bf519a6ccd6d15ac3c6adee751bb8eec2ee8bd87f88f265a1ba4057a64093a66fbe654100a31f07d08c020c62a217d698689a762030f5cb290f98ea2fb11e58da6c151c1245b32999756e70e34e21a2498fa3bdd2188501245ebb06485c56431ec401def53a824d16748ef1ee3829296a806623620792b59459014399afb517597ddea4d50e0816385b0c63c88202bfb2bc21be596bba6c90698d320b2cadae5136019fb249ca302ce6338d13fc16ea3396ae77c18ed9e30c339234c71994ecf18299d1aa35b3480b65b48fe86f23369ab15fd1e65dd1621851c201bd32e81d118d6065194fea333375668e26ac6e1f142d69f84793ef0951dc4ce03551b871fd224ddd85f28c85041500980ef975e01913906e235c4715038f8c0038a6fb9a9002c4bb211e6beaeb4e3d4024f871506a32080fb1263a7e85d1831cf3c3299b6ca1ef6e195c372613674e711953dc5c7128c0b069c16e9b903105ff678d6d3150ef36adb36808b9404431b65fb7bc0a8801da3d01242683aa86c4236af97382d9040ae5e13f5132d720ec46f18e109c35db6a4595c0e0cf7aef306a8967e62a0f907986479731dd14decb843c1a534502851759c6c0d0101a20b9b599256e4a80f358da6b87798d9c49c260cb1035d8a9177232adce46d37b068193a8783ee36b3b5ebdca8d2a21ac3c0ac28432c31417a8ee9805b5ccc2d401212876d91e4816708d38fc1351709153c583569f0b71cff9fea137011984a5eeffb19d22ea0771ee1da4f992663c62bf918f58f326721834ebd8a2413d8cfb663e712fb8d382ad92f0d550dfeb92211daaef1888414518b78a660a20253936471d27ffa8145920637bbda12901cb2f70bb07eefc46261bd184db24af7394c5d464083cd52851ae76c604998e2acaef103ff595512339c690b05a19b37022e82801310a20b087b97ed7f147be5d847cb816c3d5694f5a57f5b2772849b6434a054741745a09c6dde56613dce0058872cb3248fbfb8c38aed99f20e90718050fe418c11d35289942ec1e905cbf325cc23c15ba778f4061c13545f1c8cfd01739c3e8ac06ca29b870d875683c310e8fce6ed0124bd024c5c947789185f8d741737c788b7423b2b1c56058acb73038946d0a4b3e87b8cdc822e39641be75e945e129bb6d0debb2e41a2d1716479de2d909871cda5e03dee8655a70f92989de754238b3bde3356945264c2fb3036837d184ecbfcf26dba1def42468e36880b1459a1521fb04fb584535cbfead9aed3195f2c7fbec52621c3ffe9ec9173fbda181ca13e143a45944f2538df8ac2c5da872e33004e22caefc3f5861d557e783e90c2621163130bce217e1681bbfd592e544d8e0056b64dd36177b30840d100d9724eb3f20e199133fbeeba7f1de554154d90a20ab3df5977195f94ece1900ab03586ba6c5a9333f3ae149e01419b74cd5c86c109bc5944fd27381b3f8a97a274c51cf58ee30ac083cf4c0443039d52f86f809a773c359e58f705f1c8988a3e517131496626da708e1995d4dbd709005a6a363ab71be04c18ce17e5ccc5d96d404c43b0ac42b93401be85bf3741d621259e85758df842d1428a9d1578b24c41e220b86b24ad4c415db78ae8def840c4c986aa52b0249f3d95a864a783d5095c34c6f441fdade7967daba0ae1cbea0192e6ceda4760f644908bebd18660a25a7aa7b1b9142287c64fb1663c5bfc62c72a39bead00a8f8927953d202185517f303f7c71269b510758d53a6a95d7eb3f7414b34099b264ebd038c85c61f1ff576146e878329b1d08cb266ac4d6090737ee96829a1a87d51e5e1cea4fef9103d9bdc6dcf3c8534e48735e79625df20d693fc36593f00f30e0595b5b83c36c8e36edb21cc3fc267c91ed5be432218a76bee4ad2e31a91c128c810938671404661b3bb01683bd6af0e1870cf453abe07185782665df1992a9827597e9aa6f91bcd34e8d1e2194c53ee11f86c890ccd412bc5492682642040cf249c0751f1194cc7276f20a1c4f06eb11bb8e18e2d4a7f119857819b6f412b85d02048a71aade92ef0137b0608d8229c441bb43fdbe016f9e545aae464b98204a4ecdf1f6cb386688a6148927147b0e11c7026329f51728751e9062bfe266313c7ec08172187000156c5364e0b42f4add734b1e9c5dcf02939fa45c3b64fdae6d513c59862eedcee4c8b0449ab0a59caae8f40fea8d15641778a1472702b2e65e208e726a748b39b9b6674778470015043df7004bd02c2d3ca1cd1ecc806357134b0c692449aa69eda0af6de661d0891c3a2292b6f4280661b12e598f942f35e40f7a6e2c441efdd3548039799b7b4eb7477ab7ab82158c7c2ef13180f58260c1032f48b20639e508f00048025cf35415443ba1fa56cc5bd94d3bba58ac7806a36ccb387107ed167ba50dd33759176a7bba2668b2809b63c8f48f640186bd9e681da9356cfdc67bab1d90874f02a72c903df0fe714945791dd7deeabbcb38c0e64b1308f3dc83a9b7a2b6c9aee71c92d05d871ec887f88197ad58224d03b25dcb571783dc60b868d2287a44598691d5093986dbc37a4b90208e3463953b2093c343d0a889f8b682bd1603b46eaae48291014c53c4c8b3a9fdd025f89366d1410ca7f2e2db9a694a2c65725a046c67debf3d8543386038b69524d82258a3753e8f1c2ce023dd41dfb098869ff2b08465485b099698e26db32277d8c4c5ca7a89b8f72063842c920849792ab314ac7530e4146e9cc1bf38e38b057095b93d71466dc058622dfe4329294b520f399979d0ce15af9d5417276e7c500fdbbcdcf22604982ee7f82054bbc1d860cdf213e01dace81277ab9b04a672645e20dc23ae32abd111967cc61423994c8ab6439e3badf4c7d8451b716fe0d69d393c0b5dfe51e6f1a99343f377ff9aac0abec95caf1619c2e52322a8cc26ee26ef4b5bcc6404fdfdda2d8b22f3d7397e19c63554549f5dad90a373c336ff07739763033da70ccf6f3d718641f8d1a89270d930ebf4d2c127c22e27668ac8e966172ec53e6f8f5c1680334dc1dac182914ddbc6e0937810771fa92411591dbdd4ec4196369ff88a3974275dff64a269e3dda0d4166b333ae7d860ec7a7d3ce1f629c906079616749f25523a0cf14e405c08490247cdb2299196f8926fe69b6208f4243741b2cb1c6ce61bd25ce200ff0614b996086b827993b5491e244d512fc90a0ed326688d71c74eb7671500c811ff0c52e85da45c3590819bbcce0973ae519f86af1e168588ad44b3cf698968cef07765f9a5d0736925aa4c49996473bd77b17a6e23778ffbb55bca14fbbf51e83eee1b51aab91e587862032c8007e916c412cbccfe67ddf56acde24e44cdaa9b267672bc1e3d8f3c678edf814accf65dd5ea71b85ac1f73328cfe6539270138be40d5bac5da0bebccd19db2f10872dcab563b6e50f84678b764f397660b78a784d9ce0cfbcdbaaf9c642e159f25dcbdb3a893e489b3d6891c7ed38414d37b413a55a8dc16db6107d92305ce0013fca161138e9738df98b32e189e13a20d70375fccbcc3d4247988e20afb32358b70f3ade7cfb99e0da4269ef63453903cd616197231eb6e019028864a6344173cb4cf5ee087699b20d050382a1b413c8485f7c29cc58774624351ea11e65872a2fb0c0c062160b987cf92e200553dc8a30e5cde194058919323020844e5ecfd7b815cc0c67dea00c9236a8e627d5d6446a0f2016b9268d89fe9a6da9b0b86d419249c4242818b619b2cd32460419193a4b52eeef353303c61e6f26a1764eddf631cb34c8eb2b41ac22a41c9c30d73eab8c68f231e1b2301fdb73b6396510eb34caa7da4c35e4c515400d320f77822733d64f30e9473a2375c50d1dfcc1202c12ea4d50f22df71ef31193d89ae0deb7179b24ec91a26c5dbfcc3a24e70b236193e51c33081893ce9666f925e09630e4d5014c3b96e20be42129aceef12f7f70470de04a3f954cda05cafb3a555e25dd91e712a3aaa56cce5dac2ec504f46e32cef9cfef711fa504403c9a2d995cc21771e63bf83f9e407a567e5b0a2fbf3c70c32d6c7e67a9b850cc6fce211b6cdd10ef1573cf8fc54c71e25191e883b4fdcb18d3ff1784d392ccdd4e65a349fb8fdaebe76558064f867e8d2e425d32f51b5115f588d47ac0793956fdff4cf3136c6a8cdd47b37dd9fac1bbe68bb6c89aa335ad3e6861068b67a78e1d8168e9672b77f845c68a115a7ae63c65f13e4cd154d9a030a33b0cd460d63749c28cc19b948bbfc364d3e4f256fd44c03e4ea856b0ee460dbb6688e481162d74cc70923f201ec4825f230e81a119e7e69be292405143c0df44006326e96b2c1a08c155409f13049dae5e9330d54a9700d168d991cdedadc1b5f0e6fafe85391b18af107c8539c1c2e280632615961913afcf6ade259d25d11b26d0e8206b225de81ce983be76947cf467821a713f16c77e239309a4dfa1e7e3cb9015cc6a71161605ad8b789be89b69ede21a3b557847b4cb7d3c86d4f43ecd2da0a2fff7ee365cb9a50e6f872adb40bbb3738794ffc0c31a41e3d9f9ef469e504e5d3cd3660cf83bd4782e68d383db053448a222c19ae7c9bfa558b6ddbebe578537d8285404b6602af8c30b1a5551cf588efe677ef9181c081e3603b81a89ba0b08f612e3bb00625b2fbd93e61b3350ee882aa5b81bbddec47237c2b3fe308156bcf129addce30007ca882c9652e7794042f0ce9f893ce3caa48936d2faaf5dd9f719e2cba0a710ed0c4b8f1b600fb0aca8a6065166382235c48e354b1b6bbe06c4b9ffed53c50d1429519dea59422e8bf8dfee31bad177c58a29fd7a3467ff663b97c4d1251445adfed3e3ef0138df685d9f1356a1e33a180718e7367a8e025f3fc69e716dc5635c976a31a57486633e45885f96f87638601dc7e45f3509649aa6eb26f27e918ebcd6cc59db75f78028873def416b5d720bb84bf2771723c326ac60197464e20e16ec34f39c4def64a146912a443489235fac24c0a6e8c3d2c81904df39388d5e2a7e55e771175eaa5e2890fb29856d83bb8390bbe570d34f4904d942827112b4ed85e0d6629b28d79c510629c558d2fc77f9346f8ecd35561f9adb8ffcfda5fb80d57b202e8da0fcc6b641e964a8d2b4c87851f54c2aec96a5388f865f76b04300ff186653bda71d3b1c40969c1986640b324dcd1aca9b63061d448da2cdf327584af0cc53fec030ac4db811e79d05dbefd107c2904ac5ec65cf9d090f1ca8ba450607f4e68e7195616b380b70138d3e0d117341d504d28aa344b8d59d67e03fd0fef0c62fe72e2b10e8c36a6ff0988c616f2a973958e76e62926d0f10e08cb0661cb0ad295b54938823a92cc194130d55e74db644d9deb6e2042c82174faa5e5f214c95cf0a71643db1ec46be71cbcb668452863007f5b984ac61541899df622e2148b7882dbd76364ea1c6176ad97c460a160f99e59a4b4e75135403131988640310ba5ef4e651ea4bb08e6ea21e3b8ec55f63602d2b20904e34d39e3cc4bcea9c62ded844cf22c499b64a8c6e79231469531b63b3f59d104ff0737589120972b5f6d9ef11d9558a347a98b1a4f696e07710dccea07c9060cf015c3087ca8df00c8772e9ac2c462c3153369c880e20ee9c61df9fe6161ae332f662d36299bc3d5582514d3f89b5e54e1d41ae6dc45a16003b9a7a680e8f9a241792768d7b8109790081b772ba64c5dc74c0112e9dbb409d075899207c1ba8abdc1c2ea579193416a0e42b592e65c3f4e87790c20ba20875f5bb12de53c63cd7674b9687b3eda29abdc6ae360dd747d5fdcfe19361dedb547912ed5b6764cca0b82f39634b686b92de9e3fc54db349b53fc3f2c8bd7e407eb2e192b77e8bdd5529dc5e403dfbb0628398e5da5085788ac8e05e6d9b0814de3c7121ea9207679f8b36b8f26baa0e8bdb32887e0715f3df706ed2d5922980356be379b999fba734741c630ec66a3093bc729cced85ef39cb83ec1b38419857c0795553338c9e26075ad8fcbe45cc1c35bc2ae9dd430e3aee4ea676e353c16af1cc593bf879c1c9fc27d49239f5b361dcd9771c5d62577d0b559e2dc706718e0b8f0e519b77acb087e073124ccf746032cacfb5e4c5dc8918215c954237219c29503ec57a7730550690870cfb84695a2265a7bcc99558ae753a98c6ef6276689f9ef28f21699907d0414009d19cdf4aac852668c97a6eeb405172131b4436a53c05052609b3a80eb1a30a7f449081c460f76dbb18c8aeaad3d9bb8c784630211b58176f1c06c1d6ab01327388bf88db041f97a33f1da44b1ea6d109f58cf20f8de56c7a868d5339b9bcb1241141bb2f0437ca3c98a7e045ed11298acae8e3ea7347b25fb45cd2112f98b94ef3cc38665e131a9cca3d81d6618f2f1aa7e64b1c030bdb064ca60a8d3676d7966487891f67e4dc52c25f309cabc31350081dbc7457b61b41a8a17fafcb94ae78f3fcf2953efde04fcf73169fa7be972491ca3de5fd417fd1c4fa7240bc8084498e62e6b4bdc820471fbe02208facfcd3996f0de0632bfab4bfb8c0ff76649bd6d8e6e66bc9a0d5047a836a88d63e277ba2481827d4da969b957d802a9f9939ad9a7629532c36cf540f2b2e9e907717fa41e92220c44ca89e91654c803d39109d304f41ce1c3bdb59a2a8fa803ac5851e233fe318e6c9d42660f1bcfb6e21b213da88226e47027111dc34846801302d20f80e98ee1e6044c0e352189b36ed9291db58c5ec1f325b1145c04d13e0320b8625ef623b40fb8838161233a7f426d325f81949ba6784390b93f004ac76e1d26666cef3d299e6ce42559b37e006034cb2362eeaa1f0153a18b3cb987754850b08fb6ee007804c99a28e384cd043167fed3f536dbede201571a45cf9e8dbf311140c44678ff1370970af764b52a07c8c7c11183b443d86c3754fd4e7c426e48fd158fa0f7b8200a01f234916e89fc8ede8b67e11807c0cb40ef032cc212b80d648dd8a84c37f3d7b964c9e617793629a978290a550d1be6fc0d2db3834ede8de1d3f469ac701e243b6a203ff47328bc6b44f63e31092afc00a047138056a65c4bafa09bfba09421cba4d9019b4442f4ec984471d18955dd627c3c633ae5494a266e0a89fc6a6c6d93541e58664273ab30d2126852759f1498afaa757ea0b08a41546fbdc1f666cbd6811071cd1ea7f08988051e6896803a933e2c1de04f84f265b0a738a7d9877a28c3305981466230ad01b562700250fba8cc7b5cc40d10e58726c5009118ac5503871da59dc45732c1b22690eb8f5d8facf2b0e9957e0fa1282ff066e2988d0e4746fb76c68a92c6d72bd25a0e3e26e69081cae5ab26ef8c6f8a7e0a56939da147a93e1688842c827cb9bba94242255c33b07bcf1c79f4811278618b339d39ec527154112706e62f81c55b30df51cefbe0e91d5f3c110c41ac5aed0507aa331fc9a0c8a00c136bccc918308384c13f235b96549f22d4136796438e64db364d9cddd712335833b4e88ca4155d13cee26fb2709f07756d61a211b0e864ee994b25528fc5e537c58960665cb5e9f90e4485c2eeda7d0a9c6a2a2bcf07842ea33a03d1a5886c34e43a057562e718b34d1bec547fb1fb836ee60a332191498125b279926ce2ea337335269c299d266cd156cde2484abaa21904b34b31cde1b1cff976a5f19ea89f884db13c8e51e5fc308c9ec6583b2391c52e170f32dd2632cf289d0d97483aaf41b3d3eb2f85c2f76510e0ee024be41f9ed5e36451923da51c44c576c075b54c2d3e3953e0c0a651cc53948eb87fd9e15527765cf56faa86360bf645709badda34c1311958df7d456454b606e46c71d41ff0dc3a0e6e7286758d55431e33995c6c99f6cc7f064eab716db032dd0bceaf119b2ce250e7a29bd105605f25a05462e260863746cc4a895dc2b5368a8ccf2d4312f10f2fa55fcaa4bc82be0d2a5b85d94de433f1b80acc5cb8742364c48774c52932c8dd66c1a4ee849610ada8439d24da73a66681acd1e62113e75bff9ce2483858baab9a7f154a390fb26ed1b11dcd6104dc3b331d4bccd1d73e1172ed90bcd3c43ce6d4f7e4724a10c724732fe99b986a86b1699bba2f87ba5d6f4b065e4446ba195294c9c3b9d333c498ceb37400790f446e0815ce2dcdcd4168b1541864968a533a8f9604cae0f1099b46f82b47c5c1e8d2e63a82488ce2a443728e1ed33ce2567da28ae86332f1b3043e06631a339d778fbe9b74403ef92497a991b28ec16336b156cdc5ae977411c8ca74ee095dd3f38c4f486b9800448466eb8e3fcebc549091399e6c00dfb78158e9e23eb3bb0d113c8b1851b2d606bee7765f8cc0578238a309b7666e2e71d6f06186ece7f7e0993a89ae23171360bbc0f567cb16d5d4cf0011a2ccb78e174333d32898d0c7ed027c8c8a777ba20ed12160b826c197fa4e1aa368b465cc45a860db888946fd8dcb4fdcdd6c12a4195a948ee71d403cf5880f43383baed3eeded75a1985d880a46a0354f54564a01a163df7445e5719990ec1dd534193639cbba75cf7
private def leftMask : ℕ := 0xced5615b54dfab7a38b9659991464b0228936c471e20e2380589f08cf0ed2c57ae7cdb73c994f84b4113cf6ca1827d14693beddea4c52ee8405346c607554854c4e8a4769391d0ec4c8f7af223a9aa59f705682d447fa47d1962ccf9658871068d2746534053d6105019b0913adf0e70620782017846b149af971f31e43e209b2b8e428b1cdbace5be441edf3191b912ff34041ea4194b36e6d30cf2b7d05430e48ba6f591e20f0ea706d9427f8378b7d8639b9345fa36e4b96768bed6dc173bcb257d2b81361bf315a72dc39624699324cf7a6789acac58b32bb2c8193f35ae98708f52e74eb00282c08cc9a279020547cc728150e5a436ca14832a588544a3c6490b965ec4122ab1ddaca46af9eac0924fd7dc59eb54edf785969858dc67bced9124ce08f58b613688430e80e608c9c648aaa6697a21ccbee47c18d65c377a3710698382ad8372749dd9a6e900af9a1cd266508338c7dc3eceb3210220560faeb4d1d48ec7392fc8529d216243b8cb2842dc70e1fd6321751d0995d16f6dc3485bb3cc83d27810546583e38e6546ab12cabb6288b988c08f92e63a327c716183397edde8a4c91485fa2b8f920ef63ed4055c62984704b30278de4ffbf3e18fa0e207c135b4b424e3f45abf4e40f57f3e1023b962e3298a349d3ff41bb414967bdca467f979c2786117d078e7048ed53da104fd30a9a3c8188f3ceafa5a01287f02a559a7f332e9da3c653cde057147bceb1a8de10f75fd3d44ff420a3ee149cba6e4127d93a474ceb266605f87d98edc465692850e64b6b5955a0a16a25d0307b9117cc105560eb245533d8b401798dbb3b19328335661881c5f00f6c690619f7da66fd33c7f49139377a210318d5c8d7af9030da9e7020c48db679b7ee14331a94cce2847ebb9299564a3b823ed736aae034fb9d2f9cea8f199538c8ca5b861ecdd025701e70beb3eef905dc4893aa8b1f629906a53966887f4b388f0cfdb6758b78a18e05d371b4ad236007be3c89f42c121c450b15a5602a6570c40d4780788f5ca382e5e803d4542094363ac883f8dccf93c1bc03916be0b457c94946702e4df50cbe225272b99885ca7f20020f11c76a9708fee16d430637619f4aea26c86e4ec8d93658cb5e757d06c5903edf1a8a914b6ca59aa58f0080b4b08d19e5cb7bee4846ec77c24ec91244cae2c54e414c944e49504bf09b028a96321f1efc3063bf94220980ca53c54d606aaa4964b1a9718df0970868ad9114544216d90834525f1335924418179bc2c2ed45ca3b1112fc7cc48cf4a2df45cce13e198de0ccceb84108b4ecac4f3b271e2fda58455063c427e3bde2d0a241df26b575974a4387c3b677bdb4c8cbf2ee39b6113adf59a93f718d7669f6eb8adf226d473883cce392bc66da64cdfe622ff7f88435ef91c430770665b96102bca7ce675a39575f194476252ee12facff2639bc98d2d8d16cfbb5081b7ac13d6b8d8ce4c930f4d8006a25a2ac8d15c486ecc6e241b478fb98bba4c7ba48d27e6fe12dc41b8bfef3cc9876d033f40f41b65105129bde2c93a2b45b809de145ae3d6de8983de035679bb1e7dd9e34c1f478c932e89d1fa9b14209768b94bf0abbaf699b28bf3631e419a88f4c710950b10bf7c5c36b33a54db069d19a070678a2d8bbc2c04dfee7366cd1901396b74fd83134a94378b61c0fe42463b7ba8af22519674802111e2508582a2aaccc444f88a67ca34e42322309d9e4c720e5484b243907f45340a9b640373911b1b3668137992b4c886729451e0ee82e58833bb755a7c6a226bb3ef55abc650df8fb84637f617dc5bb61d57e8cebeecfcfab6318fbc6f3a496067614a0c605230c858c66a73c091050c756431683f8d8ee6923b8d00bfcfc13f4999ccebfd34eb91363ed75cde9b8c8fa4edd324b52cf0c61235b3a04d3df6274e39d2cb8f21e42beef1e4c432b5bac8c8cc42092b3bed22fc4112e155b00615d1db80feaf8232fd3d4eed25af22e30ecb61ef6384abc1743cc379d7b8bfc23ce4599118c372315121e9b77aeed6b09a411474605f9bbe60ba14358932e51225f02b7019ff90d2374a6fad46bae0e3b5375d0df290e26fb3aeaee636e95544e52e7e108dc4d1a09a2b6c588a064f0175320866ada30ecb00b0a36635d5b0ae9c63f10bbb84d2a24831bd0319eb6183c51714cda478ad90809def8c645349c131eceeb2610b443c76870ca38ae29e342b33cd1030442c260d32dfe6eb2d61835cc87bf8c84f7f59169d326130a8d854441459eccc76bfd791c29e79a526050dda94948a8b642334d2aa462bd2ec5ce57470c1439d94501b9616381480e029c5d6a8e2e603d61c804bf4ed42298941e845e13c914acd4b688d013c8889c398650bb889ac1d1012b1b4bc1f0ccb2104add21763521440806ce37033191cec1a4f7d392a9d2755319d58c026f17e0a0d2d510f377739a12a99412de8ac21df60071391183a447502ef0498faa26a389ab7fd006c371714490f20806a729399612f8826dbc1060c614b19298d941da60847418007136448b2241985e4542abaa006514d33e7b1a799b02fbbc49c5bd7644fbf5fa1fa1eb9384e33eedbe3a298ddd93ba665ab6084ac469d352f0d5229b30d4e051ae5d62459b896c0fc6de6d91cd85941b482b09f21a73cbdd93a9479839f7241cd472dd1bdb48ba837d26cbb0dbd463d4b683b2d79c252e6399ebda51718f7b9cc8c5e0b271598faa4fa4374ad74cf02caea83ecf560499f36fd9eb259b7e5f974995b0f35e97ab1ff27d632095fac7dfaa3a0162d6c7f8e514b40409e849c8d8dd25263b28e299746145677c0283e1d361cd9a3b437b47d2c3d9189f6078a6308584b0d6e25fe888f1af040c72386f888fcf8381d5598823667093c7fc2629620af75f6ee405c01c2cfa624034db147da8604af335ab8e7aefe2e29a61e5ff86e8f1fa64ba42e2393bca526746258501c00c916fd1df9f660d04801465ae03f4de211613a4622b00ffddfe6633658059c2b8e06651b1a983a7a1b0c9ccd2f6ca02171f040d6fe625038e49023ef7000d6db50edbf55b6d8b14d4d349120ccabff10a7de15910cf05a65d42c27e882047a515e0ca222811a9996e655b4a61c24440071c9cb9c86492a7fb5205c364f094b4b020c3436d0e3ef7b0f13742838d6846a49591e9d4b6bd19c5444c7a1f037cb9c0f0ede80258bbc55dce79beb2d499142885a599486400aea31f823f75cecf7960038d24e11c639133ae9503acfb2694fb66d08535cd356584620b884f0c833209b9c9a49017ad3883d4bea1b7d3662b46f502287b0cbc68e0671caf54510b0e080d0f6a1c6e9668c4b6a6d5b32c9b256fec8610878531c6b9c01cfff4ac2ef81751db86d589ae661630081af3ee47c285c2c7059c74ee1ef6c92a6f48e6ca709cc0a08c735051cb30cc042cee3ce5242541b8c24683a46d039613d7a79fe12ddfd68bf7502a5192d08f67f94ab06455fa6c86c6e3eb59a39aad93745f90fc8200fec81bc46a6581f79eb1c1b84f3e050d59eecbe2f853a10e10711be03ccf9b56b1185f898f856d7686fb8753e4de663536ce282111ba5f6855a8233a21b1bf48490d09556741d34f081755dca75c76a159017063b53601a18830e5f95b4301226a5adf15135845a0a364d256f83ef03861a2a6107db5fc7f9f81470ab74aca9c8c9d43681c2ac89e2385eea59a41d61d221902581ba9241b2e5bc25a1435da4040e20d563cd8a3e44e0d7b1b9ccaf0ba7b1906a5a91432a9b25de04ccd7bc8f9c80e7af735d90eb777e306f9f2b8b04b63112e501bced50aa1b04588f6e4e83e46dc97a43b922c4bd8eb5b2988ab65b4ba75511e6c176b10f090652c3f737a7ee8b6661cb746190c5e07fa125331f9f07440335e0ba3061f860b5fb6242a62641f4c8fc433dc179619227503fcc7e6c8cf132081f6980a562f43c38d8c0df05a14b42e86de2fcc9a074efaa6259ba481846cf619b008f86150d368524e2dc582613745ecd14b251778dbc8fd35843203ee2f17734fa41145d7173878cd886c60a2fd310b40d79a4eb9f1dc1e235711fc79c96c19c6b3cdd86cd8779399cf0c5f16699113d8c7606439187dd0c5b4c16d84e420de3c5bd57885a29799589aee33762b1a23fd60ab86d48084c83e237613813c82ee0b2a8682da72d97761b6e90478732ae10cd9522661c91ed9f0ac8c808344b75be16833f43c83ac8fd43d828c17807b1b567db6a89a38a36cc32e62778bc3b5a47744e93669622772e1b7730e2ddda30499e95c92646054b4e87d758639118d78feaae20955a241db8f200b6e9d25df54534669045e129134abc7dfe46ef990498c214d1b121dcdef23eb3635b7216c974134dfca0cc57832a02d96d4c5cd19c9c142616018d571bde8eeba9322896cec0895b49801de1725b90b380e44fce39746ce4934a1fbcd91a6f9a36058961ef0a33c9a35508e02628aa2cd6a290d15ba908465893a98cc530849d646da0fbc5ce4648dccc826ac60b37899744684286a0a10840a112d1744943aef6141c2800f458aae3818322c81df9fb0d005e387e9eb68dc2ec3bc30495c37d932603a5c1e1bbf851359bcde45475b82c71544867a4e93d444c90a093210dd20f15a157c2f7246e36a7f1b9e646b70913ae29b3977bea31893e701381ba4d284cb11259d4af414e19ce129e9821c8abe00cc89e6ed3494a5df0711d7ecdd0c808d26652bb28eb26258d18ecdfd47c232f3411ccd4e5658393828edf472913c0d06fda3789d88fdebe66b35c1cd1b4e45731108824f290a6824df4cfc930c3aaa78f417e11b16fc877c90624fa9d80d41df60d21e4b62b8ff1bb9d426f05e8bb0c802681be0f3ce14196a759a798c02d0125357498034cd50106f9eaa1ca30418620d1bd638db8094e06c6f30e4d15a6b10b377728c9ebb216d9e05ede030fd54ae5e2242320899df1860c97c13a30e832627897028d167e435b2c27dfdd2144d9e07848f61255f02398692dda482a9902b1d133f84fd2553c6599b02f51510cc39f20e30ce9186403d6a095366019299dc4736503bdef905c171ad606dee7a3bb57b997d00a2d049204cb8d863d0ba1088685518b1a6296404370fc75880000dc29461c056698e31c75b842dd177fdf91eef88f569b168dd684ad2eec801b38f66483088ef21a00e4f1c8e4a4d2f6a7b8dc933d10e6ac67ef0dc70f7dfc30e1a1e3a5394fc82364ef1d12f17c559e3591b46c07d1704d229d10ee47019f200202ceb4166b31c6ba922687bdd9efa1f693b5df168594f19a99cf2c3aaa60547cb4b821109b66cc6f645d261dab82c1d356898e506490265323eb85e3c7733368f1b42214400f3906647f5ad9a19ceb906d8333d8387a7a6c23057e8a516b5fb181cc9527f088077f1f4468a78ef866ee31458c07b87f0af41860f5dd4e2e40b21ff983901737c40600cd00728f21d050a337189249d64d07c96281b82651fe4b98254ea226d313cc0196a2c7385aff23cd20841b528c16862062894774b8341030c5c98748359780ff65e19a0b3d12b855e368830ced361c238934b8ea4cc43a0768972ac9ab92c15695ce34e611320d4d6208636e58bf6d335618843f2565b393fa6df868b23c8d8bbd362c86ec9e1ec8ace0770c20271136a97ca82c0b228d13558a9d289d73fd591d5910e7380b746caee867f96283fcbeb9cf48b187ece11e63bf1291e68778034c8017e502809d5f9655eb61cb925e86748391ff6c992e247604ca6b2e7541d8d81283e89aa983235c9432329d2482ad624f724dcd559ce6c0688d50a9c640c212926ed0e0baa31f57fbbdcb35031e519e3538c8b1c8f9473f291acadac27fc373bb3cd2dc757ec980cd913097c36340a97685f670581d61989725376e48432ce10a32e9d4468c00e0118046e3320cb62d95b275ec1968a00e93581326d8e229cab2f285307cc27e197bb5c7e10821bca9a16ac27020f00cab1dec0208b540ece83d8e64ed85cfc22c400df924f5712ad21705e9dce1b8b0ce10624b50b039905575337c2b98e1bbf04298cf6e052a34075cc966fdd43219ba04dc15011b7ac6bae37435810ee204ef829a2d9a634af1091223e4a9a33e13f85a2ed27e18262beac048010969ea2543be58031fc4c6ef605b0f8ee36bdf8358d9726eb0384d08482e12a511b958c1ae3b2398edc661b552039d96838b23d129d17aa33222113648e46a02f8e499d842103e9b9a1b5630109bef948ce61654c04b0546cda064ac56fece9002adb5dee26a02419aabdeb5cf5e3378b4546852e2b185cbd9f32a4bf8adf37c1b35074cecae23b7902a85a7aa3fc118a46dbe6235620e71e67e202d098516e5c5218831dac8b25d00a40ef16e006a86e8881783f143f9104c8563100578cd111b13099ccfd806587fe861a247f82f702894cf8e82c5212019766130873f98863ed4879df2e8602924500144dccbf11904e0b91a54aa21d91c44d2715298f454e03e727108c9b82c45137bf42d1e0c73c05bd9c84b8177823c1e04f6177257a52ec482bb27d41ec720a6e112c6a8e6ee39902ad00c7bf9407506a0bd5c5b09a8e080d41c520642d460c28f998097074c87662c5588812468f1b4fd92abc151b71830640377d59056d05036b9b93bba28cb854b8a0897f27542e102f9c2e542ab907cdffd6c71563dd986d8b355d2b8907e3179d23d4abdeaf0bbbacd9786e19f9fed59a6fcb959da7decccc669bd09785e366cda219ce5de5d751c39d87df91b4f3c40c35c37eb360cf9ef7e4fdfbd0712759a30ec0d30497b8c89d39cfd4326b2b1404f20c773d6b93b06d93aa5f7c49b4b4ae3922d1932e74633c789cf9b6257358b9c42ba0e60b864185712310f84db9660d266f1884474f675d3aaac12f684141fea20bb83a219f6de83483264d2bfdc8692b4c754ed81a3f140c2953d5c63620f539e884b504a0c61c98744ec118439af2637e57ec5d16ed1a42d112dcc702695310ce9a7266c06d2eda2c40e72ab46c48fd618c33488a3b0f72ec249124ed33282497eb4dda78189c8405c32593d3cdd19ff59ba8d23af20997223011d40182fcd98acb8d000e91a1a938af0c0669e28523f582e1da2a45e6663c772414f6e41f10e164946f3263fd85557f992e7cad77ca06ceda9a3294a6efcf6c9efa968dfb9e9a2c14e7be8b10e8d61926881d1b93eb9ed33610b2255576be081be49bb1ed997d1b9b7f4bdff4f19a72cc7ab2733140fac31c52d115752c6c724a5f98572979ce2fc58bdbdf7484196fc64cc35e75c6b58ce800d5b116bccaa6fce3201c4a6920733450c62477b6c285f2238a05a7d36ac06dce7ca310cbbfd8a3b99f1cbd4779228f94d29947a657860b950a41df339e2eb54c330f9f96ce70d618b91cc996f00551e0c97aeb7cb52dc55808f552df2c8d0b1eff54b98019c645b2ec11ee81a622318b3fdc872162e49b3114377c53076c9aa66d6fb9dc4cdda4551611890c56b22b46184a306d587a3411e196ed6659d010dc4206757c121d904030331f9cd66c57be598345d2120582734eecaa292a522adae7e795668948deac3a6ea56dcd50c737f2c048327de41f5fedb3f52dd7050a5f708b80dd703a87947bbc608cc1fe9615122b8832e3a4f9e88bfc0cb24d52b7341fdf6cd22e839f4afc52f3f4f725ca4f2fa1f743b6ef121349cd1de7253520b88189294f348be80e14d93691792d9847b13339992fe26da7e186144cb667b055b002ef043b38a1e10a96dbf2789e648c5904c91fec19c6a2e339e5d563ce1a6d985640412f2532ae48a01f45b1febacc4568550fb1c74ed7237b8d0f670b339adfe0bf9a5736afb639c743f37e19bf364949ebd1b3694e244cdfb3b8cb0aed3d689835309a400784680c4bee83e18ae5c825c93354825adf3105280fc494ef00f5f7015d0fe10301139d8b37220702920e64430c08822e57b127bba715c8c10fa3023103e6b98a688c970d92f12fd85e10ea9405b20fd538b0ae22a85891ee71c60501dcf60e107724760d996093263f2794e84033f9b3008e46d58972dcdcc563372e48bba24283600d3d4ed0eb6359a758d0036c7a86349b106d11b18914c44de50075a80dc7fcf6418dc7d860863d835249b0eb17d95b073bc521b290e25d7af514213d27b05d4362cb88bece1d7e09475df827ca3983711d24d45ee9da1cef7d128e99035c036e13fb7d71c80e4734e3ca78ecad7e648d867d47b3da67a0cd0a68c393b41926ae571e59578a685523451f6682f70dbd535419346d51b1fd98534f20339af0dc88a6176b23b9d528b72833de97c55db0819947ca4b9af5c1bdbd4e9c81f43b9fffee82321c739af8b7e6701b05b056672d03a4cb1fec333e094fbdc663355338d05ee92769a7afa57ea82512cf1934e53feb1599d669026f79904d9296fbad9869f97755317560ec4514163dea441d512ca7ce06dd314ebae2a241faac83061388e14f946af25f8e514168bc5f4182c4eb72210d1de3cf2ea790f25fe44873c9bb089e2448aced6cd74474b6b21e5820c652319d16cc32d8c97738585f2f732e74f0be6198744e1d518e61ca858fe0ad826da7567a8ae8a9172704b00f368d04689e0ae42e693f763e80da95f6f9b15014b3723c57105c84f6139b4d49f26fa5f329f48ce5c73f75ba22876a61cef1af08a641134c129f8ac4ff08898549686b2288bb445f06eb7020ba4f400c1d384148ac0dc53f033877804874332aca19ed3a3bac3961225a10841f60f37b7270db721fa572bb29a64b1279633ecb000cc8be6ee911baf23c87f38e9ec2145b5971a28057aed372395c4497e15568269289c565286fc0edc07c13a83110f30d02f23f50ea0d6662324d626e6c581509e81c418a23c31f45c85c3c1ff6049c80f4d52498166c8d22738a98c4d9a7e6811b79c10261118e191d26cdb6a7f9218c9b536c8389df9646e77827a53d3619264af08f7cd17641f85cee1eb11090985a47ec110653821066e06e4c10ea86eb3f5ea2fc5beae1693ab09aa8e6a774eebf6739671e3bc67dcf65d25dfae9d9045d4b29a9ebd1543070ff9edfc96a34b3ea0d8267f825dc33e8fe8b32782cd3ae2827c539418146e872335e56b4e3132a8fa5d61435f69b9b99c3ee81d1b6bacc42dbbd372921471e8a8039b3184a267f7378aeacc823229c3ccae1f726c320cbee4e3b6e92449977c772a9f0e1d6c8cf39f4d50aee13671d5a4f6b469cf52f85ff4461d79afdfc8edd3075e4a57cc6f4316bbb488150ef8cb185fc0491f2d538dd887243d4bf20c0244affc340cce674562226c506098dfebf1305e4baaaf98344ab6e615339ea5a024533b99870f73f9a27147f5908ae23817cef42410036238d20e41333201464bc53c1ff1f68d9b3e5317b0089f845e715498104943415651f8e79664cf756179a72fcab2b43d04e15712883fc1cdbce2479b2885c34a823ea8b9844ec030e5e96ee87a87a0b781864701e7c4b8acece421433902f00aa04338ab8898e4d599592bcb224239081b1fc0642248972de91c7a69b97b5dca6df5d7bef1c07fdaf6f9f1b4fe8766a8b029feaddc70d312cd40aeb6a49db0c879e66cbf5295ffeacec739414567d710f50bf0054817a43e27388d967ea7749940ee9f18f199642ce323cbf414e89ff5251265d8dc667700658b60d7f718a5077c0bf1f98a392e3960ce459c7cfdf4a6b4429daa7ede9b6c38a1ac69a6e40b5342927a8d787b88b8065c9b54f0ee680c236f113d85de60b51b664f07492383808d5159e63c999098409c7558b5080294ee1529f6582ec2f61d5971c8aab339e3a3740ba0519461c19c3541d24f7cc34301a761cb2f25b5f5e2750b8c9a04636bd190a82f4b6eceb31d2698331e1518966e07319513cfe0fb3240dd18dd6f13645134ee7b6d76cbfd03bb7660b42a10b9a4a8820a3e24334a21668b408080170b131051d90c67b332ee3d968921c159ad0d77e06c0333688ce4d598089029cb887b077205a17d2bc0a61d8566e4907d4b92b59ab1441b79fe212a7e9783daad7c4214732cfb8594271f80775f6fa928398c1baa2e02f9a719f678d6c09ce18411efb6c9247dc6210fb0a71c5b34d062aae109405cf87f2fa9f2df26b58194898b34f74021cdfc2ef450ce393910c8c621bbfcf904086f80f15dbac6b223bdd4a64d074457ee1666340ddc19b9c52eece5be34f35fef13780588110e3fb519ac0bb00673b2b60fa9fc6f3c669dccee6a32c415606d0c50b8933d9e1e1199742f19d44f93163125aed70112533f4cc6e3a45ca560cd8241b536b294fccb206a79c2f918426c62bb80ca02c42a2845357a8c26eb189d5db183b21ab61f867d97f9da634a5ccd7107b1982e2026849bf99f756e4ea6ad98e3fd03317d87d6561c70cda444f22ff75ff309f8467892e949cb53bc13f6fbb70d4fc30c31be88d23dc71af7c37c4ebbd4fe38690a5d82f10218cb8a5c40e9669d526c1f60be4cee9d430a999655c4e20398dbf9194c60b7863e4034298cf18591422c81454b560410ccdbef2104b827ec6b751c31f652b66eb0001846ce71defa15fcaf81310d29e07eea3208139be4eb164039f5e8ee4431732cf09e31c118f885d00ef0609233cc9bf51662136c522ec68a47d22f42593b189db1f84aa8f772256b926c6e267288d9ee5be49770530ee731a5bf4f98e6eb7c9db48f083c1e507946d4809b66dff8cf3c284cfb938cb88f0d1bbd128879c817e59e40d02d4c63194dfcc33ffba31183f82cdf7ccb903dd699a359c198d37f918f01e38af4761715bf195c23db7659df54c6286614b9fd9c17d04b095b8bd2309277171a66eecb56bba35c70f93e91e389da7f01b23a49bb8259af4952a7cd5d9c338164c616648a5cc73307e8b034598a2827e633593d01c87d5f3a06dfe5424ef56330eab645502e59723f28c1a56787218e32458a55e13dc2e932485a43f4c2827ac324cd4c68810a233c7ac1659d2ad8d8b9e115b5d8586514720a95f03d036c82016bc584fecd00dbaccaf37fca941306a30d593180d8a9e1ce8a43df951f13037fa0d7c9f27abbe27ac7db6eb871af1c5475791ed2a150ace0a2cf06b85c966d19f1bc37827ad96a60b55be67c034e93265bee69724c2007a6c0c620958df48f04545ab24c22146ba39629dc330a34c194d805502b5c70a9b5376da9423885526219b91705c211c9ce4b041cea42ec201352ed06de499154ac94e40e6cc4dc163a1ac4c7f64130677308ff78f106f3dc12bbdfa3c783481b218af5a2388d0a97de664f31e625bea75a776db21b8cd94281bf0cc6b109d9d30d8e922423cd1275aa6bc7500cb8e65b7a2da2a62cd9e300820bff88264e3664108192a2e45cda59a08697cf567f45584151369a98854be2b770d1486e06c99d90e811cc6611691873751d5376270026dec7266b32a459ffe0d227fa6534448f48e8b0b020d725689346aaedb6e2b8da8021e904757a9505a87334639e151d443b2f66c7b56e6e1c8baafb2f18a641b34ac88d6e15f96bd83b20e37871bb96dd834c8faf7424f17015f496abc61ffb28a59dbb495e8a2c84fbc85a36bd8d39982b20b9840a032c9f98e088c9ceb1f378188e484da609ca214864d39791504d439ab7ba6f33f941a96ffa93696c71f253d72cc02e51b95e998cc54f0374362d9b8d826a8a5609a0aef2c127dfb006de33e5b3f94fc972a1bb7a3d3d6a5cceaed21e5c51dbbfdf9609dbb743ac58ecc5767a3137d5ff580d3b584570e7bf70de84e45c3b5c0fc844c5c442f2bad19265cc77278c3bd6402224bb4c4e8760c51e55d5f0ae06d14f08ee1e552248b30da7d895c91a7f9d2bd8180344809201ecc0f9a47d4ea122203c6590a1076191258326493a4a5a08846734510dfd8401a04cd3155d80451b88580aec6eef3208f1ccdccb244c94a6df9c468eb28c2d9ae62b90f9535f03681cc98dc54c0506d49305da870167b3f2d876793478a1e9b74e603491a49520d64ab3327faa292a30132afcedf046c88369c20653a190720ff3c993359c99937ad7fe439267441fd3cd79881862de7aa758bf2ee1df59bf4a76be174b01d26a98f42a7017409bee77084c10f894aa922dbb1c384bb2bf912897026dbff8a259f74e99a741f200a2dc26e71964a4b70850814f28204d27d7f857ee55c07f911d5ce06ad675928c9896b01f4d2c3bc60a33040c9293a3b4789387d8867e0361b3ddf2c481d33c98277d33a5018964ec1eb6023383df2164ebf9188a25668770a4306560e92f00b10d9086d47228cdd53052b4189c6ac3b405249ba46f00c47ba92f84dafaddd288e8d1005b37d385acc80d68f82bb3842c6678300404df75ea604a8406467c66d5b1051f3ca0351231c3807401638992625c49243b1a4feaac14877c41c846883e319709640e1acd1f06864c2b53b1c09900ee5780c4a892aed36c30190c82db61ec9ac19a63e2706198980e6997d8db884e0f8b6681231c807b37c1538bf4ffa1941aca98e22c256c7970ad4525341330108af1e30a1c489f8e31f6695b14626636339c21ae6efe3463a599068d01b21c0a68fa9650c16ec4946b89518304d86c31869ec518661d23f1abae81d8b7fe61fe0d83097683204a5842c8c01e993fb46182719dde483cb576d9bc5945e433299f69365c8421130e9702ca17c9580e07314d75652ddec0f817a04b88777dab0648421c74343aff248cea629938c2d872a649ff4ab694180f34b9a9a8af924433312b11dd0af2b71bf8cf12dc3259bef0c010be44695088c14421daef09c36d963a9bb8cf53861466db08c36ea6e949a0f847ca332c2d069e83e165758411b0b44490758d8a4d741703a1455cc0d7e1e84a891f70bb18237106f215613882cce88b75cf521e55f977b1910cd615f4762c0b9d23a083cd1a394f030a2721b25c4264d61638018a7ea6a66a11e22034a328d980c58221e5090708305887a7a655a67081fc41c648807147bc774d5c3c5c7a0f3cc126da3d369793580e65e050828f63ec61a91f60c73c66376b2e93e66d100c9bc5d0eea87f105ddc084307e1a97d03a4e1f28bb2184a4f3ab33ef8dcc1ea0945c999c4e413997930e0b6bb6e8b716ed4e7fad303abf104b997a8d37fa395320e1406cb030b39d1b2881754e6507649c06f5fc6ae71a6208170c3987c8531a0bd322861e2ac2b15fb2b50c5f730a83257d0732bbd467c727482e780ad874da414175452fd26c37c9b8565965f119133a938c8f2359596318c49052c2f3e83c022491c639d5201b4a56ebbda048496d599a3adf8865260e4cf2966230b380dde7ab626d4380a49a023b9bb1c80922e2618498154853613829fe46f92e1c32cf98780e2a130d8a264d314aafb9e1e81a268e508c432701c196cfa398c7d8021a13b2c03b4d5df5a4ee4b10b600e33c605a917d8c49e6fff7caaf4f7c9b1ec38a1b8a9a2368fbac186b79c517e0d28ecf8360811107ccef26096edd45308d491e502d7ee78b55c699e0a8166139942e52625b1af5cd30e496b12470a04ceb142b1a1c82962863bc040d64a73e031cf1b5d563350388a9004f6e03128c3c6236492297966668a092ccfa91ea16a79101ace0767015a6558ee8675733ac9607f02f0d4be7b8612ee5d32ccd5c71f21628ed86f6e33e9d441a2d0b7231b573cc546751fa2ccb4e2e726da4c3ff483a570b106e5ce22e0b5bcc8f85393063dcb3b686b42c7ce3c4a086632fd9898690232e2076107c0ef7da4f924ea22c98afab8083468f1bc3f80558940d8c316467c3718a01988908f639ec3c882929193e49fe048731d3848147694744daed58d91a249b18bb8f258624ac78175eb766f152d129ee44f91131c9fbc51fd17cc38664c3e03a2474478d660ba0cd5aefc8539aac91b3c12e096831b7e837421f34546ce980c8a169941fc281aa36f74c6317a9236577c87ee1b362ed1ae3e021eabf8cdc5fa3fa9330059833e992518ec3675d8319d1c67df24c211e40643fe098b0f4ee426e8ca2efe73424d4165798a6b617897a4fa0e0c724bc04c4ae23fa574cc9a50093c87e86da45813242d05348e567a8fb9f813536d0a6dae2387dba309802e0abb3ec80ab39d52432a1b9d7d24fda85635fec868933c0174726343feb631ecf03c457bc5331ac3ce263ebd018ca1635533f4508262f3923e8af8e49772c7d8941ef3473e510251ee2ae609848973d571973de58432c0405d947c883d4e8d33e51daec07712f65a44718a218c95eebdfa825982d4c26cb5313028c06df12a2fba98d521c72e59a5bc02b37e1fa84d91c6dcb06a99f806d1e718b2b9f43430f4184bdc776c10b404300fe49f2d919e266ba8e349be2472061ba026f48f02f3182aa8d9f0ed23450d0c62c8601177924c80a04c2ef3ccc69c5a009ab52d0ad152319d15c83659193256d92669b6a020c828650a704918c41f6047173744a9cdce31b0f48810ecb3c2b8d0c281e6c2019284cbecd3a8d94eb925e6317f3147a0e111e60168cafdc87f54e76d107653a7bf519a6ccd6d15ac2c6adae751bb8eec26e83d87f88f265a1ba4057a64093a66eae654100a31f07d08c020c62a217d698689a762030f5cb290b98ea2fb11e58da6c151c1245b32999756e70e34e21a2498fa1bdd2188501245ebb06485c54431ec401def53a824d16740ef1ee3829296a806623620792b194590143898fb517517ddea4550e0816385b0c63c88202beb2bc21be516bba6c90698d220b2cadae5136019eb249ca300ce6338d11fc16ea3396ae77c18e59e30c139230c71994ecf18299d1aa35b3480b65b48fc86e23369ab05fd1e65dd16218514201bd32e81d118d6065194fea333375668e26ac6e1f142d69f84793ef0951dc4ce03551b871fd224ddd85f28c85041500980ef975e01903906e234c4715038f8c0038a6fb9a9002c4bb211e6beaeb4e3d4024f871506a32080fb126327e85d1831cb3c329996ca1ef6e195c372613674e711953dc5c7128c0b069c16e9b903105ff678d6d3150ef36adb36808b9404431b65bb7bc028001da3d01242683aa86c4236af97382d9040ae5e13f5132d720ec46f186109c35cb2a4594c0e0cf7aef306a8967e62a0f907986479730dd14decb843c1a534502851759c6c0d0101a20b9b599252e4a80f358da6b87798d9c09c260cb1035d8a9173232adcc46d37b068193a8783ee36b3b5ebdca8d2a21ac3c0ac28432c31417a8ee9805b54cc2d401212076d91e4816708d38fc1351709153c583569f0b71cff9fea137011984a1eeffb19d22ea0771ee1da4f992663c62bc918f58f326721834ebd8a2413d8cfb663e712fb8d382ad92f0d550dfeb92211daaef1888414518b782660a20253936471d27ffa8145920637bbda12901cb2f70b307eefc46261bd184db242f7294c5d464083cd52851ae76c604998e2acaef103ff595412339c690b05a09b37022e82801310a20b087b97ed7f147be1d847cb816c3d5694f5a57f5b2772849b6434a054741744a09c6dde54613dce0058872cb3248fbfb8c38aed99f20e90718050fe418c11d35289942ec1e905cbf325cc23c15ba778f4061c13545f1c8cfd01739c3e8ac06ca29b830c835683c310e8fce6cd0124bd020c58946789185f8d741737c788b7423b2b1c56058acb73038946d0a4b3e85b8cdc822e38641ba75e845e129a96d0debb2e41a251716479d62d909871cda4e03dee8655a70f92989da75423833bde3156945264c2fb3036837d184ecbfcf26db21def42468e3688031419a1121fb04fb584515cbfe8c9aed3115f2c7fbec52621c3ffe9ec9173fbda181ca13e143a45844f2438df8ac2c5da832e33004e22caefc3f5861d557c783e90c2621163130bce217c1281bbfd592e544d860056b24dd36177b30840d100d9724eb3f20e199133fbeeba7f1de154154d90a208b3df5977195f94ece1900ab03586ba6c5a9333f3ae149e01419b74cd5c86c109bc5944fd27381b3f8a97a274c51cd58ae30ac083cf4c0443039d52f86f809a773c359e58f705f1c8988a3e517131496626da708e1995d0dbd709001a6a363ab71be04c18ce17e5ccc5d96d404c43b0ac42993401be85bf3741d601058e84758db842d1428a8d1578b24c41c220b86b24ad44415db78ae8def840c4c986aa5290249f3d94a864a783d5095c34c6f441bdade7967daba0ae1cb6a0192e6ceda4760f644908bebd18660a25a72a7b1a9142287c64fb1663c5bfc62c72a39bead00a8f8927953d2021855177303f7c71269b510758d53a6a94d7eb3f7414b34099b244ebd038c85c61f1ff576146e878329b1d08cb266ac4d6090737ee96829a0a87c51e5e1cea4faf9103d9bdc6dcf3c8134e40735e79625df205693fc36513f00f10e0595b5b83c36c8e36edb218c3fc267c91ed5ba432218a76bee4ad2a31a91c128c810938671004261b3bb01683bd6ae0e1870cf453abe07185782665df1192a9827597e9aa6f91bcd34e8d1e2194c53ee11f86c890ccd412bc5492682642040cf249c0751f0194cc7276d20a1c0f06eb11bb8e18e2d4a3f119857819b6b412b85502048a71aade92cf0137a0408d8229c441bb43f9be016f1e545aae464b98204a4ec5f1f6cb386680a6148925147b0e11c7026329f51728751e9062bfe266313c7ec08172187000156c5364e0b42e4a5d334b1e9c5d8f02939fa45c1364fdae6d513c59862eedccc4c830449ab0a59caae8f40bea8c15641778a1472702b0e65e208e726a748b39b9a6674778470015043df7004bd02c2d3ca1cd1ecc806347124b0c692449aa69eda0af6de661d0891c3a2292b6f4280661b12e590f942f30e40e7a6e24441efdd3548039599b7b4eb7477ab7ab82158c7c2ef13180f58260c1032f48b20639e508f00048025cf25415443ba1fa56cc5bd94d39ba588c6806a36ccb287107ed167ba50dd33759176a7bba2668b2809b63c8f48f640186bd9e681ca9356cfdc67ba31d90874f02a72c903df0fe714945791dd7deea9bcb30c0e64b1308f3dc83a9b7a2b6c9aee71c90d05d871ec887f88197ad58224d03b25dcb571783dc60b860d2287a44598690d5093986d9c37a4b90208e3463953b2093c343d0a881f8b680bd1603b46eaae48291010c51c4c0b3a9fdd005f89366d1410ca7f2e2db9a694a2c65721a046c67debf3d8543386038b69124d82258a3753e8f1c2ce023dd41dfb098869ff2b08465485b099698e26db32277d8c4c5ca7a89b8772063842c920849792ab314ac7530e4146e9cc1bf38e38b057095b93d71466dc058622dfe4329294b520f399979d04e15af9d5417276e7c500fdabcdcf22604982ea7f82054bbc1d860cdf213e01dace81277ab9b042672645e20dc23ae32ab5111967cc61423994c8ab6439e3badf4c7d8450b716fe0d69d391c0b5dfe51e6f1a99343f377bb9aac0abec95caf1619c2e50322a8cc26ee26ef4b5bcc6404ddfdda0d8b22f1d7297e19c43554549f5dad90a373c336ff07739763033da70ccd6f3d718641f8d0289250d930ebf4d2c127c22e27668ac8e966172ec53e6f8f5c1680334dc1dac182914ddbc2e0937810771fa92411591db9d4ec4196369ff88a3974275dff64a269e3dda0d4164b333ae7d860ec7a7c3ce1f629c906079616741e24523a0cf14e405c08490247cdb2289196f8926fe69b6208f4243741b2cb1c6ce61bd258e200ff0614b994086b827993b5491e244d512fc90a0ed326688d71c54eb7671100c811ff0c42e85da45c3590819b9cc60963ae519f86af1e168588ad44b3cf698968cef07765f9a5d0736925aa4c49996473bd77b17a6e23778ffba55bca14fabf51e83ee61a51aab91e587862032c8007e916c412cbccfe67ddf56acde24e44cdaa9b267662bc163d8f3c658edf8142ccf64dd5ea71b85ac1f733284fe6439270138be40d5bac5da0bebccd19db2f10872dcab563b6e50f846789764f395660b78a704d9ce0cfbcdbaaf98642e159f25dcbdb3a893e489b3c6891c7ed38414d37b413254a8dc16db6107d92204ce0013fca161138a9238df98b32e189e13a20d70375fccbcc3d4247988e20afb32358b70e3ade7cfb99e0da4269ae23453903cd616197231eb6e019028864a6344133cb4cf5ee087699b20d050382a1b413c8485f7c29cc58764604351ea11e65862a2fb0c0c062160b987cf928200553dc8a3065cde184050919323020840e5ecfd7b815cc0c47dea00c9236a8e627d5d6446a0f2016b9268d89fe9a6da9b0b86d419249c4242818b619b2cd12460419093a4b52eeef353303c61e6f0681764cddf631ca34c8eb2b41ac22a41c9c30d73eab8c68f231c1b0301fdb73b6396510cb34caa7d24835e4c515400d320f77820733d64f30e9463a2375c50d1dfcc1202c12aa4d50f22df71eb31191d89ae0deb7179b24ec91a26c5dbfcc3a24e709236193e51c33081893ce9666f925e09630e4d5014c3b96c20be42129aceef12d7f70470dc04a2f954cda054afb1a555e25dd11e712a3aaa56cce1dac2ec504d42e32cef9cfef711fa504403c9a2d995cc21771663bf83f9e407a567e5b0a2fbf3c70c32d6c7e67a9b8508c6fce211b6cdd10ef1573cf8ec54c71e25191c883b4fdcb18d3ff1784d392ccdd4e65a349bb8fdaebe76558064f867c8d2e425d32f51b5115e588d47ac0793956fdff4cf3136c6a8cdd47b37dd9fac1bbe689b6c89aa335ad3e6861068b67a78e1d8168e9672b57f845c68a115a3ae63c45f13c4cd154d9a030a33b0cd460d63749c28cc19b948b3fc364d3e4f216fd44c03e4ea856b0ee460dbb6688e481162d54cc70923f001ec4825f230e81a119e7e69be292405143c0df44006326e96b2c1a08c155409f13049dae5e9330d54a9700d168d991cdeda9c1b5f0e6fafe85391b18af107c8539c1c2e280632615961913afcf6ade259d25d11b26d0e8206b225de81ce983be76947cf467801a713f16c73e239309a4dfa1e7e34b1014cc6a71161605ad8b709be89b696d621a2b557847b4cb7c3c86d4f43ecd2da0a2fff7ee365cb9a50c6f872a5b40bbb3718790ffc0c31841e3d9f9cf469e504e5d3c53660cf83bd4582e68d383db053448a222c19ae789bfa558b6ddbebe578537d8285404b6602af8c30b1a0551cf588efe677ef9181c081e3203b81a89ba0b08b612e3bb00625b2fbc93e61b2350ee882aa5381bbdde847235c2b3ee308156bcf129addce30007ca802c9642e7794042f0ce9f893c63caa48936d2faaf5dd9f719e2cba0a710ed0c4b8e1b600bb0ac88a6065166382235c48e354b1b29be06c4b9ffed53c50d1429519dea59422e8bf0dfee31bad077c58a29fd7a3467ff663b97c4d1251445adfed3e3ef0138df685d8f1356a1e33a180718e5367a8e024f3fc69e716dc5635c976831a57486623e45885f96f87638601dc7e45f3508649aa6eb26f27e918ebcd6cc59db75f78028873def416b5d720bb84bf27717238326ac60197464c20a16ec34f3984def64a104912a443489235fac24c0a6e8c3d0c81904df39388d5e2a7c55e771175e8a5e2890fb29854d01bb8390bbe570d34f4904d942827112b4ed85e0d6629b28d79c510629c518d2fc77f9346f8ecd3556179adb8ffcfda5fb80d57b202e8980fcc6b641e964a8d2b4c87851f54c2aec96a5188f865f76b04300ff186653bd271d3b1c40969c1986640b324dcd1aca1b63041d448da2cdf327584af0cc53fec030ac4db811e79d05dbef5107c2904ac5ec65cf9d090f1ca8ba450607f4e68e7195616b380b70138d3e09117341c504d28aa344a8d59d67e03fd0fef0c62fe72e2b10e8c36a6ff0988c612f2a973958c76c62926d0f10e08cb0661cb0ad295b44938823a92cc194130d55e74db644d9deb6e2042c82174ea85e5f214c95cf0a71643db1ec46be71cbcb268452863003f5b984a861541899df622e2148b7882d9d76164ea1c2176ad93c460a160f99e5984b4e75135403131988640310ba5ef4e651ea43b08e6e221e3a8ec55f63602d0b20904e34d39e3cc4bcea9c22de9844cf22c499b64a8c6e79231469531b62b3f59d104ff0737589120972b5f2d9ef11d9558a343a98b1a0f696e07710dccea07c9060cf015c3087ca89f00c8772e9ac2c462c3153369c880e20ee9c61df9fe6161ae332f662d36299bc3d5582514d3f89b5e54e1d41aa6dc45a16003b9a7a680e8f1a241792768d7b81097900813772ba24c5dc74c0112e9db9409d075899207c1ba8abdc1c2ea579193416a0e42b592e65c3f4e87790c20ba20875f5bb12de53c63cd7674b9287b3eda29aadc6ae360dd547d5fdcfe19361dedb547912e95b6764cca0b82f39634b686b92de9e3fc54db149b53fc3f248bd7a407eb2e192937e8bdd5529dc5e403dfbb0628398e5da5085788ac8e05e6c9b0814de3c7101ea9007679f8b36b8f26baa0e8bdb32887e0714f3df702ed2d5922980356be379b999fba734741c630cc66a3093bc729cced85ef39cb83ec1b38419857c0795553338c9e26074ad8fcbe45cc1c35ac2ae9dd430e3aee4ea676e353c16af1cc593bd879c1c9b827d41239f5b361dcd9771c5d62537d0b559e2dc706718e0b8f0e519b77acb085e0331244cf746032cacfb5e4c5dc8918215c950237219c29503cc57a6730550690870cfb84695a2245a7bcc99558ae713898c6ef6276689f9cf28f20699907d0414009d19c9f4aac852668c1726ceb405072131b4436a53c05052609b3a80eb1a30a7f449081c460f76dbb18c8aeaad1d9bb8c784630211b58116f1c04c1d6ab01127388bf88db041d97a33f1da44b1ea6d109f58cf20f8de56c7a868d5339b9bcb1241141bb2f0437ca3c9887e045ed11298acae8e3ea5347b21fb454d2012f98b94ef3cc38665e121a9cca2d81d6618b271aa7e64b1c030adb064ca60a8d2476d7966487891f67e4dc52c25f309cabc31350081dbc7457b61b41a8a17fafcb94ae78f3fcf2953efde04fce73169fa7be972491ca3de5fd417fd1c4fa7240bc8084418e62e6b4bdc820471fbe02208facfcd3896f0de0632bf2b4bfb8c0ff76449bd6d8e6e66bc9a0d5047a836288d63e277ba2481827d4da969b957d802a9f9939ad9a7629122c36cf140f2b2a9e907717ea41e92220c44ca89e91654c803d39109d304f41ce1c3bda59a2a8fa803ac5851e213fe318e6c9542660f13cdb6e21b213da88226e47027111dc34846801302d20f80e98ee1e6044c0e352189b36ed9291db58c5ec1f325b1145c04913e032098625ef621b40fb8838161233a7f426d325f819499a6784390a93f004ac76e1d26666cef3d299e6ce42559b37e006034cb2362eeaa1f0153a08b3cb987754850b08fb6ee007804c99a28e384cd043167fe53f536dbede201571a45cf1e8dbf310140c44678ff1370970af664b52a07c0c7c11183b441d86c3754fd4e7c426e48fd158fa0f7b8200a01f230916e89bc8ede8b67e11007c0cb40ee032c4212b80d6489d8a84c37f3d7b964c1e617793629a938290a550d1be6fc0d2db3834ede8de1d3f469ac701e243b6a203ff47328bc6944f63e31092a3c00a047138056a65c4bafa09bfba09421cba4d9019b4442f4cc984471d18955dd627c3c633ae5494a246e0a897c6a6c6d93541e58664272ab3052126852759f1498afaa757ea0b08a41546fbcc1e666cbd6811071cd1ea7f0898801166896803a933e2c1de04f04b26530a738a7d9877a28c3305981466230ad01b562700250fba8cc7b5cc40910e58726c5009018ac5503871da59dc45732c1b22690eb8f5d87acf2b0e9857e0fa1282ff066e2188d0e4746fb76c68a92c6d72bd25a0e3a26e69081cae52b26ef8c6f8a7e0a56139da147a93e1688842c827cb9bba94242255c33b07bcf1c79f4811278418b339d39ec527114112706e22d81c55b30dd51cedbe0691d5f3c110841ac5aed0507aa331fc9a0c8a00c136bccc918308384c13f235b96549b22d4136786438e64db364d9cddd712335833b4e888a4155d13cee26eb2709f06756c61a211b0e864ae994b25528fc5e537c58920665cb5e9f90e4485c2eeda7d0a946a2a2bcf03842ea33a03d1a5882c34e43a057562e718934d1bec547fb1fb836ee60a332191418125b279926ce2ea337335229c299d26645156cde2484abaa21904b34b318de1b1cfd976a5f19ea89f884db13c8e51e5fc308c9ec6583b2391c52e170f32dd2632cf289d0d97483aaf41b3d3eb0f85c2f76510e0ee024ba41f9ed5e36451923da51c44c566c075b54c2d3e3953e0c0a651cc53848eb87fd9a15527765cf56eaa82360bf645709badda34c1311958df7d416440b606e46c70d41ff0dc3a0e6e7286758d55431e33995c6c99f2cc7f064eab716db032dd0bceaf11192ce250e7a29bd101605f25a05460e260863746cc4a895dc2b5368288cf2d4312f10f2fa55fcaa4bc82be052a5b84d94de433f1b80acc5cb8742364c48774c52930c8d966c1a4ee8496108da8039d24da71a66601acd1c62113e75bff9ce2483858b2ab9a7f154a390fa24ed1b11dcd6104dc3b33194bccd1d73e1172ed90bcd3843ce6d4f6e4724a10c724732fe99b986a86b1699bba2f87ba5d6f4a065a4446ba195294c9c3b9d333c098ceb37400790e446e0815ce2dcdcd4168b1541864968a533a8f9604cae0b1099b46f82b47c5c1e8d2e63a82488ce2a443728e1ed33ce2567da28ae86332f1b3043e06631a339d778fbe8b74403ef92493a891b28ec16336b156cdc5ae977411c8c274ee095dd3f38c4f486b9800448466eb8e3fcebc54909139966400dfb78158e9e23cb1bb0d113c8b185192d6069ee7761f8cc0438238a309b7666e0e7156f06184ece7f7e0993889ae23171360bbc07567cb16d5d4cf0011a2ccb78e174333d32898d0c7ed027c8c8a737ba20ed12160b826c197fa4c1aa368b465cc45a860db888946fd8dcb4fdcdd6c12a4195a948ec71d403cf5880f433833aed3eeded71a1985d880a46a0354754564a01a163df7445e5719910ec1dd534113639cbba75cf7
private def rightMask : ℕ := 0x4200020000090000000000000000000000008084200000080000040040000200000040000040000000000080000008000400000068400000010000000000000000041000000004002000000001000000041000000000000000000000800400100080000000000000000000000000000000000000000000200000000000004000000000000000000080000020008000000040000000000000410000000001080000000000200000000000800000000000000020000000010000800000000000080000820000000000000000000000000000800008000000000000020020000800004000000800400000080000000000000000000840040040002000020002000000004000004000000000000000000001000800000000000000002000000004000000000000080080004800000004000000000000000040200000002000000000000000041004080000401c0040000000000000000000002000000000200000000800000000004000000000000000400001900000000000000200000000000000000000000000001000000000000000000000000000000000000002000000000000001000000080000000000020000400800000000000002000000000000800000000200004000000000000000000000000000002000000001000001000000000000010000000000010000000019000000000000100000000000000200000000000000000000100000000200120000000000000000000000000000080000000004840000000000400000000000000000000000001000020000000000020000000000000002200000800000000000000108000000000000000000800000100020400000000000000000000000020008000040000004000000400000000000000000000000000000000000000000000000000000000000000000000000000000002000000800020000200010000001000000000000000200000000002000000000008020080000400000000000000000100000001000000002004000000000000000200000000000404000000001001000020000000000000004200000002000000001200040000000000000000004005004004000000020000002000000000000000000000000000000000000000000002000000000000000000800000000020810000020000000000000000200100100000000800000040000000008200000000000004000000008000000000000008000000040000000000000100000000000008000000000000000000022000000000000800000000000020000000800000000002000100000100000000000040000000a00000000080000000000000000000000104004000000000000000000000408000000000000000010000000400400000822000000000000000000000000000000000000000020820110000000000000000000000000000003040000000000060810001100000086000000000000000000000000000000000004000000000000000000010000000000080080000000000000000400000000000800002000080400000000020004000400000000000000000000040000200002080000000010001000000000000000000440000000000000000000000000000000000010000000000040000000000000000000208000000000000000000000000000200000000002000000000000000200000000001000000000000000000008004004000000200000000000000100000020000010000000000000000200000000000000080000000000000000000040000800000000000000000000000000000000000000000000001000000102000000000000000000000000000400000000000080000000000010000000000020000000180000200010000000000000004000000100002000000000100800020200000000000002200000000400000000200000000000020000000000200010000002080000004000000000800000000800000040000000000000000000008000000000100000000000000000000000008000000000001100004000000008000000000000000000001000080020000000000001a00002000000202001000000000400000000010000000000000000000004000000000000000000000000000000000000000008000000000010000800000008800000000000000000000010001084000402000000000000008010000000000000000000000000002000000000801000000040000004000000000000801000000000010000000000000000000000000000000100008000000010000010000000200008002004008000000010000100000020000000000020000014012000100000000000000000000004100000000000000001000401000000004800000800000000000000000040000000400000000004000000000000000000002000000000020000000400000080000000200000008000000002000004000000000000000002000000900004012000000000000000000000000200000a0000000000100040000000002000000000000000000000000000000800100000000000000000004000000000004010000000800000000000009800000010000000000000100000000000004000000000000000020000004200000000000010000000000800040000000000400000020022080000000000000000000000000000280000802000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000040000000008200000000000040000000200000000000000000000000080000000002000808000000000004000000020000000001000000000000000000800000004000000000000010000001000002000000080002002000000000000000000000000000000001000000100000000000000000000000001000000000000000004002020000000800000000000810000000000000000000000000100030008010000000000000048000000000008000002000000080400000000000000000000000000000800000000000000000000000000014000000000000020000000000000000000000000000008000000000000000050000010000000200000000000000040000000800000000000000004000200000104020000000000010001000010000000000000004000000000400a00000000200000100000000000000000000000000000000020000000000000400000200100000400030000040000000020000000000000000080000000000101020000000000000000420000000000001800000100000000400000000000000000000000840000000000040080000000000000010010400000000000000000000001000000000000100000000000000000000000200010000000000001000000000040000000001000000000000000010000000000000000002600000000000400000000008000000000000000000000080000000008000000004000000000000000000000000040000000000020000010000002000001200080000000040000040000004800000000001004000000000004000000000001000000000040080008100000100000000000000004000000000000000400000080000000000000000000000000000000200000000000000000000000010000001000000000000000000000000000000804000000004000000000021401000000200000000000800000000040000008000800000000400002000000800000000010000000000000000000000002000000000000000080004004000000000400000100100000200000000000000000000004000002000001100000040000000000000000001000004000000000000020002100000000100040000000000000000000000000020004400802001000400080000000000100040000000000000008000002822010000000000008000000000001000000000100000000200020000000000200000000400000000000080020000000000000200048000000000010000000000000000000000000000000000060000000000008000000000001000000008000080000000000848000001000000000000010000000200000000000000000000000080004204000048000000400080024000100002000000000000080000000000040000020000800000000000804000200000010000008000000000000002000000000000000000000200004080000008409000000c0002000000000000400000800000000000000000000000000000000000000000000040200000040000000080400008000004000000000000000000000000000000000000000000000000800000000000020008000000000000000000102000400008000000000000000000000002080000000000080000040000080000000000000000000000000000441000401000000000000000000000000000000000000200800000000800800000000000000000000000000000000000008000001000000000000200800000100000800000000000000800000000800000000000000000020000400000040000008008000000800100008040000020000010400010000080000440942200000000008000000000000000000000024000000100006000000010000020004000000000008000800400000000000080000000000080000000001000000000000000000100008000000000002000880040000000002000000020000040000000000000000000000000000000000080000000008800004000000000000000002000081000000020000001004080000008000000000200000000000040000080000000440000800000000000000000001000400010000000000000000000000000000000000020000100800000000000000040000002000900004400000000000002200000000000000000000000000004000000000000000008000010000000000040000000000000000000000000000000080000000000000020000000000000000002010000000000000000000000000000010000000000004000000000000000000000240000000000080000000000400000040000000000020000000040002014000000100000000000000080002000008000000110000000000000000000000000000000004000000000000000060000000000200200400000804000000100000000000800000000000000100000000000000000400000000000000000000000000014000000000100000000000000000100000000000020080000000000200008002000004000000000000100000000000000000000000000000000000010000000000000000000000000000100000000000010400000800000000000000a000200000000000810000000000200000000000020000000000000000400000000000001001000000000000000100000000000100000000000200000010000000000000000800200000000480040000008000000020800004002000000002000000000000002000014200000000000000000000000000000000000000040100200000480000000800000000000200001200002000000100400000000000000000010000000080002000010000000000000000000000000000001000000100080000020000000000000000000000000000000000308000000000100000000004100000000000000000000000000000001200004000100000000002000101010000000008000048000000000000400000000000000040000800000000000000008000401000100000000000000000010000000000000000080000080080003000000000000108000000000000102000000000000000000040000000000000100000000000021000000000002010000000040020008000000000000800000400000000000000000000000000000000000004000a084000000000800000200000180000000008020200000000c00400010000000010000008000082200001000060000000080000000200000000000000800000040200100000000000000005000000000000000000006000000000000020020000c0000008000000000001080000000000020004810000000402008000000008008000000000002000000000002000000000000008000000400000000000000000020000000000000001000000000000004880000000001800000000000000000000080000000000000000100010000100000080000000000000000000000000100000000000000000000000400000602204000800000000000000000000000000002000000000000000000400000000000000000100200000000100000000000000000000040002800000000000000000000000000000400800808000000000020000040018080000000000800008800010100000000000000801000000002000002004000000000040000400000082000000000000230000000000040000000000000000000002000000000000000000000001000000000000000800000000000000000000000000000080000006000080000010000000008044000100000000000020000000000000800000000008000000000000000000008001040000000001100400000000420000000000080004000000000102000000000000000008200000000000150020020000400001000840000000000000008000000000000000000200a00040000004000020200004000000100040000000000000000000000000000010000000000000000000000000000000080000040000001000080000002000000000000008001000010000000000080000000000000080000100000000400001000000000008000000000000820000000400004000010000000080000000000004000000400001000000100010000000000001000000200800000000000000002000080000000020000000000400200000000008000000000000002000000400000020000000020020000000000400400000000000900000000010000000000000000000000000000000000000000000000000000000040000000000020000600000000000002000000010100020000001000000240000000080200100000000000000000000040000000000008000000000200000400000100048020000000000000000000000000004000000000000010000000000002000000000002000000000000220000000000a00080000010000000000000000020000000000000000804040400000104000440200000000000000000000200000000000004000020008008000000080000000000010000002000000000040200801000000000004000010000080010800008000202000400000001200000000000000000000000001120100002008000018000040000000000000000000000d00000000000000000000000000000000300000000000000001000000000008000000000000000008000000000000000000000000000000000040000080040000000000000000000000000000000000000000004000000030000000000000000200000000000000000000000000000000002104080000000000200000000020004000000008000000000000000000000000000000000000000000000000000000400000040080000000000000000000000080100000000008000000000000002002008000001000000000800000060000000000000400402200000000000000000000010000110000000000020000000000000001000000000200000400000000000100081002100000000400000000000000000000020000100000000000000001100000000200000080000008000000000000408000000000000000000000000000000000000000000000200008000000000000200000000000000080020000000200000000000000000000000000000000002000000000400400000010000040000000000000000000000000080000000008200000000000020000200000000000200000000004000000000000400000000000200000008000004000010040000000000000040040010020000000000002000000000000000100000000000400c0000000000000020000000000040000000004000820000000000000000010004000000000000000000000000000000000000040040000000000000000000000000000000200008004000000000480000000000000001010000000000000000000000000000000000000000000000000000200000000001000000000200000000200000000000010000001000000002001100000000000000000000000000000000010002000000000000800000000040000000000042000401000040000000000000000000000000020000000000000000000000000004000000000000000000000000000801008000000000810000000100000000004008000000000000000100400000000200000000820000000000800008008000400000000100000020000000000000000000000000021000000000000002000040400000200000040000020000000000000000000000400000000800000000000048100004000000400000000000000000000220000400080004800000000000100010000000000001000000002000000000020100000000000000200000800000008000800000000000000000000000000000000000000000020010000000000000000000000000000101000000000000000000c00000000008000000002000400000000000000000000800000000000000000001000800044000001000000000000200000000000100008000020000000000000200000000000008400089000000000000000012200000000000800100000010000000000000800000000102000000000000100000000008000000800000004000000800000000001000080202080084000000000820a00000000004040004000000000000000000000008020000000000008001000000100000000000000000004000000000808000010000000020000000002000080008000002080000000000000000000000000000000000000000000000000000000000000410000000000000000000000020000200000100000000000001000000000000200000208000000000000080000000800000200000000000000000402044001000000000000000200008000008000100000001000000400000000000080020000000200000000000000020040000003000000240002020000001000000000000000000000000000000000000000004000000400000000000000000400000000000000000000001000200000251002004000404000000000000400000010200000400000000000002000060000000000020000100000000000000004000000000400000100000000000000000000002000000000400240400000000000200000000010100800000080000100000c0000000020000000000000000200000000000000000000000000000000000400000000002041000000000000000000000000000000000000400000010040000000000000000000000000000000004000000000000080000000000000000000100000000000000000000000000000400000000004000000000000001001000010000001000040420080000004000000000100000020200000000000002002000000012000800000000600000000000000000000010000000000000000000800000000100000000000000002881020000000000000000000000000000000010000010000402004000000000000000000400001002000000000000000000000000200002000000000800008201000100001000000000000000000000000000100000020000010000100002002001000c0000000008008000002000000000000808000400000006100040000000000000000220000003000000000000010002000800000001000000100000040000010006002000000000000000100000000000000000000000200000000004000000000000000000000002000100008000000000000000102000000000800000840000000000000000000020000000402000004000000000000000000180880000000000000220000000000000000000000000000001000008000004000000000000000000000400000000000000000008000002000000000200000000000000800000000000400083000090400000000000000000100000000000000000000000000020000000200000000000000000000c0041000000000000000000000000400000000000000000000000400000000000200080008000000000000082000000000000000020000000200010000000000001000000000000000080000000000000000000008000008000000008000020000100080004000000000080000000000200000010000000002000000200000000000000000000000000000000020001000000000000000000000000000000040000000001000000000200000800000000000000000000000002400000000004000008000000000004000000000010000000200200010000000000001000000800202000000000001001000000000000000000010000000000000000000080000200000010000000000000000000008000800000000000200000100000000000000000100000000000000000000000000000000000000000000040000000000000000000000000000000000000000200000400000400000000000000000000000000544400801000000000000000000000400000000004000000008000000000000000000000002000000200000000000000000080100400000000008048000000000840000800000002008102080000000000000000001000000000000000004010000000002000000000000001000000004000000008000030000000000000200008000000000000000000000400008000000000000000000000218000000110000000100100202000040010000000000000000000005800080000000000000000010000000400000040000000000001000000000800000000000000008000000100000000080000000001000002000100000000000000000000010000000800000010000000000000000000000000000004000000008000000100000000000020000000000000000000000000100000000000000000000000002000000000200080000000080000100001010000000000000002000000000100000400020008001000000000000000000000000000008000080000020001000002000000000000000020010008000000000000000400000000000800200000000002000000000000400000000000000000000000000020202000000000000000000000000000000440000000800000000000000000000000020000800000000000000400020102000000004000010000014000020000104000000020400000000000000000000800000000000042000000000000009000001000001000000001010800000040000400000000000000000000001000400000000000000000000000040000000000000000000000000000010000000000000000000000000a0c03600000800000000000000000000000004000000000000000000040000000100100000008002000000000000000000100000000000010000004004000000000400000080000000000000002020001001000800000000000000000000000000000000101000000020000000000000100000800000000000800000000800000000000000004000800000002010000000000000040000000000000000000000400000800001000000000000000000800000000000000000000000800000000000000000004000000000000000000000000000000000004000000000100400000000000000000000000000000000000000000000000000000000000004000000010000000000000000000000000000000001000000000000000000000400400000000000000000000000000000000000000400010000000000000200800000800200000400000002000000000000000000000040000008400000000000000000008000000000000000400000080000000000002000000000400000200000000000020000000020100000000000000000002400008000000020000000080000000040000000200000000000000000000000000000000000400080000000400012000000480300000000000900000000000000000000000001001000000000000000000080000040000000000000800000000000000000105000000000000000000000000000000000000000000000004000200000000000000000040002010000201400000000040000000000000000000020000000000000000000000030000000000000100000008000000900000000000000000000000020000000000000000000000000000010000000000000000000080200000004042000010000000020000000000010004000000800200000100000000400040010000000000000001000000010000000000000000000008010000000020000000008000000000000000880000000000000000000000000000000000000000008000000000080000000000000004000000000000000000000010000020000000000000000000000400000000040000000000000000000000000000200200100000024040000000000000000200000420000000000000000000000000000020000000000000000000200004000000000000000000000000080000000080000010000100000000000008000000000000000000000000002000200000000000000000000000000000000000020200000000500000010000c020000000000000400000000400000000000000000000000400000010000000000000000000100800004000000000000000000002000000000800800000000000000000000410080000000008008000000000000000200000000000000000000880000000081800001000000000000200000000100000002000000000000000004000800000000000042000000000000400000000000000040000000000000001000000000200000000001000200000000400000000200000000000000000000001000000000000000010000000008000000000000800000000000000000000200000000002001000000000000000000000000000000000000000000000000000001000000000000000000000002000000000040000002000000000020001000100000000800000000000000000000000000008000000000000000000000200000000000000000000000000000000000040000000000000000000000000800000001000000000000000000000000000100000000000000000000000000000000000000000000000008000000000000080000000810000000000800000004000000000100000000000000000000000000000040800000000008000040000200000100000000000000000400000080000001000000000000000000010000000000100020a00000000000000001010000400000000828000000000004000400000000000000000010000001000000000000001000000000002100000000000008001001000001000000000404000000000000000000000000000000008000820010040000000000200100080000000000000000000000000800000000000000000000000080000000000005008000000000000000000004000a10000004010000000000000000002000000400000000100080000000000000000000200000000000000002000000000000400a000400000020000000000000000000000000000000000000801000000000000000000000000000000400000008000000000800800000004000300000004000000000000000090000000000200000080400000000002008000000000004000a080000000000000080040000001004840000200000080000000000000000000000000000001100000000800000080088000240000100000000000000800000000040000000000000000000000000000080000000000008204050001000000000000000008000040020000000000001400000020000000000000000000000040080000200000100000000008000000000000001000010000000000020000010008000000000000000200000000080400000200000000000000010000002040000001001000000000000000000000000008200800000600000000000000000002000000000000000000000000000020008000200000000400000800001200000100000008104000000000000900020080000000000000000000000000002000000002000000000040000000040004100010000180000000000022000c000000000002000000000040200000000000000000040000000044000000010000000000000000000000000400000000000000000000001200004000040000100004000000000008008000000200001000000000000000110000000000000000000000000000000000000200000000004000001000000000000000000000000000200000000000800020000000000000000000000020000000100000000000000840000000000000000000000000400000000102000040800000080000000000000000000000100000100084000000000001000000100000000010000000020000000020002000000002000008000002000040000000000000000000000000000000020410100000100000000000000008000000000000008000000000000004000000000000010000000008003000040000000000041000000000000000000000000008000000010000000100000000000000000000000004000000000000000000000400000000000000004080000000000400000020000000001080000000000000000000001000000400000000000000000000000100000000000000000000000140100080800000000200000000000000000100000000000000000000000000000080000001040000100000000000000000000000000000000000100000000000000400000000001000000000000000000004000000000000000000000400000000010000000400000020000000001000020000000000000800000000000000000000000000800000000800000000008000000000000000000000000000000000000080000080000000000000400000000000000000000000000000002030080400000000000408000000000000000000000400000000000000000000010004000000000000008000000000000000000000000000000020000010100000008000080000000000000008241000000000000000000002000000000000003000000001000000000000010010000000800000000000000000000002040000000000000000000100000000000000000000101401000000000200048000000100000000000000000000000000000000020000000200009000000000001000000000000000000000000008000000000000000000000000040104000100000004002000000000400400100000000000000000000000000000000400000000000080000000200000000001000040001000000120000420200000800000000c0000000000010000000400000000000040000008008002000000000002000080000000000000000800000000000000080040004000000000000200000210200008000000000002000000000000000002000000000000001040010000000080000404000000000000001000000002000000000000000000000002040000000800000008000004004000010000000000000000000000000000810000001004000000000002000000000000000040000000000000400000100000000000400000000000000010400400000000000000000001002004000000000000040000000000010000000010000020000000000000000000080000000000000004404000004800000000000040000000000000000000000000080020000010008000001020201001000040000000001000000000002000000000040c400000000000000000000000002000000001000000010000080000000040000000000000000408000000400000000020010000000042000000880001100000000000020000008000000000000000000000000000000000080000002000000000000000000100000000000000000020000000000000000000000000000000000000000000000000000000000010001000000000004000000000800000004000080000000000800800000000800000200000000000000000000000040000020000000040100000008000040400000000000000000004004000000000000000100000000000010000000000000009000000000100000000000000000000000000000000000000000004000000000000000000000008100000000020000040000000020000000004001000000000400000080000000008000020000010200000000000000044000004800000000000000000000800000000000800040002000000000002200000000000000000000000000000000000000000000000040000010080400000000040000000000028000000000000000000000220008000000000080000000500010000000001000000022000000000400000000010000000000001000000000000000020000000000000100100000000000000000000000000000000000000000000000001000081000005000100000800000000000020208000000004200000000080400000000000000000000000100000000000000000000100000000000000000000000220002010000220001000000000000000020000000002000000000000400000000000020000000100000080000008000000000000000000400000000100000000002040080000000000004000000000000000000002000001004000000000000020000010000000000000000008000000000080010000000002000000000004000000000000000000000800000200000000080000000000400240080008000020000000000000000000000000000000404000000000000000000000001005000000000000208000200000000000200000000000000000000000000000000000000040002000009000400000000000000000000000000000000000000002000000000000000000000000000000000000000000000000801000000000000010000001000000000000004020000000000000008010000008000200000800800000000000000000008000000080000000000000000000000000000010200000400000200000000000000000000000440000000000000000000000200000000000000000000040002000002000004200100000020000000810000000000000000000002000040000030000000000000180002000000000000000000000000000000000004000000000000000000000000000040004000100000000000000000004000000000000000000100000000000000001000010200000400000080001000000000000000000408101000000000000080000000000000181000000400000000000000000000000008000000400000000000002000000010000000000000100000000000000000002000040040000008000100000000000000000204c001080000000000000000000400000008000000000000000000000000000000000000000010002000008001000000001000000000801000000000000000000000000000000000000000000004000000000000000001000080400000208000008000610000000000000051000800010000000000004020000000028000000001000000000000000000000020004002000000008000000001000000044000000000001002000200080010000004000000000000080100000000000008010102000000000000040500000000040000000000000000000000000001000000000000800050000000000000000204140000000080000000000000000000000000001400000400000000000000000000000000000000000000001002000000000000100000000000000000000000600000000002080000010008000000000004000000000000000200000000020000000000000000000000000000000000000000000000008000000000000008020000000100000000002000000400000202100020000000100000000000000000800000100080000000020020000000000000000200002000804000000000000000000002000000000280120000000000000000000006008004000010040000200000000200008000000004000000000000002000000000000000000800000000000000000000000020020000400000020000204000000200030000000008000200000000080001000000000004c00000000204000000000002000000000000000000002000080000000000018000040000000000000000000000000004002000100040000000000000100000000000020000000000000800000000000000400000041000000000000000000620000400000000000001000000000080000000000000000000000000000000000000002000000000000000000000000000000000001000020000002000000400000200006000000800000000000000040000000000000000080004000000040000000200008000000000000000000000000200020000020000000000000010000000000020000000000000000000000000000000000001000000000020000400000000000000000000400000000000000001000080000000000000200000000800000000000000000000010000000000000000000010000000000000002000000000040000000000200000080800500000000000000000800000000808010100000000000110000000002400000002002000000000002000000800000000201141080010200000000200000000004048000000000003000000000000000000000000000400000000000000000000000000000000008000008005001000002800002000000000004020000000800004000000000000200010000001000000000008000000040000200001000000000000000000000000008000010001040001008000000800000011000000000000000200000000000000001004004000020000000000002000000000000620000000000000000000000000000000000000800000010014000000000000000100000010000000000001000000000000008001000000000000000000200400000500000000000000000000200000000010001800800000000000000000000010000008000004000000000000000000000000000000020000000000000000000400000000000002004000010000400000000420000000008000000000000000002000000000000000000020000000000200000000001002082000000000000000000004000000000000000000000000000000000000040000000001000000020000800100000080048000000000004a000000000000000000008000000000000040030000000000000000000000000800800000000000000000000000000008200020000800000100000000000408000000000000001000000408000000000000000000800000020000000000000000010000000000000000204000000100000000000100000000001000000800000002000008000000000000044000000002002000000000000001040000000000010000000000000000000000000000400001000000000000102000000080000000000000000000800000040000000000400000004000000000000000000000020200020000004100000400000000000000200000000000000000000000000000000000008a000008000010400000000002000004000000800000000004000400000200000000000000002000000000100000000004000000000000004040000000000800040000104000000020080000000000000000000000084000000000180000000000000000000008000000000000000000040000140080000000000000008000000000084000000000000002000000080000000000000000000000080000040010000800000000200000000000000000080000000000000000000000000000000000000000000000000800000004000004000000400000000001000000000020000000000000080000001000400000000000800000000000200000000000002000000000080210400400000002400000000000000000000000200000000000010000000000100000000000020000200000000000000400000000000000000011000004000000000000000000000000000000000000200000000002000000000000000000000000000000200001000000040010000000004000001000000000001000000400000000020000000020000000440000800040000000000000000214000000002000000000000000000000040002004000080000000200000000000000000000004000000800000200001000000000020000000000002000000000000004020000000000008002000001000000000000008000400000000000082802000001000000000000000001000002000010000000001000000080000000000000020000000000000000000600000200100000200000020000000200000800000000000000000000000000004080000000001000000040000000000000002000002000000000000020200000400008001000000100000000000001000000100000000408000000000000010000000002001200010000000000000400000000100800000000000000000000000000000000000000000000000010000000010000000000800000000004000020800000000000000008000040000000000000000000000020001000000000000810010000000020000000000000000000004000080000000000000000000000000004008000000000000000004100000040000004000000001000002000000000000000000000000000000000000000010000000000000000000300000000008000000090200000000010000000000000000000000000000000000000000000000000000000004000000000000000000000000004000000020000800020000000100000000000200000000000200000000100000000000040000000000000000000000000000000000020000000000000100000000000000000880200000040000000100000010000080000000040000000000408000000010000000000001100000010000000008000000000002000020000000200000001000000000000000000004000000c0000000000008000000000102008000000000040000000000000000080001000008004000000000000000000000000840000100800000000000000800000021000002000000000000c00000021000000000000000000000000000000000020000002000000100000000000000000000000002000000800000000000000000000100008000000000000000000000000000000000400100100001040000100000000000000408000000000000000000008040008000080000002000000010000040000000000000000000000000100004000000000000010000000000002000000000008000000000000800400000100200800000000000800000000000020000000000001000000400000000000080200000000000000080000000000000000000000008000000000000000000000001000000002000000000000000400000000406000000200200002000800100000004000000000000000001000000000000000800000000000000000000000c0000000010000004020200000080000008008000040000000000000100000401000100000020002040000000000000000000004000080000000040000040100000080000000004000000000000000040000000000000000020000000000000000000000000000008000010000000000800000004000000000880000040000000001000010000400000002000000004000000000000000000000000000000000000000000000000000000000000000000000002000020000000010000000000400000000000010000000000001000000000000000100000000000001080000200400000000000010004000000000000000000000010000000440014200000000100000000000000000000000040000000000000044040000020000000000000000000820000000000000004000020000002400000000000000000000000880400000000000000000000000000000800000108000000000000000000100000000000000002000400000002000000200040040408020200802000600000004001000000000008000200000000011020000000000000000000040000000004000000008000400000000100000000000000000000000000000000000000000800010004040000000000000000000004000400040010010000080000000000000000040000000010000000000000400000000801000000800000000000000000000000000000800000000000000000000000000200000000000012000000000004010002040000008000004000010000000800000010000000000000800000000000000000000000000008080000000100000002020000000800000020000020000050000014000020000000002001800000020000000008120000000000000000800000000000400010000000000000000200000000000000000204000000000000000000010002000000100000400000800000000000000000000000001000000020000000000000000008000000080240000000000420000080000000000000000000000108000000000080000000000000

def H1 : Prop := ∀ (lo hi : List ℕ), lo = [69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] → hi = [757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028] →
  ∀ i<131072, leftMask.testBit i =
  ((let step := fun (w : ℕ) (rows : List ℕ) => (List.range 7).map fun r =>
      @Nat.casesOn (fun _ => ℕ) r (rows[0]?.getD 0) (fun j =>
        let x := rows[j]?.getD 0
        let y := rows[j+1]?.getD 0
        if w ≤ 755499007 then y ||| ((if x.log2 ≤ 755499007-w then x else x % (1 <<< (755499007-w+1))) <<< w) else y)
    let x := ((lo : List ℕ).foldr step [1])[3]?.getD 0
    let part := (((x >>> 0) &&& (2^(97860926-0)-1)) <<< 0)
    let seed := (List.range 7).map (fun j => if j = 3 then part else 0)
    ((hi : List ℕ).foldr step seed)[6]?.getD 0).testBit (755105792+i))

def H2 : Prop := ∀ (lo hi : List ℕ), lo = [69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] → hi = [757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028] →
  ∀ i<131072, rightMask.testBit i =
  ((let step := fun (w : ℕ) (rows : List ℕ) => (List.range 7).map fun r =>
      @Nat.casesOn (fun _ => ℕ) r (rows[0]?.getD 0) (fun j =>
        let x := rows[j]?.getD 0
        let y := rows[j+1]?.getD 0
        if w ≤ 755499007 then y ||| ((if x.log2 ≤ 755499007-w then x else x % (1 <<< (755499007-w+1))) <<< w) else y)
    let x := ((lo : List ℕ).foldr step [1])[3]?.getD 0
    let part := (((x >>> 97860926) &&& (2^(146791294-97860926)-1)) <<< 97860926)
    let seed := (List.range 7).map (fun j => if j = 3 then part else 0)
    ((hi : List ℕ).foldr step seed)[6]?.getD 0).testBit (755105792+i))

section Proof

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
private theorem cover : oldMask = leftMask ||| rightMask := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro left right lo hi lowFixed highFixed i inside
  change oldMask.testBit i =
      ((let step := fun (w : ℕ) (rows : List ℕ) => (List.range 7).map fun r =>
      @Nat.casesOn (fun _ => ℕ) r (rows[0]?.getD 0) (fun j =>
        let x := rows[j]?.getD 0
        let y := rows[j+1]?.getD 0
        if w ≤ 755499007 then y ||| ((if x.log2 ≤ 755499007-w then x else x % (1 <<< (755499007-w+1))) <<< w) else y)
    let x := ((lo : List ℕ).foldr step [1])[3]?.getD 0
    let part := if false then (x >>> 146791294) <<< 146791294 else x &&& ((1 <<< 146791294)-1)
    let seed := (List.range 7).map (fun j => if j = 3 then part else 0)
    ((hi : List ℕ).foldr step seed)[6]?.getD 0).testBit (755105792+i))
  have l := left lo hi lowFixed highFixed i inside
  have r := right lo hi lowFixed highFixed i inside
  rw [←intervalCanonical 0 97860926 755499007 3 lo hi (755105792+i)] at l
  rw [←intervalCanonical 97860926 146791294 755499007 3 lo hi (755105792+i)] at r
  rw [cover,Nat.testBit_lor,l,r,←R87SeedPartition.intervalBranchJoin 0 97860926 146791294
      755499007 3 lo hi (755105792+i) (by omega) (by omega) (by omega),
      R87SeedPartition.lowerInterval _ _ _ _ _, branchCanonical]

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
