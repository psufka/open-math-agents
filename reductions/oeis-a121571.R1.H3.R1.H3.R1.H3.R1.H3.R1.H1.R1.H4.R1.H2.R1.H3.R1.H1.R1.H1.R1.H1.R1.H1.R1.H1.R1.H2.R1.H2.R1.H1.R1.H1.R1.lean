import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
private def oldMask : ℕ := 0x375827ad17bf8b0635d42d209be14ce3e78121b70daf9cf436750f4867faabc679abd8a6a52093143c3e399bbf3046b5e6d10646adbec0c40e45f3b8da4ca35e313b8d419db2243983e4d2ff75c13d2bc667f67c2014d7d5d0e7d2695f16f72e749cb2516c7858aeb858829537acf72caa464a66c6a83aad4886fe9921f98891aba0ab4f170b14e6fd23d23800e2c79aaad64f7301b1d4f805bf4d705886f66df7d8ec418e8280665bf52d804e22fafa2f8f20d39953fe3f1698334e1ba64c860cdad730c8dc7b4b100bb9c649b6473388eb297401f40a403826c63d88b4c214b6a4635919505a233b91377694f34ab78744fe34eb1aafe991c5cc34e858434659cac10138db96740d293adcd8ac3a3209582100fe9e83e0564111e363b1d849c06d9dafb3837a1281fca298c0ae603ee853152508107e0c1a4d7c5227e1da04d6af3227d1964db1a6e33a44c59df4c56a86e58a84fb02bcd90dd22900f5ba325e98e22b6a86448a4c796e8bc4794f8db13cd001d842e1f68dbd4f0df25214a10cc24b6be68b837d422f5c269967c304df5c378c11e6d826288b104cda007dcbf1010fe039ba428043afc08e15cfb9508e21fdb0c69a42983372e84ba62d4179f19174158a259d3ad60b30234b57482915e1683e6e6db878f330b9921ac226189736d5b23cdda0f36d10243f3214bbd2eddb8c75d67df83cf3a171916a8f64136ebfd228d5c22f85b187cad2a658c32aa217493e21e24ef066b2f48d2974bc31bc9bfad70a5e22958b195906ca340eb6450473f61c0e8df27e2092359092196fb1924a018e6f5764129db4842ed6dd1fa5d8376db6867def95cc2a72e9aca128d3e019787587fc089508fe983fca733bbde842c8a794b92c4cf7167b95212db064edab4c15b16670531dd6286ced134dba63d98d658243c491423ea721d8de5a499b2b16615ddddb43b88e39e6be55e669eea58ed9275c19004d7d813402917deb920b02f997966e153648c21dc9e494e19b28cc1ce87b8bf978f6a8b7b6bc81ecbd0bb8873cbbc6a25759d189aff0117678c88940cd03a31a89edbca10c4bd2ecd37470ddaa25c85c904025403d46c513188f547e27f10858314d888f327a7cdfa26461b848c03cd22c6783b1e792769a2c17709326d69202f837e5feae2699a21c93e622e14ec41e2682945738798775ab883bc8b99371798258e58c6e0be9a9c2d6acb386d5843eeb0769c1b818e529191567aded376ebf14c2212046887509148e6ae74061b66c6ba68134296949b60d7ece7b1a50698c5967f9cf17750311e5abab00c1d3c1015768d81444ae5ef83223af504c75566e1da07b03ae09f174c3316313f248e1b2cdd063e0363c78dae837b0ed9c678505224883dadcb004118cfacbcae6a893753a1a80f2672cb26c7aac52a3905e049386277722c3d530076e6b19f8c70047c9970cf827142089a87296494c70377bc8a78a6f89414e5ecca2a4302b971342310dcfb925ff670d89abdd9ba4731900ccbaf6281baf99db8ce5b6b9e73c47f966e6bb888c17e558163e8d87749b22d223706013308960cfe9bb59f1755c53ee5bf368f0c4854d175da8467a6b93299154dc0664db20fde59386c9a6c1771f712aa1cd9f24d0d463cc22c6500f6eb7a0b4ba5b471b768dbc5b64685e06b36dbf0c39eb8ad5ad312f3a74980cc9afd22c2a8cfb03fe009b5c95542e5278668a858d4c36505918a116ab567b5a93a7d739305cc8dc243924bd936a175d2623a00d9a2f0095aa7856ba733b29ed88fd6ce68ef9226b966667d48cfdba50637175507fee09a299cd92c9524d735a588bbe701b73cb99b74609060de54c00c877e1994b8c1e10d781e683d8130fb6f24000f6e3378bb2471e549379b5458bf9cb2a70eb18a32c80605a12556af271c9e00d823f1b3c931c804fcdba08b896868b34e489658c8a23ceebc41a94376ce67dc93d76c67c8a2c3d80852f6fb38d9121c9d312639b444ef3647109f4a3600c9bac6c8a65e7de7ccd984dc2f35d9dda94e20ec8ab2cc112d2463b64cc536e9685a9b1e65af0751173d35edb3c8fd30f0b17a1510cad03107e108094201f7ce7146d925c886449d3be69bf64cda84bea0d4ef936e7bbcea54911c09530b8a8380b2a9e69be66c3827103d2f7ae2de49a628112d1fc53ec5b827916a986ad54d07ea551bdee25351fe18484d924533d47b28520dc9ba719050637869cdb94dac2f6559c83af556c1b148e3e17a5e70440504fdc1523e782e6862648b96b88413e388a0601b402d0ecaf193281e937c5f71cbb9e3e9eb1639f01fd6ed73e636178e7b26b561ba85e6e8b374b1112149dc2416309e14f21f910b78d143c336128c0ee06e146d30679474c837f151499ae7a7dc7226b08569b00f32ea0bc1a46f8bb9ddc6ef8c302c3cf65f13816b13aebfd4704f8c4e9a6031ade33cfb9ef88235fc4b01a3fc479b5aed2fe9a699fb2c878c2e86e7dfdf059f310550ab48a177f3771c78ae0d1593fdb9b1cb80e9ddd9f620677040da1982b6738db4c6716729377e3b93b051b3693f81935cb3a61bc64c86432cd0e593e677c530c95c95e6502b78c0927d890a43d22c86d8669a39a41cc24f87340bf4a35af439c5ef25fc82522c1bb06130759f55caa88b47b8a2ecb08c03e41988b5658ef8613671647876cb32f334c76282734eb12ef9d074550331ccdeec93738a9c8a870a3e6d2484cdeac3b57e055d226fc7851c54b7451031bbd2b6b663063cdc8cc1546da78cb86f80f5a308ac340e8f811d53c4eb1096822c34e49ea21afa8d8978dbc90f23cb58e6a13463139bdf9a6a589195dcefe1f97586a507115d17ce3d7e9d5a40395e9dd927f198641c11cf4f7f634be0bf316740b6a1c19d26ce24f3a5c83cdcb6303ba41fc7b466d7f0e811f083b3bd6dd15450ee183d3fe32f379035e41b23d3bf9b0bdff2e50b1631cf5c799624adaace02f20d591468facce972319fbb4146176719af745c6455dbd48c0e634fb1dfc8cbc55c242fe8d8e0b7a363b813058c682070c44cc2ee2dc111849aacc36219bc37d4be6653831d0b44e03e01e3c8f4ec107fa992405ef78d434ecb86fa258551cc3e4151b3003c575c12fe814f087996f5831c689a53e692630c0ade0c517459122ecfd2b5cd220d5da849371c08cdbccc972d9321f98e806b0875cf51aa543b1b9dd802f05712e45f2ca506153b2bdeba126ef334d62e7bd7382e6a542a4b961be08ee5ec32d130b2de174c28d20481ec79edf3598ccbef10b11a31a83c54669df700c1a50a59328e7a042fbf2418dadecf246fc9d9dce560d28eb229177e8b724fe3c6417d14a99ec5a047d76e1d4c98c04cd22a2b8bd4e15a13ba80cfd2bbc5d91018dbb7edb594519028f10942fbf0a253366b8afe33926a5d5f50bcd8659c3c4f819f5bea377db11dc282a95ebd264a2c4ed2276ac5802c767e03ded1ac0fb6b79e807026b06e11015b02743f7b5838b2c2711eb1d09ecd1e375916268d46c417ae9cc3967022652a2014c6146bb902afc3b635557711b1ac801260502da5fe2e0a9f04c47ac7fd8b9c8380feb926794cda42bb162589d4c2e01877b7a9d5be933e32bd5ad03dbbc131b6dad0c164faf2c98424b134244ca06f0bfa59d88fa5863a793818dd8ee3ec67a03ac2da10c15f95d6719d36b9e05d866c475f9e84d9be00d92ff00820cbf0a46f0140285d2dc320c54949935b28574ce1db6aa9a1c3aada9ba0f3a1614b5af72af6dcca77dbe78fe43029c372d39b48d35662cf96ef196e9ebf17a95b67f106619f3eff0e33e628b694a16a1f62dcd4820ce9147e91fbbe5063359fa3093c42d2d778ab25ce0751de89010d1da523f71ec3670278336bc86fb136b39cc8ce247a374f84f8a5890c11316ebbb802c18709c32ee83140c93d7a40e7df9dc165d4c713bbb4f5963b67b91482f124111b00618c40db4df09b51973479433f3adc027882a7240f66c5331077332b839942299166e34e7752bad18f71dfae21f21c8d1de34f89860dd32cbbfb7a49d261c92a5b18ddecceee779534c4c724b7df945f9e7cb365ec61220fa33720ae17487d73a3bb8c3b26aeb1dd104e2d6cbb6a591bd39fbb3793905c4162d77b3bb5fa26fd8fe0dc94c1bb6309858eac0c7ef51152ce3844c2393faba5cf49677bd3962ace74693d6072d6db35858d9f166450b7a998fc8d203633aeeefcb736b82621de56c11b1a0a0f588810349c62cf0244f8f33cbdbee32927ba89c8cf18b60d864cfce713ac9de0cf3d23bd26ec4dd641e4005997949d836697154888ede6b7e6eee8467a46b9188990fd9e453f01660a72f913634da003771437ed08267de312aa9d12796fe0d1f7b60750ce5ae0ddaecdbd79398da036038a5398e29877e049222643070bbf26f0812e923b27fd09f9cd712709f120b86349371d50af6e63306ffc1acfe04ffc33876e9f045480eefdf2e2cf6412a4ff62a12a40c588c9d7a7e13a119dad7eb287c871fce857960dc04c0a567bcd998d2518365ddb5481a7672109204a54c6f05d5a755cef9a67b83e48c6745fc76ee7b5721176f5d387e14276699ae5d1ae75da6c60fd333d6308d696e4e1c57017e0ddcc6bdd3da72aba2a3d079046c680521bf1bf667a1cd2390fba49270c638ca5530a14d8354aa8a8d1ddb609c110488274cf89274ce666f7a214edd2351291950478173e47b7d134fc1e7b7756952da6679611fbcdc32738ef14831fc7271fe23fe8df5aa93a623a644a3e6fccab88796ac4f4f438411fcbbd10900e834c950649e58b431390f111a1f9c06b36cfa495cff95135d9ae6c66910f19ac6faa243ff53ccc5c9ec18e3359f8b2f89a457fea8e0b0b778386f18c695da03204f00e593048a8531f7f66254ba2f22ed135314d7dae1c605c5daa8b61063e0b64cdc4c70fd9991c78a65bb81489a5c0463fd49103c5b9829e13d6deca6e637262c8dce6d2909c881c405c970a0128e85f304617374c0a8f12e34503a0256b3a91e0e0857d3219c2045c610b661afadf6ce65aa10c14b42429a719101c50fa80250ebc0cfad35269ddb30d772a0f5b845c18b0e09b2e99716d71f7140dd086b1d60d823614d663f0b1a1922d452e8b6e5554e68053bf0fc14ae5261a3bc8a54e5a4bad59fe3ce1f6283e556f4835e41c3b8e3aa9ee4fc8053a75061bf168310cd12553b61650f6ac2d8aba89996075fc907dca325a9227a3bc221f74433fc3997e87e436806758773a33d5c268ecb342ca3a6f74f02881c22c121dc1c8359d906b8a2e6db8d5dc73074d182a9c17820b9d348c027155eaaeb989efc3ba692f0a908cf2e9b5e5386adb7fad3cce26dc13a5db2c819c7ae697138f916202b10dc0debf3e036ed19bec1f368045a2e13f13689de009efc33df9ef158a68633aed1e5847ceb6df00058e77c3aded0879b7f467d70f9b51e3321d59908a94611ae19a162a465f5b218bfd7ccf5164a9e8ec5218b239d6998c7d1a2525491855f30229b1cf018f7d7d9a19cf0acbdd92659dc2bc7863459a0c370f6881fe60871c0539a678937e406698791530cb3164b124da1deaac2d1e82b683d7881808b823f1531215796694a7b892348899800b5de71c04d68a421e59c36ee524e34e1a536f23149fef86a6c7f235317da4ecc670946d0dd6188853a59f52e77db13505d9641c30c3b9faa558718cdb9469ff03541b3ac868639340133d140ea3375bc84ae9240baacb5eea22437857bcdbb36cf325df35afce1811888bc42ab2377500766a2e63f847cde716563f899d40ccbb0672dbe19d1078413d1acdb87d60132da1ce54f6d0697d045c2ecb5119c853aa99e733183ef406df3541660b9c7aef89d00d5a6c33e50af547cde596e9ca103443a250991281a928e7ae710ec8257b934a981fb1db563ec34c691ee4e79f2cc91efed8761d90a068e30f59106ef2b2264713089105e350c0e1d5466a12409db1ef4c3a761b3a4cf6abb3f391e0a94ef514f74c938478bbcc41972ca8066b01b255b8ee0f69e714d40d0b1438b9ecf9c921413262ca44932e922c1501ef076c70813146b107daaa9c896a664d03b8d31f437a38816a354db7485bd7b96a487c0b57ddae7bf73673cc18bfdd66ebe2480dafd660baa4f998d30934f598d2617819eb1b7e664a66f9594f08cc4c0dfe8c630e2e797f7192be552e4389c8e67863dc137c35f385925ebce510eb80220f33b74d4303c9bfeacc5e409a91700c1bd598e38a33c42aea7f388f48447d63d3314cfc67c5681002ca3ae8b74089b95234e277354129d2d658978a490ac7c63a6cc57bc6f9737816ecd88b35779d568c22629fe56707b4adc582e1fb1be24c30815bbe027ce188802ce3d4393a70f41e748c823e3e35d5930b70e3dc6fdba7d079eda12566d84f43990f9d638635db7a69d570800094b89c6e506fd4c70405d06e0e9374d896e62f819a5b6454996439933a2bc7a1551aeaafefc2712840b4564b664df4397cbbb621be115347e36d6adc14e2c64e8712858822d13e33a9d68cd137723f71e9e828e29285d2529ddbd1fd04d666abf4011c7c612603997d06ca0b57638846850b48ed60e38d962e1aacc29b19d264d8e08ce0e06c42b6355515dac9962f79ae5f09a773fb36cd3ced49f3d311834dd3c7c99605418237a19982d849b1b8da999f827cb397799c36c60e3e1a12cdb236ffd557ccf48c314b3bd5eea2f8256f5b43c8e6c328492008d63089150e583eae226b28908f586517ca7a5ec43cf8d5f7aecb6e161b6f39ec3a258223de3075e6cb4ac1e38f4a4e803239ee273cdc32d02d1a4e6f97ed5986c1a64a2b8868cbc0540e73c1910de205a31bd92cc128a1c212715c617f1c468a25886f4b25d0ec9a0b76e734514d40ba90f09615d39cc39e61c350e86ca05d59304a47a22874c541ea40d95add480c07ff47069131d41f08e1ab7faa002f8b98b3a992c6b282311404e4df7cb6bd3994f0ec57e9b8cb4fe02352b081da97d8660a30281372f65ab028da8721938be84ed5685b6d1f42c5a594269b9cd092c047d9a6c9ba6a58761dfb0631b971c1de269becb73c91a6fca3cf32b9521e7e200705bd22efcc232608cb36de065b4339e25fed882a641c44488d31384312cd42a29804384e4efdc32f93948448e2c65edb0044435d3129279932500be35d15c0096316c93073e23567681f28fc4b867da77587aad7b42a2030ca46c5e61f578cf3e6a6df3b84e061d73290eecc84d5970439b8553c2765171056b0f615b87b48db5867573b10fc67ea76f7ba04d9a8e6b5114ff3eeeb9762aadca05c7af658b4d63e34e0d117379a12863f192d81784be7f19d6648c1c165b337aa0e702660b7c5568508900dfcd640ce16acdf2ed8fc77b633f89791e41e2496e3116320579718c6956d2f29e50447da504209e90aa82f7616bb5df6fc9e24091a6c0eec7f09fecd3b427475467db904bb560df91259d6b6cf9d4d885acd12760fd8466a8e27c3b074f75565a0366678ee05d117329f066716e2021a8585d839c9a62ca8f42020bd2ade05077cd17c434e5c405c7f06d983db7da964dbbcec453110a5f7a28f5798939f41257ffa80e5da7aa6f5bb94c7826bdf948f2342cb932d9b7e4fa96e0ed1704d1f4e63d0b95ba854da4170288c78effe0e53f0419aa3c01916c4d5ee483b19d15f04a8360cb04bda86cf0ffb2d6d0f8ffa9299059571c831fbb06ec470aea9ba0c9966cba392d7266c6b376098529c0c05ec05a79dc58d23d293eece405df30698203e55a27d17a6d83a92a9983d9bb7c08207abd2bb638b3299c077ee3a7791390f9c1e0a115f30f13724bc22ff5c7906eb738de21e72b116690d2c4b2f966446a52bfed93785d38935b615ee1218cd36fc7b73b28c896d891e4719cc5bd31df7354109c6e182b72c018369a2e4b70e35c811640a3ceea0174855a97dc51453aaa2a23807687202bd51466b6978299c9d9469893a6d0cca67ebb74118c0f84bee6d9271ec27ce117fb4c8a3ff5b2d1180d56d2b30c95108046df05ca00cc207f11a94b93d2d6eb565b839a625d11fc1c0e94e287543d82d5d2b87176932f4b17c17fe9308271ac07fa8c4d582ea4c351c21f413e2140d8a1ee075b6b11a27ecfa58df346dc0aa32bb15338cfe1263c613323dbf8cb403341c98384836f69feea75c2a8839a0aca722c07b925f462c77f22111a764d11efea684005db7b4b7adeca3ea11eb2ec3a4749f27a997f8d5843780bac59f1ecec9a77d833085c41aad9c459fe323be23c479c5b2cbc2c93a695bf10a999247c527138e963c7033413a21e98847387dac12e5763bf6cb8a2e0887abd796881cf02aeb3319b4264826c8fc8d63ab93e9916c145d435c35b44812145037b747926d09723bf54c264d0721fa7e4914c7e023c19ea346a7b238319ea67bcc1bdc0d8b2c143d1144baef7263b61c6107ec26249577c564335ed13bca5aef4053366d946a5d4cf5a5f984b0b35cd9aa714de66d452a1f09ea0731fe09d656e077d6ae6e4486d3a4986e5b699db877adb9e6d127275b5a3e15a62f13bd2544bf81d78e0edc244b1a8de999a0de9b669eb29cb1861389f3b90f6eab12b74d3967631d88fc8d08f06669575bd5ce1a5e1fe61ce9c41743ef69b46a93bbe1304b80baee23944d01bdefbf19abcc2d257ae19ca2af3757ac90e46cd3687351e70d1d7ef87ecdf5d66c2dd6e8bf2d630a26653de308824c39b16ed8c204855a35b97be51e37573d4ed8ad1b7064028980c88528d10a815ae266aeb41ad4042361924cce60cd19db985f3339b3afaa2440c3016c932c9c182e5f302abcc1b6413448879ce1d418db3c08cccbd159bbbf6d31f6506c7a9d6d0f700fda73c5304292917fe9940c57127cd33aca8400f81822f4ff8824d9bddf86682fd9568d98ee1a7506199f30d877209339dc9abbb11584d8f12db32cac9fbefc1055aab2e79de320b5c30cdb66304504f9daaec6c7228766d3e2328e51abf590e0fc69da89cc2c993a93d29dedeb7f5df7644815f00890ccac8ae7b47b19855ba6d36700c15c923d7fec1eedd46f8b9999f44092470f0195286adc3a0d2bf59f6ce502e8e6c3ee0e50489ad9f9ee20b00c3ff428418f7b732589017ccbcc1f08ef66aabee9d71c2ae706c1728080532370a214e1d649dbd84061b244fa3d8e1847aea151711e55c4e6a612b295ac4a4b2df8ff73c8000251007bc8a2010a5ce44e53848d6805b01706711ac21b59f77e7f2916b04550cd718674c5c74b42f00a77edc5c19a18374c523f7bc77b488da66e9250b83bac154705d93e25642f214317d4dacb08a2a0c59f90f0c7095d21a5c631df1140f99ac733f02a05c52e463242b86082d1600c15e45620aafa8244a702eca7388208fb1ca967736659a86bb63fdc26256630763307e97b1f2b57a582f457975027695e13e61816438d0724592e198b95dc9f10f31145c8f20ebd7364192fccf214d8c7a46560e329ceda8dbe3cfb336ec37e63eb0b4d9bf44c753a9afdf45a1e31d3a4e98bf5a11a755838eaf03d8a94d8196675dfba4cd0f6f7d8f12257342c7b02e51e7626027b2e9008346eabd86588cf8455f7199b47e7f913a91db36274ef845bb28deeacc08031c39c254052493093641b36a587088ec247029d25dc3464e9383a239047c1320e5a9467eadf8965adaccf6066a71895800e95f16947c0d8a367312aaef2a667dd02fe985dc1dae0c9238419b37cf11019689625d95d86c8ed1333bd93462c4c3ee776d4218335c0395cc461266a57fc7b86c57327d3c5ab87b3239f3c57135f7f705241546acb375c8bcedffb32f238951c2a700681c0c99c7aa353f8d23d04983465b8f536c65eed1f68c801e2c74b4179ee1735238e85b4444a7872b2d4148f4718f6469925d3471fd59c52391de51cbb405786544bd2bcfa609215702d2a8ca9320f0dcabe7b69c4ef82582ed7c30976d992c037546e5c9501c3fef19ffd0c1e175296c29464402e869083c04931b8c188617e8344a9fd8ddec470805f40efbc049ad58e3e646c42a80944d42181604110cdf2611ec0021de300304dbd908cc18cbaf91904c834e63567b9178c441f628b9ecf47820415a84d866e2e7076f0c1f420ff188c48c7cec26ff96eec63d42895cd418a2cc5018f44b64d212609eb9520c25179b827f67ec258a3f97d156e13686558642dcf27db084d0428292cc34dd12471e280d6d700ec3868c820ed4cf8f61bae89a91da6ac6dbebe21c6b20ec0855cdbdf157c08473e84f7c3feccb22c291155d3b0e208320ad3b89eab66d1bbe45962a4a38224d31ef11d61247660def14b76b2dc462f26fd1c0598aec3f8e0811fe4f933a5a30f7d8793bd9d25fd62f2aa29cd0e936f59b71bd396c59f17411004d10a6af6bb129094c55b60bd9f99e6025539385ee24db6339e7eed24c3000d6b2f4436b28199e77ca4a3f1b729e917607f51f29eb2673b63cc5dd400f27801b7c90eb48fd69182f9a65ca3790b8c3e6cfa28753dc941ae53505b3fbf24e2f78830d4c27e7772a20673cb957f0dfe6ddf674ac97be5d0cfa57a4e127364f7aef1c08e616075eb007a8996465d65aa6df255f3f0159169f4ae75fcfb4eb92aa0d39948dd84489e09010ad636f2131ba6763446b7eb1ee88227ce5a23dc596c2f35189aa448675a634100caac50fd254943e644427a59d55cc49a22615e381806d06d62a19b046c29386f90696bb2d38ad0ff0f22e6feb21fb20a1c72baace2cb4f12551b20d632c7719754cc644e017a77d89ba662384c915fb56456e92840d8ae603452e93c063e0144b589362dd035cd7e643edb41130dc35aae42b5aea3864be4e6219b878c3e92ee61a5cce0b6c8f673c49136d47f7d99dad8f99b88fb54d1d78620750706bfc495339b49c6fca57a65d77697e9f70d99a0d1c78c1b1700d9c74c2e33cb5ef0d064e788323d45e2bd6ab18f745be33074d829cf20e74dbb4c05a71b750bb8ce847ebf7090af5d66e3aa4da5ee405e3445fe4c8c92e35561ca83076cfba4f1ece68e9b65c0f9550dcaf719b6a9d286682fa066bf37591640bc85db61fc240eaa3d87ba8fb8469c1823c9121e99bc116e0f439f32ce2eeb3523b29cb62e89cf192e98c3ab788b9815d1f10a43b3f8a0de54467cf1805dfe43303d01cd07c31c41e633c663ae0432ad7166cf26c297f70cf806492a6668c7c091112808d9e495233e541c24c73e7ba076c63826b6b5a85d41470119b0fdf2ea622a57ad7dfc9a07f9bb0e81e7e113aec1d22cc3746180e8cc4ed21f088410bb9bfa117045046614f1a4332304d20657d614ff1e23e87cc80c496bf917c45c4651fbf5db3ea6869f360d630955b846790381d12c03fdcad098045435b2bf8cfd0185385b79ebb7b84b686a2618048c6758f3cb37c4f6511a03ead965eab2402e564977866a0b7d5f353e77b249cc3c1089b3987ba4fb8701af8970e91504997aa2c0c56399c218aa13fa3131b8bc6299908420147ef2f2e92929e81e6d8f1e688d20a4a57028d919deeb05b3d16486722709913dd9676dd4235a972e541420bda4d64d50ca993f6437fe36011878de3fc2bf18bc490493f3543146e2c1f267456acfcb626e03310100bf3b6691b34bd92725e070f9c8a74a17134a8f0e8c871e79deb1957132dcb10d75eaa098bf758f240c4469291d60de77ca39243f8b9ece30924bae4a0512e35cb066d17dc8b0ad04840bef2370e042f2fb98c61112c037913291bfcd683a3fb206c8a34f20961af7f429fe96049c6c5c73559dc7ede0960829f88b85c0715375e5f92fd57a8cecc59c79c751a1acc31040759120c0e56fe1745589d72be3b6d1976bc06637f8b85f8e7c587d0654432c52c3a4e811f5ae772a88511f54de31ab96669a2e666ca7903be45ecfa2b5a63cc39bf35537c98e56e269c643e92c833e581d0024e916cb14c04467634bd1829e1a7c47749a9e764b80708234bd40460bd18ea8d30805f616894f666b51dab9879ccb16d07fe6f8843003bd351558ce4eb6d54084454218e39aa7102b0b9697dc27063a5062175c38c59de64588c3da622b71cf0cf837c8c2d0298e2af70e616d0af020206f1b9058c7d631a47752a007f032a3b99784cecac78808dc1a30da2b798a6400feeb8f15544f86160aaa2a481a76b4dd04487edfc1c384899cff1a2972d7e4be813c1b635dd3c60d79120b9346d3757209c508fc0a1573a4a8e3c765a3b1aa28e047b31704b94a2b7f39b995c5417307b861d0b4c465dd26f3d4d8312059dc31e493d31dd694b83fac38d240a706aa4b30b13f8d490be510f0452a4b3cbfb25a062e93bd31196a8f6d354d758ce50c3564db0dce1e4727093cd0823f83e0c9c5f0e5b166ea11440bf4266ce14cf8773ee79a5cdb66d436fccb51ee203b6411bf58130bb5e7beda30c4427b42b8e3c4690361ef0df85636e19969894dc6c6b1be6104ebeb2d6c404bdd0836b4fda8f88bd2b62718ded06e80f09378723ec56730453cf26669640cb55984823f059ff976e983e91367786a8071891405ac761bc3db08ea27822791da18129c13403c6082d3cb25e1122b9f0ef3a8f0cf1a06d93e9b0a57cec047a92b1ce66572031e84fca4ac5b962bede4a526548a8499aa24d202177f74f253705c6427cc6522f19a48e992ad75aae95886c5b92c59439c6d4237fb6f4409623d157a49c9accbf731ebefe0d932644898ede8698c80aa5ddfa62006014d9e31427b108c6c744a2b6cbbb49c43b5c7b3d7bd7ae81d786110846de32969aa6c166371b858e0c97f10f22adf597e23a7319902d34f231e5932dcd1e335f311cd3649410d479c32c613af5ed329eae7d7b356b5cda06597f99a06998e933c4fa64fd14a75c199c49e12671d0254cb47c69eb3c339aad6bb867b028d88567363169fc836e76530cb95d6540bc438d4a201c70085d4cc851461caa3989fab56773f1fdf9ab786d807c4fd32c7fe9eee988cfdade16907aa4cbb20d1bc2d8bef464787219b06a0d9b5815a5774322498eac454984509ab7eef220a7f75655867df61ffb74fece83d29f3b1d20f216d2fe05ff462a163de1a6607cfbe4d93dec220550c2168d6e6b44949240be0e39d69dedd53dfd7249b7a6841a9b1e41ea3ba28d6fe0f90e1c94a738c3bc8adc942f48f215d886212408f146c3ec00a20d02d86da5a3bbb48da72d6f572abafdafcab18f8cdb62be27a8cbe4c10f2555109b0f53ae1ad245e1b76cf3e709e958ac18b59915868c92a2e6b1b1c1e444ff25c360832dc0dcbb5a04e126aaf03e51986657fe2f1c0445dc6277b3e4ccd84a769779ce004a52d5bd98fb2e581581110e2d3a576288685c9084d0a9a1894a011111b789398643665bc0e647e720d10bd1c0a4cb9792c195425f6142f8ffb8b98a699a1bbdb7af38b6a7c5f0ceb97075dac74c1b2541b123c12cc5252fb25d96540180f180b37b2ca6a96483cc732bbd0a6db1ac504f3e068b0a563e679e01c303179fcba231866471e41cc5ec6db03636d92fffc42419ba36c986c10f5f0886cfca96f21e35ce61a24bf91ccace1074cb326329af458fd65a8f946537714d8a14cc0ae3f5d95f50e42de88a359049832ffc18b9cb7ba3bba94004f7f4c0bd30dc35d21d38401a93d623321f951ce1d45e61f3d4d6c808378fdc59d6087b38fa8e585882281baa024256635157a5c2de431b19379876dde2408b5b78ba25b89b9499976d451a0a4dbe0c50a30bc18a08dc9649954be99ef43e3306acc0a4d1a42949802797748f8ccada90e7b4f32a921f753788fc9f22f23665978546082785fbefc296069aebfcb22b37c630ee899315ec32e8ae69f956396d33fc1ca762527494910228e5dfc5114fedba21d0aa85bcac48798aba8347e3a66089dd7acfcbe798b66cd8a009d82c0dca6dc3f5e398345c5838367383cd97bbcc8f7d929d748fb9a58975ec51d728d091545cf0efc0a73c5e6839078cfbce446e1277cc2526856a47285e945632e0871cdf2264bd2ff9bdea8311bb93846dc7f60e4ba8cd9a40edaabfda9c0ccf5fb8b3a7b8dbd4df966e433fd77711420995c9e167918d7215d220e0b1f9864e0df81bae5bac940719ffbf414ea2e10a618c38a426ef2e1fe508d19da14ccf63403d29304d7928d678d31049268a5789f4cc72f51bb07ea98a678b3629864824f226cdfb2c1d63eae849f8e31aa7b509db9cfe059adeb3b46f195171945c18923b6c784d8d1d4c43e66f0176aa427094167cc9136e083dbfc9b3458966ca3b4d4aeda6d2bdf3c8ba167a430e843201e74063b4c85680a40b705de8f55f837fe0d82dd5bf817b646b22b08975088f72c67ec5d039e160842d86e4993533bc0a7d8d3c68221bdb20fb1b635df24258e445b7e0d82da42e41239930774808cffcf238f900e2ef7fd43320665f3599a7d4148476038e0a9ae0b1d54a0b364d777ccdd05ac8e75728d378db1762f5f82d895262087e9d9f9060f33a7917706e536b563b8e1f2515142bd3fb2604d620f1ac6067aabe0c348c8c492723315ea89dccf20fa93d05fd73d83e201c5725d7a91fcd9aa48e708fa8c02cc121311e2c7a3a32c933291ffad2219a2cd8a64847b5ab859a812471197a1c82ea2647bb4e5727711d1161dcc8cea32bbe8469cf3171e9a0fcaf08d0b06773823c78bf085cff188f1461e38fc864231f2f441b3cfe21b6f807ba158c64dba060e67c611ea35d314a7967005443f76c33617b46b87de38e599c880e8efab37accc22349300e0e05e271703ab3c4fa4fb6a65f67acf0e6ad6519f9283c71fe8dec6da912543137984e425541e378a41724a633855ec1e5f5550db750357e94be3c09d012c2b64ae072f8de770d69d69eca100d9e74cdba61e52ff6abd24ca1bc03d46978b00086b06f980bf3b0496091a2e8de2f2318f8530a2e50a1bd37d44c5590e8ab248b921af3156bf03b477dd6259be8bce135f9cc8c8218a160f76622fa9bc85f78384d7f068a0d8de2bc926ed887cd5ec21ddb32e74162fd3fd29630ae8b2a2fe962b88309c808a16d94405b81cf26f20592c45e27fd570c3dd88f65d96e8b09a02bbfe311d120c63238c97f343d8378b196935d84e59b176b093bccf8aead2e44ac372a70b054023c5c8341c099c42f2b02b35a6e514a30419fc4b216e21acb516a6f58d9aef16f4c073024b53e0e91471efd0c03d6ee481416087c9380639073ec1c2f531b9b840f48cdb3215e4b3da468b55b74cc816234810b8993a6d242bc9992f14642e6135da8084578c3b8cd506e8771f0cdbb2f50a60d91066c731322b275f91c666c8a815d222cd591208f78418b6e601a8496d303dd95e859a581ea8ee0e904cb2a76dca29b2d0b7e3c971f60f4877803e1bc2e193341d94eaeaa0f8c873ed30f25e1a3a09c35e630450121c4110b3c59e2738d3d874d25e6513ce57804ad8f44864d28598ab7e733259b81cfdb64195930c1886398264897336e7db7d895ecd0e3001b8aaa5f1e6dab7a240cbf86f397418a1eb2bd62d94a80cd22c915e862782c24fb3ddbc2ca2896473d12402993ec51dfd9813c271b79300823ddb63ab6c2d466d034133045872ec374673da17ca9f0d8a416154736ed9308c84cd3a402d9559e742363589a9a830b3d8d1274e030e349b646b00febf7338e2e20cc3edb0cbb0a35f0a401d441b54b3600b994f1040634c668b5a4edcf051349cd91a07531b819734c16a20af18c86233461a80c457a2765b28bbc277a7994ecaf349d9ba5bf10f345ab6fc9a72f570243cabd088976d6394096d482dce750b429dfcc08adcfc8472ef24af01718007e6df670a842a5fc3fc8ba6789c625b76154090f5a39309b1576cdc9a61d749ad8c2647502709ce66aab11e82c3e40a32492ffea42f87148cc68c6f84b06b27d0e1f23635bd7ee10fc0265b3504e3463c6578d9303cc3f20459dd2d588688b922fe65757c343ed5a32e0e605f8dfeac09344de15820f236fc3c48d9ef315d921ee4c67cb101888fbb47afe8bd718fce7e69a01a2c023667978d4828f6ce3b617a0fac23e66c7b9acb56162a17f987f0259e7374989fd3f346e98f24cab0e3b53b25c8be8e1b21bbe23c74fb71dfb83a0e461af193d44366e15ebd334265c9b2f29fbb0cf1a5ae22a4ec454610e2194fa02bc45c37c59b8442b6a18b6490dcd17789200da0ce4f51bdd9cf2e8f769e5542b5fde7d018909fa689f9a570ddb20d3f69bfb48f45d1d653b304e3c28c711659ce38fc9e598919cd65a70ef10ff9a56b339b874f3ae8fff3868482efd9a509f01589c586edf8608f70df192116f5240cf145710a76198a2cdd13dc98ff15437a69ffec0c326fecdd63e0f1739d036c95200d130cc88a6ce79111adf8e70b76a5fc4764726fb791aacc36c81a633d2ab2b1757d5ddc10af1aabc11aee04cf52b1af2c7b7cf9661ef893a0e717b5ddb84da9ea0cddb479837226e0795df76e4298063cad04619665b9c9987280bf1bb189692e1f73a741fc2cc23611182fc55b695ba1dd1a57407f1f19bad3e9b37b43b45758330119be9c95a22002da01eea66d4d25e1b0be6d3e4bb903de645209a98441d063c53153c8a17cc026668651f15e28c8fb6fc42268fcd81c9deca227147f217e6a95a5d930bd209a9cd9324d4942d8b230db1734c6324029dad5be97285aee4894be5a8e5009b9e5997390f1fdbec326d3d876c5ad9b1c02ea11b122ff615e926434a94d21b868fcd80539b2019b401c9bb06908528d91f20a134318a2294b9a8d869477aa5c58d22eddb466c06fff45ab19dcc6510264c43d808c944c2a1b98aecbcb51b89b0b7004c001b9c185cb620425934ea3d6e6a7260265728f357b48f2c962a94967d96db2748313c05ca64c24772abb8d7663a075fd24cecb60aa31ce5cf16ef9063df67c65f711951bd85c766839132a5fc6450bd8c4d0fe27893b9fa9968388b22d242bb32671874d2ff320e5cc0d142dd0a920f59031518a71db1074cc106567b51f1d00caf91761d929f6cca53e117c0bc686a0a7349fa668ae3206c824ac7ccf05978ce987d638037d9ecd44ab39e11dcc216076fbe01fa62dd330714cf94e14f16b58d2c8d1a789efa4d32ad9fbb02a5a26ce1e300b8fe46c534c5316cc411985d9fb8ccc07085e89b2dba6e5d1300768db5b98655a5743d5e31d09b6cf8c668216abbd97acfca7f91b45dc52017f9d524434eb2d53c26206e5fa723d5a994ff025d089a68baa48e18380e8b469d3b2130874dd8b25d836d45e057729b7004245e2c249f05a441c35e1bb22ec6382755310b58b6aca887499164c23f5177de6c097f40d952fe90845341b84dde672e884f2899cc803738908d1923576c8c81859d5e5c9acee0df57822603a90945be019139214b37d63981484b5875a246e89fea0a3b27191a4dc8d28e53b31c88163b1627e9abe54230c6b9c67d02940781aaccc21411d48314fce47b327992019ec03175d869d812d12d93b0bdaa6a2382d8c7148e823248bdee84fbc403b3c68a21c26b8dd84cf87bb39011216810037c52056de82d63c09c99f133203a8cdf592efc423d92a4e53da93894c40c8e643b713c181c0df262d1b9fc0058277aba00e407f4f1c519f1c4ed921903ac40e4b0228dbfba83fc14b24b4b7a2ec3a231d0b28e0bb71cd9267c168f0295560c32e7cf5f9200a108f366799004e12173e939308d22471e57c87ea7468224f1aaadbc7067110b9cf66d54e4a9811de6a335504c9843c4f0a639071f17a250d3f00f9ef18239637069e55367cab1caf9ee3371821d70125033a2a55bd77c01aeb9a23c69c07289568ca45c6d11a2154ba7a5b72a81ddf6ccb664b9228e4ff00c8dbbd8810f1744b88efe4cc93783fcf714ca85ee13c5584eecf7820225219437c12893c3d4f36fc00128f531b6ba3ba4d2acffc337259a52996b051339ac4e9dcb0c729a869b8d7932c9ea3aeb31d385c556fdb6c8732eaad43c351e3cc8f1795fd22fd0a3ecc3e541a8c5e91139e9bcbd8607c97b920b92c77c03409b0c232ff97458324f826f33683accba16899621c8f882bc35ef69329c60ce45cbb0888ce9e6985e88353240321a7a2a86c064c19aa14c5a525a1cf4146ece1a567db91a74023b02aac48198f09b3e40e0bcc1947d44d000f511f0f600decae7567d3ccdc208217757655a0808da92109d5453226b31f0cba073423750bda2f50de770495648222740497a4c150edc3943f921944ec4646384e357321c9eff0d81e71b44bb8c447df136e191b2c2ede300598dae658773b6d542568019684f9c6cdcb25a50e356d9a34b3fb8424a06bdfb568faf4430a3d09f9ce86934e71534fdfb750828c11dff2731b845a6cee350d1a60440be334c7f89cc1f03dcd90ac88ce2173aa48eb084622704f9d849fb0121b205211fbe3a995c0e827d91e71b32aa6e5b048e390daec862fb801d9a0943e798f1eb40ca63c18a32fca1803a3a66484f3203116bf98b60a8f0e8d8178468564c8bd6d35162478b9cc7d7642baabd9810724aa62d7a2b4e291682df2cf062b211b8d0530ef5a96199115085ac2e19ca94016ed33433619464ca2184fd78807aa118238cdfb350b889b2f62e6c8663054232146aa792fc1a8a64506bcba05933ee3718526194ddb320fe1b0267726550f00e31a66ed1d01bd19621d06941f8b4ad237a9204fc40b4998b68ee451c428424bbcb2e120348b09781e219e31925d830455e7b420aceec230e3bcd745dad7cdf8206abeafe5d9f0cc1ef29e35ca05f626615e08d07ff1da92591b50fe2488185e03094fb343b3d5162a442b3819715937e03a97ccc5e62e6ab829951bd6e8202df7051c5466849f20e3ce64dd54748808e70281293b34f349c6ebbdbcca12734e87e9a887bc73841f8228fc01742cea088669f23a8f888b8538b209eb0f206ceaeb037bc2096b26b17c5ca01ff42c79882c64087546b8a6081e02bfb7acfcba2c9b006ccdf5ea53863c81a421237c48e8380fdc33ed318cdce48045517c553845d39edd09aafa21ae4b966d84063ae783d31f01812e96a0ea67c927696bd24c25c503398e41d2c8934207ede004dbe22b6518e79507e63bb5cd530491e7a8d197ed80dc7b8efeeb70e089911887a38740ba705eb0c066f322b406d72e6b18524aee403a2f00ded56cef5415de3fe440a6d498569df1932ff5f7e89f840439f5dd8d9c7bb569168cc734389198e5a4ba6329a29ddbd657f01040d74782a0613216ce12c2bcd1a4083af80147314e5862487448993a72a636680887fb3cc14602d68866a2f1eb2ac148201a04c5f76ec0bb53089b047ae471b3961245c281b3fbe93851cbb82d0db606220e28461a39005ecc528908db6168af1023cefdf971e19379fa985e421eb6c5f21ee06e213b66c2deb7c159c3ca11d4fa8784db06c4996ee70878ccf126d1940efaf29433962d2354112237a99c3e684640b93155d924718bd6b881e64794320691ffd33e10118640c922ca942eece1c18c79809feaeb31ed3983c4cda87e8f1537085f1ed029163206899330d8bd1766136a3b4337c6023a332d54b0b723a2248ddc44f6268b18e5e4581639891a89bf0792b160cd95f178f11801203d8b76196407e5af7fc2b1c5e8df4071543d9384433a3464f507ffa3201bbf4c8ba05a98b291e844f53272849a1579934c816df62e87351259d30560d368871fd36d74647982bcca6e31308cd01c15e78bbb0c00a61c91216c8b24e90d220991c0e1254db18275d0ac83bd2284ba644a2c643d814ac1f64c43aad1022c5b102b9c926c66e352cac301ae14e5cb2d897dedaf031909c7eb93c289a92461d6630de034883e2335260ef165805694dba98ec70b660996f224fab9a6b65b2e283a80d290b8628d5048326b8ee40e00d7a6d54fbde01e45b2282c18290eabd0e0b5379f923473a740db3d62a2b61cd919f8abe4690fb8b3b0d4db1a7e9b249882642881414450630c3755070246db5789df8cec6b9a899832cd144537ea8c48a10ed57398a54ec1f83521995a6508431f5d00eb262907f1be9d942e873e7571cecb421ff16315c00c6312816e38a61ad7789eba98e7cf7e9b359d1226a251af08624691c01d918209e167538360fdad570bb9e48a66cc73625f434061516a1db8d6ec59646986ddd09cc136487d9c35ef1ee8bb5b47d9d36390df69e076d0c9f10a3016cc3e1d02d82468f278ab0f820e68740b381c83d20b39199298659537b15d74a7fef318e9d58fa7afc958f2252469a6b1971c524879d06932ac9eb6676ab4299803c9d61902280669225c200f89e938481360d5aaffe54ff0a8824cf03a5b90385e0224a68b07ed7fca01869143ae1403b439e2744a0e6ec7295a5c74894037c1df92f8b453d932fa842a669935c8a506741ba8c4a0eae93a21895a6f7a46cd90022145f149c140c124e06f99dce825eb35016b2bbca09952af31e14075e6f22b8c3a1e14f279c39f617532751e10cc98d22009c6544a0fa0f2f6aa0ba2c1a27a098550732161d334693d2463a071df9766f45858bd4063d34cac904fc83a614e9ac6dca5455b8180ccb2cb8b7407e8fc03317650344a6ea75ad18aa5f95a6f2c7d9cef4cc557af9a8063f7816fbc584d952a92ea5051c47ce07a59fd8ee77eee119850adaca41bdf0891f7ed47f1d7178a4cfecac97019b990201a62126ef5fb11547aecf727804a9f0fd9d8ca2c53fcfdd26366595fa5fe27d1051bfaad549f7667ca320ca861ae236e5043273da73a225e604e7c717819b5db09c13b98d86609e522b8bcb7213ab5913fad7f25028c8dc1827203ef122cd44ec1461fd822c1460ba9f95dca14c84a7564ff10c7106dacd95a7010fc405b9fd215f442ab18c66fd8238538d3d3cd5549578a0203ebae11874d3be2747096fdbc362f9f037077e6df071c17bd4ba50e6f9d3279628b1b525d3dfa0cc3868b2bde805ab8e2f33c9dc68ad8539c5786547294e993fb1000550f7a9b95672ef1bf3e54bff13d37e71bb2063a601bad4406a6b617b0ece37dd611e011cd263936109a9667b62265ee04cc8ad330598031785a93044a8bdd2df060a1014dcc01a27da1c8e3847a862fe18c70edb70131b1c56e8769d92433821e6ada1da29a81191cc61104ebcb0f208d245d9e205fb16de0f74d7ab12a28bf786510bed2640bf54388b10539979368f09645644b5677dcb817099f0317941d00a291b2b8c3986029e84d48b4ae0f332499ad59af13ea09f8cdb6605572d88de14c8932c18bb6655a73e8314d168f8aec1ddea31de55b23d89a62ce6a77f97487a0d8f12713f80014a33a8ab4ad7c5e33caf282aea520153fc0e186b0b2bd485eb4c2797d09c90df4ab7b24bfd2403965bc124aec9e3931d84cf35e23c25b819dcd767c847a6f6ec106baff3009df62f63b681515bd14f2f5801c75bdfcc58dfeadd8445e0f68b95f46592929ab64c37ed2ee85ff9ba2437b570e0960e1d7a42b8e4205e3daade0e4c82c5ae46734884a5b14115b4c6100f777437cdc6a34b2d3158cde706f6330da90cbb9ab60e9ae32e33cc4db74189a7f1632a671f28c3907dbbb34cbeb33d3be02ef3fc0ba1ab4b486089ea6d198b5072def7ad4d89670fc3b9cf0ce46134a2bc02c76c3b76e1f0bc07d0423408bd194341533b7cc9807e2226592c53dd4e8fff17d9d5d99d975c0e9a62c7724f8181802b2740a3b431e61a12d295d51ca5045107dd84d6f22608b186a2c2367c3a52cdbbc3e303de3e8c78c0d6891cca8cf0435a39991533f41b9bd1e3d4c11f0c3208780c79e0fafedfa7b72bc17c4186eb57001afc1f8ec9bab4b28dd8c3a2418771ed876fce086eecc604b6640982ba45b8e4359a5e4264233660f6b186c5ae9244d170ab33527210a93b0626a2e4fb8d9830f23b29fe2b84d3050f7a1264764cb1acfe03bfc99a251c352e755a9f5314f5765ba33039626e37096c240683dea3090c47ce69daedd743ef4a8ef7097480ba89f13753700878d5b431988f00850b3e17b536579a605976c961ee0229b6d9e37ad17f0c9f574fae639a3ee6dc6f6f03be02ab1e6dafa5fdde32c08da0999ae75c57904153805025ca7611d1b9ae697fcc0ec34cff24f543b6c944f44550e1d39b07305359b3894af236eb9278d1b30c3e39c059175811017f7fa80db93e6f39f5cf24965293007e0575f4d7f91861cd3dbb9918d248474e74beebd2764152b2415aec54fd3c98316e94df31c24fff6259d76b6d9ff74c71145f4c2f2dc166f3a5688038768c9f4d28e71834a640dfc2d49321734aeedcea6d49252c02a83b9313e3e87853d85af969057a320e1b4e9fe783f0b5608eac625f306f517aa6f91e3deaac40b524ed3ae554833d3e303ede80c4175bba0fa34d22f21df8e9436653019bb8ed2ccb3663d519b3803b2611054609a46c9bcc41a625df202bc6e0ccefb03cc28f13c7bee1e3f0ccb6e784536c1d9aadb26d958b92e2ca77c68630c37008318a8cdd462545e9a0c9654756b423288c6b8355a39941d3cb24937902d4ee49723581e2c8e922edd09ac8fe34cb95bc4d3654f1d5c4b58f084b3663e802082f7225124e89c683e3f33c6e2669be20af20e0644c6e1a33ddb2a80511fec6d93fd90f008e0da67c11e33706f985334f88b14219605939acfaca4c8b97daf488e03de06fd267dc79653debccfa0c2df772419b10af29f402f1eb05f01e991209c8de77453c4922dc9ef1e57b3884bb2669197fdd02cc2a56c966e0669f1e6d1ae435c71bf52ba4d31400324aa6df4425d6a439f7141bc0b9cb20eeb3780281b6b9f62623593729c6c0493d009e2bd82527268b136b4ad4cf990aa350ec85e146433f5559a32d732042679b4c7b821e2b03edf70ee33207c136b56f18c921a3d791cd5b0d00633787de8e5887a08d61618c8226d194a6df6c14831588b367ed234baaa065e19721d300d8745f012dfcccfcaabe33ef4d6ddd610468f5b06fb624770b404a52c1240f470abcec8b9e641c146c20f488d23caf03ae192640917a35bbb088ed02f6
private def leftMask : ℕ := 0x275827ad17bf8b0635d42d209be14ce3e70121b70daf9cf436750f4867faabc6798bd8a6a52093143c3e399b3f3046b5e6d10646adbec0c40e45f3b0da4ca35e313b8d418db2243983e4d2ff75c13d2bc667d67c2014d7d5d0e7d2695f16f32e749cb2516c7858aeb858829537acf32caa464a62c6a83aad4886fe9921f98891aba0ab4b170b14e6fd23923800e2c79aa2d64f7301b1d4f805bf49705886f66df7d8cc418e8280665bf52d804e22fafa2f8f20d39953fa3f1698334e0ba64c860cdad730c8dc7b4b100bb9c649b6473388eb297001f40a403826c63d88b4c214b6a4635919505a233b91377694f14ab78744fe34eb1aafe191c5cc34e858434619cac10138db96700d293adcd8ac3a3209582100fe9e83e0564101e363b1d849c06d9daf93837a1281fca298c0ae603ee853152508107e0c1a4d7c5227c1da04d6af3027d1964db186e33a44c59df4c16a86e58a84fb02bcd90dd22900f5ba325e98e22b6a86448a4c796e8bc4794f8db134d001d842e1b689bd4f0df25214a104824b6be68b833d422f5c269967c304db5c378c11e6d826288b104cda005dcbf1010fe039ba4280432fc08e154eb9508a21fdb0c29a42983372e84ba62d4178f19174158a219d3ad60b30230b57480915e1683e6e6db878f330b9921ac226189736d5b21cdda0e36d10243f3214bbd2eddb8c75d67db83cf3a151916a8f64136ebfd228d5c22f85b187cad2a658c32aa017493c21e20ef066b2b48d2974bc31bc9bfad70a5e22858b195906ca340eb6450473f61c0e8df27e2092359092194fb1924a018e6f5764129db4842ed6dd1fa5d8376d36867def95cc2a52e9aca128d3e019787587fc089508fe183fca733bbde842c8a784b92c4cf7166b95212db064edab4c15b16670531dd6286ced134dba63d98d658243c491423ea721d8de52499b2b16615dd5db43b88e31e6be55e669eea58ed9275c19004d7d813402917deb920b02f997966e153648c21dc9e494e19b28cc1ce87b8bf978f628b7b6bc81ecbd09b80738bbc6a25759d189aff0117678c88940cd03a31a81edbca10c4bd2ecd37470ddaa25c85c904025403d468513188d545e27f10858314d888f307a7cdfa26461b848c03cd2246783b0e792769a2c17708326d69202f836e4daae2699a21c92e622e14ec41e2682941718798775a2883bc8b99371798258e58c6e0be9a9c2d6acb386d5043eeb076981b818e529191567aded3766b714c2212046886509140e6ae74061a66c6ba68134296849b60d7ece7b1a40698c5927f9cf17750311e5abab00c1d3c1015768d81444ae5ef83223af504c75566e1d205b03ae09f174c3116313f248e1b2cdd063e0363c78dae837a0ed9c668505224883dadcb004118cfacbcae4a89375381a80f2672cb26c7aac52a3905e049386277722c3d530076e6b19f8c70047c9970cf823142009a86296494c70377bc8a38a6f89414e5ecca2a4302b951342310dcfb925df670d89abdd9ba4731900ccba76281baf99db8ce5b6b9e73c47f962e6bb888c17e558163e8d87749b22d223706013308960cfe9bb59f1755c53ee5bd348f0c0854d155da8467a6b93299154dc0664db20fde5938649a6c1771f712aa1cd9f24d0d463cc22c6500f6eb7a094ba590719368dbc5b64685e06936daf0c39eb8ad5ad312f3a74980cc9afd22c2a8cfb03be009b5c9554265078668a85854c165059188116ab527b5a13a7d739301cc8dc2439243d936a175d2623a00d9a2f0095aa7856ba733b29ed08fd6ce68ed9226b966667d48cfdba50637175507fee012299c992c9524d7358588bbe701b73cb99374609060de54c00c057e1994b8c1e10d781e283d8130fb6f24000f6e3378ab2461e549379b5458bf9cb2a70ab18a32c80605212556af271c9e00d823f133c131c804fcdba08b896868b346489258c8a23ceebc41294376ce67dc93d76c63c8a2c3d80852f6fb38d9121c9c312639b444ef3647109f4a3600c9bac4c8a65e75e3ccd984dc2f35d1dda94e20ec8ab2cc112d2463b64cc536e9681a9b1e65af0751173d356db1c8fd30e0b13a1510cad03107e108094201f7cc7146d9258082449d3be61bf64cda84bea0d4ef936c7bbcea54911c09530b8a8380b2a9e69be26c3827103d277ae0de49a628112d1fc53ec5b827916a986ad54d07ea551bdee25351fe08484d924533d47b28520dc9ba711050637869cdb94dac2f6559c83af556c1b148e3e17a5e70440504fdc1523e782e6862648b96b88413e188a0601b402d0ecaf193281e937c5f71cbb9e3e9eb1638f01fd6ed73e636178e7b26b561ba85e6e8b374b1112149dc2416309e14f21f910b78d143c336128c0ee06e146d30679474c037e151499ae7a6dc7226b08569b00f326a0bc1a46e8bb9ddc6ef8c302c3cf65f13816b132cbfd4704f8c4e9a6031ade33cfb9ef88235fc4b01a3fc479b5acd27e9a299fb2c878c2e86e7dddf05963105502b48a177f3771c78ac0d1512fdb8b1cb80e9ddd9f620677040da1982a6718db4c6716728377e3b93b051b3693f81115cb3a61bc64c86432cd0e593e657c530c95c95e6502978c0927d890a43d22c86d8669839a41cc24f87140bf4a35af439c1ef25fc82522c1bb06130559f55caa88b4798a2ecb08c03e41988b5658ef8613671647876cb32f334c76282734eb12ef9d074550331ccdeec93738a9c8a870a3e6d2484cdeac3b57e045d226fc7851c54b7451031bbc2b6b663063cdc8cc1546da78cb86f80f5a308ac340e8f811d53c4eb1096822c34e49ea21ada8d8978dbc90f23cb58e6a13463139bdf9a6a589195dcefe1f975868507115d17ce3d7e9d5a40395e9dd927f198641c11cf4f7d634be0bf316740b6a1c19d26ce24e3a4c83cdcb6303ba41f87b466d7f0e011f083b3bd6dd15450ee183d3fe32f359035e41b23d3bf9b0b5ff2e5031631cf5c799424adaace02f20d591460f8cce932319fbb4146176719af745c6455dad48c0a6343b1dfc8cbc554242fe8d8e0b7a363b813058c682070c44cc2ee2dc111849aacc36219bc3754be6653830d0b44e03e01e3c894ec107fa192405ef70d434ecb86ba2585514c3e4151b3003c575c02fe8147087996f5831c689a13e692610c0ade0c517459122ecfd2b5cd220c5da849371c08ccbccc972d9321e98e806b0875cf51aa543b1b94d802f05712c45f2ca506153b2bdeba126ef334d62e7bd7382e6a542a4b961be08ee4ec32d130b0de174c28d20481ec79e9f3598ccbef10b11a31a83c546699f700c1a50a59328e7a042fbf2418dadecf246f4999dce560d08eb229177e8b724fe3c6417d14a99ec5a047d74c1d4c98c04cd22a2b8bd4e15a01ba80cfd2bbc5d91018dbb7edb584519028f10942abf0a253366b8afe33926a5d4f50bcd8659c1c4f819f5bca377db11dc282a95ebd264a2c4ed0276ac5802c767e03ded1ac0eb6b79e807026a06e11015b00543f7b5830b2c2711ea1d09ecd1e375916268d46c417ae9cc3966022652a2014c6146b3902adc3b635557711b1ac801260402ca5fe2e0a9f04c47ac7bd8b9c8380fe1926794cda42bb162589d4c2e01877b5a9d5b6933e32bd5ad03dbbc131b6dad0c164faf2c98424b134244ca06f0bfa18d88fa5863a7928185d8ee3ec45a03ac2da10c15f95d6719d36b9e05d866c075f9e8459be00d92f700820cbf0a46f0140285d2dc320c54149935b28574c61db6aa9a1c2aada9ba0f3a1614b5af32af6dcca57dba78fe43029c372c39b48135662cd96ef196e9ebf17a95b67f106419f3eff0e33e628b694a16a1f62dcd4820ce9047691fbbe5063359fa3093c42d2d778ab25ce0751de89010d1da523f71ec3670268336bc86fa134b39cc0ce247a374f84f8a5890c01316ebbb802c18709432ee83040c93d5a40e7df9dc165d4c713bbb4f5963b61b91482e124111b00618c40db4df09b51973479433f3adc027802a7240f66c5231077322b839142299166e34e7752bac10f71dfae21f21c8d1de34f89860dd32cbbfb7a49d261c92a5318ddecceee779534c4c724b5d7945f9e7cb365ac612207a33720ae17487563a3b38c3b06aeb1dd104e2d64bb2a591ad39b3b3793905c4162d77b3bb5fa26dd0fe0dc94c1bb6309858eac0c76f51152ce3844c2313faba5cf49277bd3962a8e7469396072c6db35858d9f166450b7a998fc0d203632aeeefcb736b82621de54c11b1a0a0f588810349c62cf0244f8f338bdbee32826ba89c8cb18a60d864cdce713ac9de08f1d23bd26ec45d641e4005995949d836697154888edc6b7e6aee8467a46b9188990fd9e453f01660a72f913634da003771437ed08267de312aa9d12796fe0d1f7b60750ce5ae0d5aecdbd79398da036038a5398429877e009222643070abf26f0812e922b27fd09f9cd712709f120b86349351d50af6e63306f7c1acfe04fdc23876e9f005480eefdf2e2cf6412a4ff62a12a40c588c9d7a7e13a119dad7eb287c871fce857960dc04c0a547bcd998d2518365ddb5481a7272109204a54c6f05d52755caf8a67b83e48c4745fc76ee7b5721156f5d387a14276699ae5d1ae75da6c60fd333d63085696e4e1c57007e0ddcc6bdd3d872a982a3d079046c680521bf1bf667a1cd2390fba49270c638ca5530814d8354aa8a8d1ddb609c110488254cf89274ce666f7a2146dd2351291950478171e45b7d134bc1e7b6756952da6679611fbcdc32738e714830fc7271fe23fe85b5aa93a623a644a1e6fccab88396ac4f4f438411fcbbd10900e834c950648e58b431310f011a1f9c06b364fa095cff9513459ae6c66910f19a46faa243fc53c8c5c9ec18a335978b2f89a457fea8e0b0b778386f18c695da03004f00e593048a8531f7d66254ba2f22ed134314d7dae1c605c1daa8b61063e0b60cd84c70fd9991c58a65bb81489a5c0463fd49103c599029e13d6deca6e637262c85c66d2909c881c405c97020128e85f204617370c088712e34403a0256b3a91c0e0853d3219c2045c610b661afad76ce65aa10c14b42429a319101c50fa80250ebc0cfad35269ddb10d372a0f5b845c1890e09b2a99716d71f7140dd086b1560d823614966170b1a1922d452e8b2e5554e68053bf0fc14ae5261a3bc8a54a5a4bad59f63ca1f6283e556f4835e41c2b8e3aa9ee4fc8053a75061bf168310cc12553b61650f6ac2d8aba89996075fc907d4a325a9227a3bc221f74433fc3997e87e436806758773a33d58268e8b342ca3a6f74f02881c22c121dc1c8359d906b8a2e69b8d5dc53074d102a9c17820b9d348c027145eaaeb189efc3ba692f0a808cf2e9b5e5386adb7fad3cce22dc13a5db2c819c7ae697138f816202b10d40cebf3e036ed19bec1f268005a2e13f13689de009efc33df9af158a68633aed1e5847ceb6df00058e77c3aded0871b7f467d70f9b51e3321d51908a90611ae19a162a465d5b218bfd7ccf516429e8ec5218a239d6998c5d182525491055f30229b1cf018e6d7d9a19cf0acbdd126599c2bc7863458a0c370f6881fe60871c0539a678937e406698791530cb1164b124da1dea2c291e82b683d7881808b823d1531215796694a7b892348899800b5d471c04d68a421e59c36ee524e34e1a536f23109fef86a2c7f235317da4ecc660946905d6188853a59f52e77db13505d9641c30c3b99aa158718cdb9469ff03541b3ac868639340133d140ea3275bc84ae9040baacb5eea22437857bc9bb36cf325df15afce1811888bc42ab2377500766a2e41b847cde716163f899d40cc9b0672dbe19d1078413d1acdb87d60132da1ce54f6d0697d045c2ecb5119c853aa99e733183cf406db3541660b9c7aef89d00d5a6c33e50af547cde596e9ca101443a250991281a928e7ae710ec82579934a981fb1db563ec34c691ee4e71f2cc91efed8761d90a068e30f49106ef2b2264713089005e350c0e1d5466a12409db1cf4c2a761b3a0cf6abb3f391e0a94ef514f74c938478bbcc41972ca8066b01b255b8ee0f69e714d40d0b1438b9ecf9c921413262ca44932e922c1501af056c70813146b107d8aa9c896a664d03b8d31f437a38816a354db7485bd7b96a487c0b57dda67bf73673cc18bfdd66ebe2480dafd660baa4d998c30934f598d2617819eb1b3e664a66f9594f08c8440dfe8c630e26797f7192be542e4389c8e47863dc137c35f385825ebcc510e380220733b74d4303c9bfeacc5e409a91700c1bd598e38a33c42aea7f388f48447d6353314cfc67c5681002ca1ae8b74089995230e276354129d2d658978a490ac7863a64c57bc6f9737816ec588b35779d568c22629fe56707b4adc582e1fb0bc24c308153ba027ce1888020a3d4393a70f41e748c823e3c35c5930b70e3dc6fdba7d079eda12566d84f43990f956286355b7a69c570800094b89c6e506fd4c70405506e0693749896e62f819a5b6454996439933a2bc7a1511aeaafefc2712840b4564b664df4397cbbb621be115347e36d6adc14e2c64e8712858822d13e33a9d68cd137723e71e9e828e29285d2529d5bd1fd04d666abf4011c5c612603997d06ca0b57638846840b48ed60e18d962e1aacc29b09d264d8e08ce0e06c42b6355515dac9960f79ae5709a773fb36cd3ced49f3d311834dd3c7c99605418237a19982d849b1b8da9997827cb397791c36c60e3e1a12cdb236ffd557ccf40c31433bd5eea2f8256f5b43c8e6c328492008d63089150e583eae226b28908f5865174a7a5ec43cf8d5b7aecb6e161b6739ec3a258223de3055e2cb4ac0e38f4a4e802239ee273cdc32d02d1a4e6f97ed5986c1264a2b8868cbc0540e73c1910de205a31bd92cc128a1c212715c617b1c468a25886f4b2590ec9a0b76c734514d40ba90f09605d39cc39e61c350e86ca05d59304a45a22870c541ea40d95add480c07fb47069131d41f08e1ab7eaa002f8b98b3a992c6b282311404e4d77cb6bd3894f0ec17e938cb4fe02352b081da97d8660a30281372f212b0281a8721938be84e55685b4d1f42c5a594269b9cc092c047d9a6c9ba6a48761dfb0631b951c1de269becb33c91a6fca3c732b952167e200705bd22edcc032608cb36de065b4019e05fec882a641c04488531384312cd42a29804384e4afdc32f93848448e2c65edb0044035d3129279832500be35d15c0096306c93073e23567681f28bc4b067d267587aa57b42a20304a46c5e61f578ce3e6a6df3b84e061d73290eecc8495970439b8551c2765151056b0f615b87b48db5867573b107c67ea76f7ba04d9a8e6b51147f3eeeb9762a2dca05c7af658b4d63a34e0d117379212863f192d81784be7f19d6648c1c165b337aa0e702660a7c5548508900df4d640ce16acdf2ed8fc73b633f89781e41e2496e3114320479618c6956d2721e50447da504209e90aa82f76163b5576fc9e24091a6c0eec7f09fec93b425475467db904bb560df91259d6b6cf9d4d081acd12760f98466a8e27c3b074f75565a0366668ee05d117329f066716e2021a8185d839c9a62ca8f42020bd2ade05067cd17c434e5c405c7f06d9839b7da9649bbcec453110a577a28f5798919f41257fea80e59a7aa6f5ba0447826b9f94872302cb932d9b7e4fa96c0cd1704d1e4e6390b95ba854da4160288c78effe0c53f0419aa3c01916c4d5ee483b19d15f04a8360c304bda86cf0ffb2d6d0f0ffa9299059571c031fbb06ec450aea9aa0c9966cba392d7266c6b376098529c0c05ec05a79dc58c23d293eece401df30698203e55027d17a6583a9229983d9bb7c08207abc2bb438b3299c073ee3a7791390f9c1e0a111f30f13724bc22ff4c7906eb738dc21e72b116690d2c4b2f966446a52bfed93705d38934b615ee1218cd36fc7b73b28c896d891e4719cc5bd31df7354109c6e182b72c018369a0e4b70e31c811640a3ceea0174855897dc51453aaa2a23807687202bc51466b6978299c9d9469093a6d0cca67ebb74118c0b84bee6d9271ec27ce117fb488a3ff5b2d1180d56d2b30c95108046df05ca004c207f11a94b93d2d6eb565b839a621d01ec1c0e94e287543d82d5d2b87136930f4b17c17fe9308271ac07ba8c4d582ea4c351c21f413e2140d881ee075b6b11227ecfa58df346dc0a232bb15338cfe1263c613323dbf8cb403341c98384836f69feca35c2a8839a0aca722c07b925f462c77f22111a764d11efea684005db7b4b7adeca3ea11ab2ec3a4749f27a997f8d5843780bac59f1ecec9a77d833085c418a99c459fe323be23c47985a2cbc2c93a695bf10a999247c527138e163c7033413a01e98847387d2c12e5763bf68b882e0887abd796881ce02aeb3319b4264826c8fc8d43ab93e9914c145d435c35b44812145037b747926d09723bf54c264d0721da7e4914c7e023c19ea346a7b238319ea67bcc1b5c0c8b2c143d11449aef7263b61c6107ec26249577c564335e413bca5aef4053366d946a554cf5a5f984b0b35cd9a2514de66d452a1f09ea0731fe09d656e076d6ae6e4486d3a4986e51699db877a5b9e6d127275b5a3e15a62f13bd2544bd81d70e0edc24431a8de999a0de9b669eb29cb1861389b3b90f6ea912b74d3967631d08fc8d08706669575bd58e1a5e1fe61ce9c41743ef69b46a93bbe1304b80baee23944d01bdefbf19abcc2d257ae19ca2ad3757ac90e46cd3685351e70d1d7cf87ecdf5d66c2dd6e8bf2d630a26653de308824c38b16ed8c204855a31b979e51e37573d4e58ad1b7064028980c88528d10a81586266aeb41ad4042361924c8e60cd19db985f3339b3afa22440c3016c932c9c182e5f302abc41b6413448879ce1d418db3c00c4cbd159bbbf6d31f6106c7a9d6d0f700fda73c53042929177e1900057127cd31aca8400f81822f4bf8824d9bdde86682fd9568d98ee1a7506199f30d877209339dc9abbb11584d8f12db32cac9fbefc1055aab2e79de320b5c30cdb66304504f8d8aec6c7228766d3e2328e51abf590e0fc69da89cc2c993a93d29dedea7f5df7644815f00890cc8c88e7b47b19855ba6d36700c15c923d7fec1eadc46f8b9999f44092470f0195286adc3a0d2bf19f6ce502e8c6c3ee0e50489ac9f9ee20b00c3ff428418f7b732589017ccbcc1f08ef66aabee9d71c2ae706c1728080532370a214e15649dbd84061b244fa3d8e1807aea151711e55c466a612b295ac4a4b2df8ff73c80002510073c8a2010a58e44e52848d6805a01706711ac21b59f77e7f2914b04550cd718674c5c74b42f00a77edc5c19a18374c523f79c77b488da66e9250b83b0c154705d93e256427214317d4dacb08a2a0c59f90f0c7095d21a5c631df1140799ac733f02a05c42c463242b86082d1400c15e456202afa8244a702eca7388208fb1ca967736659a86bb63fdc26256620763306e9791f2b578582f457975027695e13e61816438d0724592e198395dc9b10f31145c8f20ebd7364192fccf214d8c7a46560e309ceda8dbe3cf9336ec37e63eb0b4d9bf44c753a9afdf45a1e31d3a4e98bf5a11a755838aaf03d0a94d8196675dfba4cd0f6f7d8f12257342c7b02a51e7626027b2e9008346eabd86588cf8455f7199b47e7f913a91db36234ef845bb28deeacc08031c39c254052493093641b36a587088ec247029d25dc1464e9383a239047c1320e5a9467eadf8965adaccd6066a71895800e95f16947c0d8a367312aaef2a667dd02fe985dc1dae0c9238419b27cf11019689625d95d82c8ed1333bd9346284c3ee766d4218335c0395cc460266a57fc7b86c57327d3c5ab87b323933c57135f3f705241546acb371c8bcedffb32f238951c2a700681c0c99c7a8353f8923d04983465b8f536c65eed1f68c801e2c74b4179ca1535238e85b4444a6872b2d4148f4718f6469925d3470fd59c52391de51cbb405786544bd0bcf8609214702d2a8ca9320f0dcabe7969c46f82582ec7c30976d992c037542e589101c3fef09ffc0c1e175296c29460402e869083c04911b8c188616e8344a9fd8ddcc470805f40efb8049ad58e3e642c42a80944d42181604110cdf2611ec002196300304dbd808cc18cbaf91900c834e62567b91784441f62899ecf47820415a84d866e2e7076f0c1b420ff188c48c7cec26ef92e6c63d42895cd418a2cc5018f04b64d212601eb9520c25179b827e63ec258a3f97d156e13686558642dcf27db084d0428292c434dd12471e280d6d700e43868c820ed4cf8f61bae89a91da6ac6dbebe21c6b206c0855cdbdb157c08473e84f7c3feccb22c291155d3b0e208320ad3b89eab66d1bbe45962a4a38224531ef11d61247660def14b76b2d0462f26fd1c0598aec3f8e0811fe47933a5a30f7d8793bd9d25fd62b2aa29cd0a936f51b71bc392c59f17411004d10a6af6bb129094455b60bd9f99e6025539381ee24db6339e7eed24c3000d6b2f4416b28199e77ca4a3f1b729e916606f51f21eb2673363cc5dd400f27801b7c90cb48fd69180f9a65ca3790b8c3e6cfa287539c941ae53505b1fbf24a0778830d4c25c7272a20673cb957f0dfe6ddf674ac95be5d0cfa57a4c127364f7aef1c08e616075eb006a8996465d65aa6df251f3b0159169f4ae75fcfb4cb922a0d39948dd84489e09010ad636f0131b26763446b7eb1ee88227ce5a23dc592c0f35189aa448675a624100caac50bd254943e444427a59d51cc49a22615e381802d06d62a19b046c29386f90096bb2d38ad0ff0f22e6fe321fb20a1c5292aca2cb4f12551320d632c5719754cc644a017a77d89ba662384c915fb56456e12840d8ae603452e93c063e0144b589362dd0158d7e603edb41130dc35aae42b5aea3844be4c6219b878c3e92ce61a5cce0b6c8f673c49136d47f3d99dad8f98b88fb54d1d78620750706afc495339b49c6fca57a65d77297e9770d99a0d1c78c1b1700d9c74c2e33cb5ef0d064e788323d45e2bd6ab08f7453e33074d829cf20e74dbb4c05a61b750bb8ce847ebf6090af5d64e3aa4da5ee405e3445fe4c8c92e35561ca83076cfba4f1ece68e9365c0f9550dcaf419b6a9d286682fa066bb37591640bc85db60fc240aaa3d87ba8fb8469c1823c9121e99bc116e0f439f30ce2eeb1523b29cb62e89cf190e98c3ab788b9815d1f10a43b3e8a0de54467cf1805dfe41303d018d07c31c41e631c663ae0032ad7162cf26c297f70cb806492a6268c7c091112808d9e495233e541c24c73a7ba076c63826b4b5a05d40470119b0fdf2ea622a46ad7dfc9a07f9bb0e81e7e113aec1d22cc2746180e8cc4ed21f0884109b9bfa117045046614f1a4332304d20657d614ff1e23e878c80c496bf917c45c4651fbf5d93ea6869f360d230954b846590381d12c03fdc2c098045435b2bf8cdd0185385b79ebb7b84b686a0418048c6758f3ca37c4f6511a03eac965eab2402e564977066a0b7d5f353e77b249cc3c1089b3983ba4fb8701af8970e91504997aa2c0c56399c218aa13f23131b89c6299908420147ef2f2e92929c81c6d0b1e688d20a0a17028d919deeb05b3d16486722709913dd9676dd4235a972e541420b9a4d64d50ca983f6437fe32011878dc2fc2bf18bc490493f3543146e2c1f267456acbcb626e03310100bf3b6691b34bc12725e070f9c8a74a17134a8f0e8c871e79deb1957132dcb10d75eaa098bf758f240c4469291d60de37ca39241f8b9ece30920bae4a0512e31cb066d17dc8b0ad04840bef2370e042f27a98c61112c037913091b7cd683a3fa206c8a34f20861af7f429f696049c6c5c73559dc7edc0960829f88985c0711375e5f92fd57a8cec459c79c711a1acc31040759120c0e56fe1745589d72be3a651976bc06637e8b85f8e5c587d0654432c52c3a4e811f5ae772a88501f54de31ab96629a2e666ca7903be45ecfa2b5263cc39bf25537c98e52c269c643e92c833e581d0024e906cb14404467634bd1829e1a7c47749a9e764b80708234bd40460ad18ea8d308057616894f626b51dab9879ccb16d07fe6f8843003bd351558ce4eb6d54084454218e39aa7100b0b9697dc27043a5062175838c59de64588c3da622b71cf08f837c8c2d0298e2af70e616d0af020206f1b9058c7d631a47752a007f032a3b99784cecac78808dc1a30da2b798a6400feeb8f15544f86160aaa2a481a1634dd04487edfc1c384899cff1a2972c7e4be813c1b435dd3c60d79120b9306d3757209c508fc0a1573a4a8e3c765a3b1aa28e047b31704b94a2b7f39a995c5417306b861d0b4c465dd26f3c4d8302059dc31e493d31dd694b83fac30d240a7068a4b30b13f8d490be510d0452a4b3cbf325a062e93bd31196a8f6d354d758ce50c3564db0dce1e4727093cd0823f83e0c8c5f0e5b166ca11440bf0266c614cf8773ee39a5cdb66d436dccb51ee203b6411bf58110ab5e7beda30c4427b42b8c3c4690361ef0df05636e199698845c6c6b1be6104ebeb2d68404bdd0836b47da8f88b52b62718ded06e80f09378723ec56730453c726669640cb15984823f059ff976e983e91367786a8071891405ac761bc1db08ea27822791da18129c13403c6082d3cb25e1122b9e0ef3a8f0cf1a06d93e9b0857cec047a92b1ce66532031e84fca4ac5b962be5e4a526548a8499aa24d202177f70f253705c6427cc6522f19a48e992ad75aa695886c5b92c58439c6d4237fb6f4409223d147a49c8accbf731eb6fe0d932644818ede8498c00aa5d5fa62004014d9e31427b108c6c744a2b6cabb49c43b5c5b3d7bd7ae81d786110846de32969aa6c0463713858e0c97f10f22adf597623a7319902d34f231e4932d8d1e335f311cd3649410d479c32c612af5ed329eae7d7b356b5cda06597f99a06998e932c4fa64fd14a75c199c49e1267190254cb47c69eb3c339aad69b867b028d88567363169fc836e76530c995d6540bc438d4a200c70085d4cc851461caa39896ab56773f1fdf90b7865807c4fd32c7fe9eee988cfdade16907aa4cbb20d1bc2d8bef464787219a0680d9b5815a5574322498eac454984509ab7eef220a7f75655861d961ffb74fece83d29f3a1d20f216d2fe05bf462a163de1a2607cfbe4d93d6c220550c2168d6e6b44949240be0e39d69dedd53df97249b7a6841a9b1641ea3ba28d6fe0f90e1c94a718c3bc8adc942f48f215d886212408f146c3ec00a20d02d06da5a3bbb48da72d6f5728bafdafcab18f88db62be27a8cbe4c10f2555109b0f53ae1ad245e1b76cf3e709e958ac18b59914868c92a2e6b1b1c1e444ff25c360832dc0dcbb5204e026aa703e51986657fe2f1c0445dc6277b3e4ccd84a769779ce004a52d5bd98f92e581581110e0d1a576288685c9084d0a9a1894a01111137893986436653c0e647e720d10bd1c0a4cb9792c195425f6142f8fbb8b98a699a1bbdb7af38b6a7c5f0ceb97075dac74c1b2541b123c12cc5252fb25d96540180f180b37b28a6a96083cc632bbd0a6db1ac504f3e028b0a563e669e01c303169ecba231066471e41cc1e86db03636d92fffc42419ba36c986c10f5f0886cfca96f21e35c661a24bf91ccace1074cb322329ab458fd65a8f946537714d8a14cc0ae3f5d95f50e42de88a359049832ffc18b98b7ba3bba94004f7f4c09d30dc35d21d38401a93d623121f951ce1545e61f3d4d6c008378fdc59d6087b38fa8e585882281ba2024246615157a5c2de411b19379874d5e2408b5b78ba25b89b9419976d450a0a4cbc0c50a30bc18a08dc9641154be99ef43e3306acc0a4d1a42949802796748f8ccada9067b4f328921f753788fc9f22f236659685460827857be7c296069aebfcb22b37c630ee899315ec32e8ae29f956394d33fc0ca722527494910228e5dfc5114fedba21d0aa85bcac48798aba8347c3a66081dd7acf4ae798b66cd8a009d82c0dca6dc3f5e398345c5838367383cd97bbcc8f7d929d708fb9a50975ac51d528d091545cf0efc0a73c5e68390788fb8e046e1277cc0526856a47284e945432e0871cde2264bd2ff9bd4a8311bb93846dc7f60e4ba8cd9a40edaa9fda9c0ccf5bb8b3a7b8dbd4df166e433fd77711020995c9e167918d7215d220e0b1f9864e05f81bae5bac940719dfbf414ea2e10a618c38a422eb2e1fe508d19da14ccf63403d29304d3928d678d31049268a5789f4cc72f51b307ea98a678b3629844824f226cdfb2c1d63eae849f8e31aa7b509db9cfe0598deb3b46f195151945c18823b6c784d8d1d4c43e66f0176aa427090167cc9136e083dbdc9b3458966ca3b4d4aeda6d2bdd3c8ba167a430e843201e74063b4c85280a40b705de8f55f837fe0d82d55bf017b646b22b08975088f52c67ec1d039e160842c86e4993533bc0a7d893c68221bdb20fb1b635df24258e445b7e0d82da42e41239930774808cffcf238f900e0ef7fd41320665f3599a7d4148476038e0a9ac0b1d54a0b364d777ccdd05ac8e75728d378db1762f5e82d895262087e9d979040e33a7917706e536b563b8e1f2515142bd3fb2604d620f1a86067aabe0c348c8c492723315ea89dccf20ea93d05fd73d83e201c5725d7a91fcd9aa48e708fa8c02cc121311e2c7a3a32c933291ffad2219a2cd8a64847b5ab858a812471197a1c82ea2247bb4e572771151061dcc0cea32bbe8469cf3171e9a0f8af08d0b06773823c78bf085cff188f1421e38fc824231f2f441b1cfe21b6f807b8158c64d3a060e67c611ea35d314a7967005443d74c33617b06987de38e599c880e8ceab37accc22341300e0e05e271703ab3c4fa4db6a65f67acf0e6256519f9283c71fe8dec6da912541137984e4251406378a41724a633855ec125f55505b750357e94be3c09d012c2b64ae072f8de770d69c69eca100d9e34cdba61e52ff6abd24ca1bc03d46978b00084b06d980bf3b0496091a2e8de2f2318f8530a2e50a1bd37d44c5590e8ab248b9212f3056bf03b437dd6259be89ce135f9cc8c8218a160f76622fa9bc85f78384d7f068a0d8de2bc926ed887cd5ec21ddb32e74162fd3fd09630ae8b2a2fe922b88309c808a16d94405b81cf26f20592c45e27fd530c3dd88f65d96e8b09a02bbfe311d120c63238c97d343d8378b196935d84e58b176b093bccf8aead2e44ac372a70b044021c5c8341c019c42e2b02b3586e414a30419fc4b216e21acb516a6f58d9aef14f4c073024b53e0e91471eed0c03d6ae480412087c9380639073ec1c2f531b9b840f48cdb3215e4b3d8468b55a744c814234810b8993a6d242bc9992f14642e6135da0084578c3b8cd506e8771f0cdbb2f50a60d91066c731302b275f918666c0a815d222cd591208f78418b6e601a8494d3039d95e859a581ea8ee0e904c32a76dca29b2d0b7e3c971f60f4877803e1bc26193341d94eae8a0f8c873ed30b25e1a3a09c35e630450121c4110b3c59e2738d3d874d25e6413ce57804ad8f44864d28598ab7e733259b81cfdb64195930c1886398264897336e7db7d895ccd0e3001b8aaa1f1e6dab7a240cbf86f397418a1eb2bd62d94a80cd22c915e862782c24fb3ddbc2ca2896473d12402992ec51dfd9813c271b79300823ddb63ab6c2d466d034133045872ec374473da17ca970d8a416144736ed9308c84cd3a40259559e742363589a9a830b3d8d1264e030e349b646b00febf7338e2e20cc3edb0c9b0a35f0a401d441954b3600b994f1040634c668b5a46dcf051349cd91a07531b819724c16a202f18c86231461a80c457a2765b28bbc277a7984ecaf349d9ba5bf10f345ab6ec9a72f570043cab5088976d6394096d482dce750b429d7cc08adcbc8472ef24af01718003e6db670a842a57c3fc8ba6789c625b76154090f5a39309b1576cdc9a61d749ad8c2607502709ce66aa311e82c3e40a22492ffea42f871484c28c6f84b06b2750e1f23635997ea10fc0265b3504e3463c6578d9203cc3f20459dd2d588688b922fe65757c343cd5a32e0a601f8dfeac09344de15820f036fc3c48d8ef315d921ee4c67cb101888fbb47afe8bd718fcc7e69a01a2c02366797894828f6ce3b417a0fac23e66c7b9acb56162217f987f0059a7370989ed3f346e98f24cab0e3b53b25c8be8e1b21bbe23c74fb71df383a0e461af193d44366e11ebd330265c9b2f29fbb0cb1a5ae22a4ac454610e2194fa02bc45c37859b8442b6a18a6490dcd07781200da0ce4f51bdd9cf2e8f761e5542b5f5e6d018909fa288f9a570ddb20d3f29bfb48f45d15653b304e3c28c711648c628fc9e498919cd65a706f10df9a56b339b870f3ae8fff3868482efd9a509f01589c586ed78608f705f192116f5240cf145710a76198a2cdd13dc98ff15437a69ffec04326fecdd63e0f1739d036c95200d130cc88a6ce79110adf8e70b76a5fc4564726fb791aacc36c81a633d2a92b175755ddc10af1aabc11aee04cf52b1af2c7b7cf8661ef891a0e717b5ddb84da9ea0cddb479837226e0795df76e0298063cad04619665b9c8185280b71bb189492e1f73a341f828c236111827c55b695ba1dd0a57407f1f19bad3e9b37b43b45758330119be9c95a22002da01eaa66d4d25e1b0be6d3e4bb9035e645209a98441d063c5315348a17cc026668651f15e28c8fb6fc42268fcd81c9deca227147f217e6a95a5d930bd209a9cd9324d4942d8b230d91734c6324029dad5be97285aee4894be1a8e5009b9e5997310f1fdbec326d3d872c5ad9b1c02ea11b122ff615e926434a94c21b848fcd80539b2019b401c9bb06908528d91f20a134318a2294b9a8d861477aa5c58d22eddb466c06fff45ab19dcc6510264c43d808c944c2a1b98aecbcb51b89b0b5004c001b9c185cb620025934ea3d6e6a7260245728f357b48f2c922a94967d96db2748313c05ca64c24772abb8d7623a075fd24cecb60aa31ce54f16ef9063df63c65b711951bd85c766839132a5fc6450b58c4d0fe27893b9fa9968388b22d2029b32671874d2ef320a5cc05142dd0a920f59031518871da1074cc106567b51f1d00caf91761d929f64ca53e117c0bc686a0a7349f2268ae3206c820ac7ccf05978ce987d638037d9ecd44ab39e11dcc216076fbe01f862dd330714cf94e14f16b58d2c8d1a789afa4d32ad9fbb02a5a26ce1e300b8fa46c534c5316cc411985d97b8ccc07085e89b2dba265d1300768db5b98655a5743d5e31d09b6cf8c668216abbd97acfca7f91b05dc52017f9d524430eb2d53c26006e5fa723d5a994ff025d089a68baa48e18380c8b469d3b2030874dd8325d836d45e057729b7004245e24249f05a441c25e1bb22ec6382755310b58b68ca887499164c23f5177de6c097f40d952fe80845341b80ddc272e884f2899cc803738908d1823576c8c81859c5e5c9ace60df57822603890945be019139214b37963981484b5875a246e89fe20a3b27191a4dc8d28e53b21c88163b1627c9abe54230c6b9c67d02940781aaccc21411d48304fce47b327992019ec03175d869d812d12d93b0bdaa6a2382d8c7148e823248bde684fbc403b3c68a21c26b8dd84cf87bb39011216810037c50054de82d63c09c99f133203a8cdf592efc423d92a4e53da93894c40c8e642b713c181c0df262d1b1fc0058277aba00e407f4f1c519f1c4ed921903ac40e4b0228dbfba83fc14b24b4b7a2ec3a231d0b28e0bb71cd9267c168f0295560c32e7cf5f9200a008f366799004e12173e939308d22471e57c87ea7468224f1aaadbc5067110b9cf26d54e4a9811de6a331504c9843c0f0a628071f17a250c3f00f9ef18239637068e55367cab1caf9ee3371821d70125033a2a51bd77c01aeb9a23c69c07289568ca45c6d11a2150ba7a5b72a81ddf4ccb664b9228e4ff00c8dbbd8810f1744b88efe4cc93783fcf714ca85ee13c5584eecf7820225219436c12893c3d4f36fc00128f531b6ba3ba4d22cffc337258a52996b051339ac4e9dcb0c709a869b8d3932c9ea2aeb31d385c556fdb6c8712eaad43c351e3cc0f1795bd22fd0a3ecc3e541a8c5e91139e9bc3d8607c97b920b92c77c03401b0c232ff97058324f826f3368384cba16889621c8f882bc35ef69329c604e45cbb0888c69e6985e88353240321a7a2a86c064c11aa14c5a525a14f4146ece1a567db91a74023b02aac48198f09b3e40e0bcc1947c40d000f511f0f600decae7567d3ccdc200217757655a0808da92109d5453226b31f0cb8073423750bda2e50de770495648222740497a4c150edc3943f921944ec4646384e357321c9eff0d81e71b44bb8c447df136e191b2c2ede300598dae658733b6d542528019684f9c6cdca25a10e356d9a3493fb8424806bdfb568fa74430a3d09f9ce86134e71534fdfb350828c115fd2731b845a6cee150d1a60440be334c7f89cc1f03dcd908c88ce0173aa48e3084222704f8d849bb0121b205211f9e3a99580e807d91e71b32aa6e5b048e390daec862fb801d9a0943e798f1eb40ca63c18a32fc81803a3a66484f3203116bf98b60a8f0e8d8170468564c8bd6d35162478b9cc7d7642baabd9810724aa62d7a2b4e290682df2cf062b211b8d0430ef5a96199115085ac2e19ca94016ed33433619464ca2184fd38807aa0182384dfb350b889b2f62e6c8663054232146aa792f81a8a645069cba05933cc3718526194dda320fe1b0267726550f00e31a66ed1d013d19421d06141f8b4ad237a9204fc40a4998b68ee451c428424bbcb2e120348b09781e219e31925d830455e7b420aceec230e1bc9745dad7cdf8206abeafe5d9f0cc1ef09e35ca05f626615e08d06ff1da92591b10fe0488185e03094db343b3d4162a442b2011715937e03a97ccc5e62e6ab829911bd6e8202df7051c5466849f20e3ce64dd54348808e70281293b34f349c6ebbdbcca12534e87e9a887bc63841f8228fc01742cea088269f23a8f888b8538b209eb0b206ceaeb037b82096b26b17c5ca01ff42c79882c64087546b8a6081e02b7b7acfcba2c9b006ccdf5ea53863c81a421237c48e8380fdc33ed318cdce48045517c553845d39edd09aafa21ae4b966d84063ae782d31f01812e96a0ea67c927696bd24825c503398e41d2c8934207ede004dbe22b6518e79507e63ab5cd530491e7a8d197ed80dc798efe2b70e089911887a38740ba605eb0c066f322b406d72c6b18524aee403a2f00ded56cef5415de3f6440a6d498569df1930bf5f7e89f840439d59d8d9c7ba569168cc714389198e5a4ba2329a29ddbd657f01040d54782a0613214ce1082bcd1a4082af80147314e5862487448193872a636680885fb3cc14602d68866a2f1eb2ac148201a04c5f76ec0bb43089b007ae471b3961245c281b3fbe93851cbb8250db604220e28461a31005acc528908db61682d1023cefdf931619379fa985e421eb6c5f21ae06e213b66c2de97c159c3ca11d4fa8784db02c4916ee70878ccf126d1940efae29432962d2350112236a99c3e684640b92155d924718bd6b081e64714320691ffd33e10110640c922ca942eecc1c18c79809feaeb21ed3983c4cda87e8f1537085f1ed029143206899330d8bd1766136a3b4337c6023a332d54b0b723a2248ddc44f6260b18e5e4581631891a89bf0792b160cc95e078f01801203d8b76196407e18f7fc2b1c5e8df4071543d9384433a3464f507ffa3201bbf4c0ba05a98b291e844f53272849a1579834c816df42e87351259d30560d360861fd36d74647982bcca6e31308cd01c15c78bbb0c00a61c91216c8b24690c220991c0a1254d918075d08c83bd2284ba644a2c643d814ac1f64c43aad1022c5b102b9c926c66e352cac301ae14e5cb2d817dedaf031909c7eb93c289a92461d6630de034883e2335260ef165804694dba98ec70b660996f224fab9a6b65b2e283a80d290b8628d5048326b8ee40e00d7a6d54fbde01e45b2082c18210eabd0c095371f923473a740db3d60a2b61cd919f8abe4690fb8b3b0d4db1a6e9b249882642881414450630c3755070246db5709df8cec6b9a899822cd144537ea8448a10ed57398a54ec1f83521995a6508431f5d00eb262907f1be9d942e873e7571cecb421ff06315c00c6312816e38a61ad7789eba98e7cf7e9b359d1226a251af08624691c01d118209e167538360fdad470bb9e48a66cc73625f034061516a1db8d6ec59646986ddd09cc136487d9c35ef1ee8bb5b47d9d36390df69e076d0c9f10a3016cc3e1d02c82468f278ab0f820e68500b381c83d20b39199298659537b15d74a7faf318e9d58ea7aec958f2252449a6b1971c504879d06932ac9eb2676ab4299803c9d61902280469225c200789e938481360d5aafbe54ff0a8824cf03a5b90385e0224a68b076d6fca01869143ae1403b439e2744a0e6ec7294a5c74814037c1cf92f8a453d932fa842a669935c8a506741ba8c4a0eaa13a21895a6f7a464d80022105f149c1404124e06f99dce825eb35016a2b3ca09952af31e14075e6f02b8c3a1e14f239439f616532751e00cc98d22001c6544a0fa0f2f6aa0ba2c1a23a098550732161d334493d2463a071df9366d45858bd4063d34cac904bc03a614e9ac6dca5455b8180ccb2cb8b7407e8fc03316650344a2ea752d18aa5f95a6f2c7d9cef4cc557af9a8063f7816fbc584d952a92ea5051c47ce07a51fd8ee77eee119850adaca41bdf0891f7ed47f1d7178a4cfecac97019b990201a62126ef5fb11547aecf727804a9f0fd9d8c22c53fcf5d26366591fa5fe27d1051bfaad549f7667ca300ca861ae23665043273da63a201e604e7c717019b5db09c13b98d86609e522b8b4b7213ab5113fad7f25028c8dc1827203ef122cd44ec1461fd820c1460ba9b91dca14c84a7564ff10c6106dacd95a7010fc405b9fd215e042ab18c66fd8238538d3d3cd5549578a0203ebae11874d2be27470967dbc342f9f037077e6df071c17b94ba10e6f9d3279628a1b525d3dfa0cc3868b2bde805ab8e2f33c9dc608d8539c5786507294e993fb1000550f7a9b95672ef1bb3e54bff13d37e71bb2063a601bad4406a6b617b0ece37dd611e011cd263936109a9667b62265ee04cc8ad330598031785a83044a8bdd0df060a10149cc01a27da1c8e3847a862fe18c60edb70131b1c56e8769d92433821e6ada1da29a81181cc61104ebcb0f208d245d9e205fb169e0f74d7ab10a28bd786510bed2640bf54388b10539979360f09645604b5677dcb817099f0317901d00a291b2b8c3986029e84548b4ae0e322499ad59af13e209f8cdb6605572d88de14c8932c18bb6655a73e8314d168f8aec1dde831de55b23d89a62ce6a77f97487a0d0f12712f80014a32a8ab4ad7c5e33c8f282aea520153fc0e186b0b22d485eb4c2397d09c90cf4ab7b24bfd2403965bc124aec9e3131d84cf35e23c25b819dcd567c847a6f6ec106baff3009df62f63b681515bd14f2f5801c75bdfcc589feadd8445e0f68b95f46592929ab64c17ed2ee85ff9ba2437b570e0960c1c7a42b8e4205e3daa9e0a4c82c5ae4473488485b14115b4c6100f777437cdc6a34b2d3158cde70646330d890cbb9ab60e98e32e338c4db74009a5f1632a651f28c3907dabb34cbeb33d1be02ef3fc0b21ab4b486089ea6d198b5072def7ad4d89670bc3b9cf0ce46134a2bc02c76c3b76e1f0bc07d0423408bd194341533b7cc9806c2226592c41dd4e8fff17d9d5d99d975c0e9a62c7724f8181802b2740a3b411e61a12d285d51ca5045107dd84d6f22208b180a2c0363c3a524dbbc3c303de3e8c58c0c6891cca8cb0435a39991533f41b9bd1e3d4c11f0c3208780c79e0f2fedfa7b72bc17c4184eb57001afc1f8ec9baa4b28dd8c3a2418771ed876fce086eecc604b6600982ba45a8e4359a5e420423366076b186c5ae9244d170a933527210a9330626a2e473899830b23b29fe2b84d3050d7a1264764cb1acfe03bfc99a251c312e755a9f5314f5765b233039626e37096c240683dea3090c47ce69daedd743ef0a8ef7017480ba89f12753700878d5b431988f00850b3e07b536579a601976c961ee0229b6d9e37ad17f0c9f574fae619a3ee6cc6f6f03be02ab1e6dafa5fdde32c085a0989ae75c56904153805025ca7610d1b9ae697fcc0ec34cff24f543b68944d44550e1d39b07305319b3894af236eb9270d1b30c3e39c059175811017f7fa80db93e6f39f5cf24965293007e057574d7f91861cd3dbb9918d248474e74beebd2764152b2415aec54fd3c98316e94df31c24ffb2259d76b6c9ff74c71145f4c2f2dc166f3a5688038768c9f4d28e718248640ddc2d49221734aeedcea6d49252c02a83b9313e3a87853d85af868057a320e1b4a9fa783f0b5608ca4625f306d517aa6f91e0deaac40b524ed3ae554833d3e303ede80c4175bba0fa34d22f21df8e9436643019bb8ed2ccb3663d519b1803b2601054609a46c99cc41a625df202bc6e0ccefb03cc28f13c7bee1e3f0ccb6e784526c1d9aadb26d958b92e2ca77c68230c37008318a8cdd462545e9a0c96547569423288c6b8345a3994153cb24937802d4ee49723581e2c8e922edd09ac8fa344b95bc4c3654f1d5c4b58f084b3663e802082f7225124e89c683e3b33c6e2669be20af20e0644c6e1a33dda2a80511fe46d93fd90f008e0ca67c11e33706f985334e88b14219605939acfaca488b97daf488e03de06fd263dc79253dcbccfa0c2df772419b10af29f402f1ab04f016991209c8dc77453c4922d49ce1e57b3884bb2669197fdd02cc2a56c866e0669f1e6d1ae435c71bf52ba4d31400324aa6df4425d6a439f7141bc0b9cb20eeb3780281b6b9f62623593729c680493d009e29d82527268b136b4ad4cf980aa350ec85e146433f5559a329732042679b4c7b821e2903ed770ee23203c136b56f10c921a3d791cd4b0d00633787de8e1887a08d61618c8226d194a6df6c14831588b367ed214baaa024e19721d300d8745f012dfcccfca8b633ef4d6ddd610468f5b06fb624770b400a52c1240f470abcec8b96641c144c20f488d23caf03ae192640917a35bbb088ed02f6
private def rightMask : ℕ := 0x10000000000000001000000000200000008000000000000000000000000000000020000000008000000000008020000000000000000000000000000808000000000081001000000000000000000100000000200000000000000200000000040004800000400000002000000004200400000000040000220000001000000000000000000400000000000040000000000008000000000080000002040000800000000020000000000000000000040000000000000000001400000000001100000000000000000000000000000000000000000020040000000000000000000000000000000000000000000000000002000000000004000000080000880000000000410800000000000400000800000000000000000000000000000010000081000000080800200100000000000000000000000000000000000000000000002000008000020200000000200000000000100400000000000100000000000000000000000000000000000800000000801800000008000000000040040000000000008008c00000000000400000000000000000040000000000000020000000000020000000000000000000408000001085000004000020040000000000000000000001000000000004000000000000410000200000002000000000000000000040000000000080204000100000000000000000008000000000400000202000000000000000000000000000000000100000000002000002000040000000400000000000040000000800001000000800000000000000000000000000000000100000002000000000800000000000000000000000001001008000084000000020010000000040000000000000000000803002000000a0000000100004000010100000000020000000000000000000000000000000000000000000000000000000000008080000001000000800000000090000000000000000000000000000000000000000000008000000000000000000000000000010000000000000000000800000000000000200800400800040000000202000000000000000000000080400000000000000000000000000000000000000004000000200200010001000000000020000000000200000000000080000010400000000000010000002000001012400000000000100000000000000000040200000000900100008001000001000000000000000000000001080084100414000000000000000000000080800000000000010000080000000001000000001040001002000000000001000000040004200000000000000000000000000000000000000800000000000000000008020000000000000200000000000000040000000004000000010000001800000000000000000000000000002000000020000404000000000000000000000800200000000000000000000080000000000000004100080001000000000000000040000000002400000000000020000200000010020000000008000000000000000a008000000000000000000000000040000800000000000000000000000100000000000000000000000000000000000202000040000020000000000000000000000000200004100008000000000000020010000000000080000000040000020000a400240080000000000002000100400000040000009000000000100000000000000400000000000080200000000880020000000200400040000800004100040000000080088800000000000000000000000800000004000000080000000002000000000000000000000010000000000088000040000000c00020800000000000000800000000000040008204000000000000000040000000010000000000001010001000001000001000040000040000000000048000000200000000000100800800080000002000000000000c000400000000001000a00000000004004000040000c000000000000000000001000000000041000000000000004000020000000c040000000004000880200000000000000000000000040000000040000000000000000000a002008000100040000000001000000000000000020000000048040000000080000000000000000201020000000000000000000000000000000004000000000008000200000008000100000000000000401000000000000000000000000010000000001000000010008000008000000000010000000000000000000000000001000000000000000000000220000000000000000000820000001000000000000100000000000102900000000201000000000000020400000000000000000000000000000000000000000000000000000100000000800000000000000000000800100008000001000000000000200000820000000100000000000400000000000000000086000020000000020000000000000090000000000000040080002008000400000800000080000200000900040080000000000100000200008120010000000000000000000000000000100200000000000100000000000000000000820000000000000000008020000020000000008000000200000000000000000000000002000000000000200010000000100400000000000000000000200100000000002800000000000000000400000000000000000000020000000000000000004000000000000000000000000002000000000000000000000001000000000000000200000000100000000000000000000000000001000000000000000000044000400000000000000000002000000002000000800000000000000200000000000000000000000020000000000000000000000000000000000000000000000200000000000000000000000000001001002000100000000040000000000800000000000000000000000000200002000000000000020000c000000800000000000200000000000000000008020000400000800000000010000000000001000004200c000008020408000000000000000000000080000000000000020000000000000000100020801200000014000020000000006000000008000000008000000000400000008000400000000000001000000800000000000000004040000200000004000000000000000000000100000000080001000000000000100000000020000000000200090000100000200020000000000000000000000000000000000000000000000800080100000000020011400040000004080400000000000000000000000000040000000000180200000000020000000800000081400000000200000000008000000000000000000000800000220000000000000000000000001200000000000040000000000000100000000000025000000000000000000000001800000000002000000400200000200000000040000400000012000000000000200180000001040110000000100000000202200000000800000000100000000400000000000000000000000010000000000004000090000600000000000100080002001001000004000000000000400000000000a000000400008000000000408000000208800c0100000000000000000000000000000000410000000400000000000041100000000220300080000000220000000000000004500000000000000000400000008000000000800800000000000000000000000000080002000040008000000000010000000000004000000400000000200040000000000000100000c0000042000600000000000000000000200000000000000000000000000000000000001008000080000000108000000000000000000000000000000000000000000000001000010000100200100800000020000000040000102000000000008000800000010000006000000000000400000000040000200600000010000000000080004000001800800400000000000000800000000000120000010000080020000000000000001080000000000000000001000000000000000000000000000008000000000000000000000002080000000000004000000800000000000008100008000020000000000000080040000100048000000004000001000000000020800000000000000080000000080000008000000208000801000040000000004000000400101000000000000000000000000080000001000080040080000000028000000002000000000000020000000004200200010100000004081000000020000000080040280000000008000000000002000000000000000008a000004400002000180000000000000800000000000000080000000000240000000000000000000200000000000000000008000000010000002000000000a00040004000000000010000000000001000000000400000000000000000020000000000000080000000002010000000040000000000000020000000000000000000000000000000000040000000000000000008000400020000100000000000010000004000000000000020000800404010040000000200000000002000002000000040000000800000004002000000102800008000000000001000000000000020002200000000000000400000080000000000000000000000000000020000000800000000000000000000200000200000000000008000000000000000002002000000400000100000000400020000000000004800001000000000000084000000000000002000800000400000000000000000800000000000000001800000008001000000000002808400020000018000000400000008000000003000400000000410008000000000000004000000000040000000000200000010000000000403002000000000000100000000000000400000000004000400400000000000200000000000010000000000000020800000000000060000000080800000000004000000080000400010000400400208004001000000000000200000402000000000200000001008000000000000000000040800000088000400000000000000000200400200000000002000000400000000010000000000800000000040028000000000000000400000000000080000000000000000000400000000080040000010000000000000100000000200000000000000000000001000000000004000010000000000000010008000000000000000000000000000000000000001000000010040000400000000000000000000000000000000050000000004000000200000080000000000000000000010000008010c00000100001000000101000020000000000004000000000000800000000008100000000080120000000000000010100040008000000000000000400020c00000000000000000000020000000000000000000080000000602000000000408000004000000000000000200000000100040008000000000100000808028022000000800000008004000011001020000000000800084000000000010000000200000000000000000001000400000200000002000000000000088040000000001000000000020000010010000000000000000000000a000000000000000000020000000000000000400000004000000000104000010000408020000000000000000000000000000000000e004000000100000400000000008000000000004000020120000008120000000000000000000004000000000082000000000000000000220100000000022400000000044000000000020000000000000000000000000002000000000000000000000400040000000000000000000020000042000000000000000000000000000000000000000400000200000000000000000000000000000020000000000400000000000000000810000000000000000000080001000000000000000000100000000000000400000000020003000000040000000000000000000000000000000000000000000000000000400000000000000000000000000010100000000000000000000000040020000000000000202000000000000000000000000000002000020000000000000000000000800000000001002000000004000000000800020001000000000000000000000400000004800000004080100000000080000000000050000000002000000000004000010080020000800000800000000000000004000000000200800000000000000008000008000400000800000000080000000002000000000200004000100000000020000004000004000080000000000000000800000000000000020000000000000000000001020000000080400200000000c4000000000000010000200021010000000000000000000000000000000000000000801000080000010400000000000040000000400008000080000d0000000000000000001000000000000000400020000000000001000010000600000000000100000000000000000400000800004000000240000000000200001000000000010008000008000000000000000000020000000001000880000020000010000000002000000000400001000008000000000000000000000000000200000080000000000010000000040000000010000000000000000800000000000000008020000000888000004000000000000000000000080000820400000000000100000000000000000000000000000000000000000040000008000000000000040000808000008100000000000000020040000018000000000100000000008000000000000000000808080020008000000000000000000400100000000000000001000000005000000000000010040000000002000100000000000001000000000000000000000000010080200200400000000000000000000040000000000000000000100000000000000000000000000008008000080010000004001800000000000000000000000002000000014480000c000000100000880000028000200000024000010004041000000000010000000000001200000000000040000002000080000001808000000200003002000000800000000032002000100000000400008000000000000000000000004204000001000000000000000004000000000090200002000000000001000000000000000000040008000810000008100080000800000000000001000200000000020000000000000401000000000300000020000000000100000000800000000800000000000048000000000080000000100080020400002000000040000000020080000040000000000004008000000000001000000000000100002000080008800004000000004400024000000001000000000001020001001004010000808000000000000000000000000008008800000000000000000000000040000200000000000000000000000100200100080400000000840000000000000000010000000001000000000200000200000000004000000002000000000000000100001000000000000000400000000400000004000200021000480008000000208000004100000480000000190800000400008004000000008000000020200000001040040100000000800100000000000020000000000000000000000000008004000000000800000000000000000048090000000000008000000200020000010000000000000000000000000000000000100000000010102100000000040000000000000a000000080100081000000000000000050002000000000040000000000008000000140000000000000001000000000002000000000000000000000000000000000118000000110100000000000000000000000000000000000000000000000000000000000000000020000000400000000000000000000280000000000000000000000000100000000000000000000800000004000800000000040000000100100000000000040010000000000000000100000000000000000080000000000000004000000000000040101000020000000000000000000040002008000020000000002000400000000000000000000000000000200000000000800000000000000000800000000080000000000000000000002000000000000000002040000000080000000000010000000020000000000000000000000000000000000000000400200000000000000400000000000000000000000000000800002040000000000000000004010000000000000000200000000200000802000000000200000001008800000000004400200000000100000005000000000000200000000002080000100200000000001000000040000000000000000002000000000002000000002200200000000000000000004000000800100080001000020000000000000040000000000000000009000480000000000000020080000000000000240010a20000000000000000000000000400000010000000000000000000a000000200800004000200000000000000000000002000080000000080000000020000000000000000000004000000002000000100000008000000080000000000040000008000000000000000020000000000000000000000000000000000001000000000000000200000000000000002000000000020000000000000000000000000000000080000000010000080000000004000200100000000080080000000000000000000000000280000000000000000000004000000000000000000000080000000000000000000000000008800000000000000000000000080800400000000000004000000800040000000000000200000808040c000000103000000040000004400000000005000000000000000010000000001000000000000080000000000000000000000000000000000001000000000000000400000001020000000000000000000000004000000000000000040000000000000900000000000000001000200200000000000000000000000000000000004010000000004000000000000000000000000004000000000020000000000000100000000000000000000000000000000001000000000000000000000000000000000000000000000080000000000000000000000040000001010004008000000080000000000000000000000000080000000004000001000000001000000000000200000000000200000000010000400000000000010800800000000000020200000800000000000000a00000000000000008000000000800000000000000000000100000000000000080000000000004010200000000000000200000001000800000000100000000000000000000000000000000000000000030000001400200000020000000000000204000000000000000000000000900000400000000000000000000000000000000000004000020000000000002000040000002000000400000000000000000000100010080000000000040000080000008000001000000004000000000000001004000000200000000000000000000000000000100100000000000000000400000000000000000000040100000000000000002000000000000000000040020400000000000000000000000000000000000000200000000000000000000000000000000000000000010000000000000000000000011000000000000000000040044000000000004000000100000000000000000010000000000000000000001000010000c00000040400000000000000040800000000000000000000000000000000020000040010000000000000000080100000000408000000024020000080000000010000000000004008000000000001000040000002000000000000008020002000001000000008000000000000a0000820010001000000000000000004004040000000100210000000000000004002000000000002000000000100000000c00020000000000000c00000000000040000000000000000000000000000000000480002000201000000000000804000000100100000800000002000040000000000000000000000000400000000000000000010040840200000000000020010000400000000008000000000000000010400000000000000000000000000000000000040000000082000000000200000100080000000000000000010000000000000000800000000800000000040000000030000100000000000000000000000000000000000000000000000000000000800000000000000000000000000c000220000000000a00200000000080000400000000000000000000400000000410000801001014000000000000000000000000000080000000000000000000004000000000000040000000040000002000000000000000000000000100100000800000080000000000000000000002000002000200000001000800000000000114000000000000200000428000000000220500000002000000000000000000002000100000080600000040000000840000000000100000000000080000040060000000400000000002000800100000000000020000080000020100800000000000000000200400200000402000000000000000010000400000410000000200000000004000000000000800040000000000002000000800600000000000000220000080000000002028004000000040180000000200000000004400000000000000000800080000100800000000000000000000080000008000000020400024001000000000000040010000020000220000000010002000000000200000000000100000410040000010000000000500000000001000000000000004000000000400208000000000000000000000000000000000000000040002000000000801000008021000000000000000000000010000000000002000100000000200000000000018000000000000000000000000000000000000040800000000000003000000000000000000040000000008000001002004000080200000000000200000000000000000000002000020200000000000000000200000000000000000000000001000001000100000000002000000c100000000000200000004000000040020000040004004000804000000000000000004000010000000000400000000000012100800010000008000000000001100000000000002000000000000000000010000000800000000000000200000000000000000000000000000000000000000000004000000000000000000000000020400000200006000010000200000000000000810000000000088002000000010000000000008002200000800002001040000000000001000000000000000008000000000040010000000000000000040000000000000000000000000000000000000000000080000002000000000000000000020000020024084000000008404000000000000042000000000000000000024000000000000000000040000000000010000000004000000021800000010000000000000000000000000000c0000000000000000000000000098000000000000000001010000000000000000000000000400000000000000008000000000000000004000000020000000000040000000000040000000000000000000000000400000008100020000000000020008000020001000000000001000000000080000000040000000000020000000000200000040000000000000000084004800408080001000000000000000000000000000011080000040002010000004200000000000000000008800002410000001000000000000048020000000000020000000008004000001000008000420004000000400021800002000100000800004000000000000000000000000400000000000000001000000000000800000000400100000008000000010000000000000000000000000000000000000000000002000000100000220000000040000000001000000000000000400000000000000008000000000000000000800000000000000000000000000000000000a000000000000000000000000000000000000000000020040006080000000400000000080000000000010000000000021000040000000000040000000000000000000000000000400002000002000000000200000000010008000000100000000000000001090001100008000000000040000000000080000000020000000000000000010200000080000820000040000000000000000000080000000000000800000000020000200010001000000002028000000040000800800000004000000008000200000000000000080000201000000080000000000002000000020000088120000000001080000000000000000000400000000021080000000800000000000080000800000000000000000804000000084000082000000000000000100000000000100000000000102000000000000108000000000001000000000000000010100200020001002000000020000000000000000004000000000000000000008240000000000000000000002000400000000000000000200000000000000008000000000000100000000000000000040000100000100000000008400000000008000002000800000900000020000000000000080000000002810000000000200000000000020000000000000000000120000800000800800000000001800000000000004000210000401001000100000000000010000000100000000000000000200400000000000000004011000000000000000000000000014000001000000000000000020000000000000000000008000000000029000100000000000010000000000000400002000090200000800000a00008000004000000000000000000000000000000000000000000000000000010020000000000200000000000000000000080802000000200000060600000000000000000010000000000000040040000010004000000000000800000000000000020000000002002000000008000042000100000001008000000000001800000000000200000000000000000004000000000000000000000000008000000000000000000000200002000008004000000000000000000000000000100000000000000000000000000000000000180000000000020000000400000000000000000080001000080004000000000000000000000000004004000008000000000000008000200000000000020200000000000000000000000000100008000008000000800000000000000000000000000000000040000000400000000000090000000002000000008000000000000000000004000000000000000000000000000000400000400001000200000000000000004000000000100000100010100000080000000000404200000000000000000000000000000000000000000008000000840000000000000000000004000040000000000000004004000004000000000000000000000000000020000000040000000080000000000200000040000200000000000200004000080000000000008000000000000000000000000000000000800001002000004000002000000000208000000000000000000008004000010080102000000000000000000088001000000000000000000000000000020010000000040008210000200000000080000000000000100000000008008000000000000000800000000000000200000004040002024000010004000000000000040004000000000000000008800001000008000200000890000008100002000000000002000000000000010000800000040000000000000000000040000008000400002000000000000000000000800200004004040020000002000000000001000020000000005000000020008a00000000000000000080800400000000020080000000400000200000000800000000000004000000000000000000000000000400200081000200000000000200000400000000008000004042010000000000000000000000000004000000000000000000000000000000080020000000000000200000000000000000000000000000000100040080000020000000000002000000010000000000000000000000000000000040000800020000002000000000000000000000000002080000000000400000000000010001400000200080004010000000000800080400000000000000080204000040000000000010000000000000800040000000000000110000800000020000000000000000000000000000000002000000002000000200000000010000000000000040000200000000000000000000000000000000100400000001000000000000000080020100000010000002000000200000000000080000080000004000400000000000000000000000000001001000000200000000000040000000008000000000000000000000100000200000000000100000000000006000000080010000000000000000004000000010001080100000800200000000000000000000480000000000000000010000000000000400000004000020000002000000000000200002008000000000000000000000000000000202000000040200000000000000006100000000000080000000000000000000000020000000000800088000009000010100000000000002000000000040180000000002200000040c40000080000000000000000000000000000000000400000100000000000604000400000000800000000000000000000020002080000100000100000000000000000000000000000000000000000000000080010000000040000000000200100010000000000000000000000800000000000020000000000002000000000000000000000000000020000000000000040000200800000000000000000040000000000000004000100000000000000000000000000000000300002001000000000000000001000000000000002000000000000000010002000000000800001000000020010000000000080140000000000000000001020000000000000008000001000000040001004000000000000000004000000010000000001000000002040000100800020000008000000000000000000000000000008000000000000000000000000000000000010000000002000000004200080000100000000000000000000000000020000410000000000000000000008000000000000000000000000000200000000080000000000002802000000000400000000000000000000000000000000000000000000000010000000000002000000000000000000000000000004000000000000000000040000000000002000000000000040000000000000000000000000000000000000000020000000000000200001000000000000000040009100000000000000000000000000000000000000000000000080200000200001000080000000010200000000c0000000008000000000000000000000000000500000000000000000000000880000000000002000000000000000200000000000010000000000000080000000000000002000000001000000080000000020010000000000000000000000101000000000080000000000000100000000020000080081000000000000000000000000080000000400000000000000000040004000000004900400000100000000000000000000000000000800000040000000040000001004000800000800000100000008000000408840028000001008020000000a4004000000000000000000000000010004000000000000000008020000000000002000000040040000000000000a000000200080000010000000000000000010000000000000000000002000000000000000000040000208600200000000000200000000000080480000020040004100100000000000000200000000000000000000002000000000080000000000000000000004000004000400000000800500000000040010200000000000000000041100000008001040000010008000000000000040100000000820000000c01000000000401008000000000004000000000008000000000000000101108100000100800000000080102000402000000400000000000000000000000200000000000884000208000000000000800000000100000000000000000010030000000080000000100000000000000000000000000000000000188000000000000020000080000004000080200000022000048008000000000000080000000010000000001400010020000101004000000000000000000000000000002004000000000000000000001882000080000002000001004000404000000000800000000010010000000000000000010000000000000000000000000000000000400400000000000080000000080000000000000000000000080000000000000000000000080000000000000000000000000000000080000000001000000000000000000000002000000000000020000002000000000004000000080000000800000000000000004000000000000000000020100000000000100002000000028000000000000000000000400000010000000000000000280000000000000010000000000000200000000000000000000000000000000000040000000200000000080000000042000000000000000002000000000000000400000000000000000000000000000000000000040000000000000000000080c00000000000040004000010000000000000000000000008000000004000000000000000000040200000080000100004000080000000000000000000240010000000000000000000000000000000840800000000000000000000000844000000000040000000000000000040000000000002000000000000000000000200000000000000000004000800000000040000020000080000000020000000040000000000004000000008000000000000000000480102000000000000000004000000000000000020000000000000020000040000000000800000400001000020000000000008000000000000000000000000020000800001000040008000800000000000000000000008008000000001000800000000000000000000200000000100000000000000000000000000100000000040024000000000000000000000000100000000000001000080008010000000002000000000001000400040000000000000000008000800100000000000000000010000000000002008000010000000400000000000400000000080100000080000000000000100000000000000000080000000000000000000000000480000000000000000000000000000000000000000000000020020000000000000000000000000000000000000000000002000000000001001000000001000000800000000000000000000008000000000000000000020202000000000000000000000000000000000000000000000000000000000000000000000000100000001000000000040000000000000000000000000000000000060200000000400000000000100000400001000040000110000000000100000000000080000010000000080000000000000000000000000004000000000000000000000000000000800000000400000000000000200000000000000000000020000000100000000000000000000000000000000000000200000000000010000010000002000000000000000100000800000000010000000000000000000000002000000004000000010001000000000000000020008000000000008000004000000000000000080000000000010800000000000001040000000800000000004000000000200000280000001000000800000000000008000800000000000800008000000000010004000000000008000440000000800000000000000000000002000000000000000000000000000010410000000000000000000400020000008000000000000000000008004000000000000200000010001001000000000000000000000000000000020400000000000000000000000000000000020000000000000000000800000800000100000000040000000040000000200000010004000000000020000000200000000000800000000000080080000000000004100000008020000000000400200000000000000000800000000000802000042000000008000400000011000400000000000002010000400020000000000000000000000000000000000000000000000000000000000000000200000180000000000000000800000000000008000000000000000000400000400000100000000000000000000400010000000000000000000100000000000000080000400000000020000000000000000000040000001000008000000000000400000000000000000000000040000000002020000202211000000000811000000000000000010000000000000080012000008001000000000000000001400020000000800000000000000000000010000000000000000000000000000000000200400008000000000080040001100000020400000000000000000010000000000040002000000000000200000001000000001808000000000000000000000000000400000000200000000000000000000000000040000000000000000080000000000000002000000000000010000000000000100000008400000000000000000000a004000000000000400000000000000000000000000000001000000000000008000000000000000000000000002000000000004000000000010800000000004000000000000000000000000000000000000000010100000080000000000000000100000c0000000000000000000000080000000000000001000000010000000000000000000000000a8000c000800000000000000002100000000210000000000200000000000000200000000000000000008000000000000800002400000000040000204000900010000000002000000000008040000000000000000000030000000010020002400000000010000000000000000020009002000000000002a0000000000000000000400000080000000002000000100000040000000000000000000000000000000008000002000000000008000400000000000000820000000000608001400000000000000000040000000000004021000000000000200000000600080000080000800000000000100001000800040000210100000000000010400004000010080000008000000000000000008000000002800080a00000080002000010000000000000000000000002000000021000000000000004000200000200800020000000000000000000c00000008000040000001800000000000000004100110001000000000000000000042020000000000000000000000001000000000000000000000c800000800000000000000000000000100000000200000000004004000008010000000000010000000000000000000020000000000000000000000080010008004040000020020000200000000000000000000000000000000100400000000000800004000000000000200000000408000020000000000000000000000004000000000000000000000000001000000000010000000000000000000000002000000000000200000000080000020000000000000000000020000008000000203100800000000000800002800008000000000400000000000000003000000000200000000000000000000000000000800000400000000010c000001000080001000000000000000000000000000000000000000000000000000000010000000002000001200040000000000000000000000000000000100100000000000000000000000000800000000000000000001000004000000000000040000000020000002000000000000000000200200004000000000000000000000000000000000000000000000000900000000000000000002400000000000020009000000000000020000400000000010001000000000020200000081200000000000000040100000000000000000000020000000008000020000000000004000000000000000000000000000000000080100000000000000000040000000000000000100000080000009200081000000000000200000000000020000000000848000000000000028010000040000000008000000000000000010000090080000000000000000000020004000400024080000010000010100000000008000002000000000000000000400000000000000000200000000000400400200010000000000000000408000000100000000000000000020000000000000000100004004000080000000000000000000000000000000000020000080000000000004000000000000800004000000000000800000000000000000000000000000000000000000000000000000400000000000000000000000000080000000902000000400000000000000000000000000802000000000008000000100100024040000000080000000000000000000000000008002000008000040000000800000000000000000000000001000200000001c840000000000000000001000000000010000000000000101400000000000000010002000800000000000000000000041000200000800002000000002000000200100400040000000000000100000000000000040000000008000000000040820000004000040000000000000000000001000000000400040000010000000000000001000000000010000000000000000000000800000000000200000000000001000000000000110000000021002080000400000001000000000000000000300000000000000000008000000000080000000000010000000000000000000000000000000400000020002000020000000000000000000000000001000800100004000000002000000002000408000000000000000000000800000001010000000000000800000000000010000000000000000000000000001000000008000800200000000000000000000000000000080000010000000010000400000000020002000000000000000000009000000000402000000100000000010000000000000000000800000400000000000000002000000000000000006400000000000000040000000000000000002800040000400000000000004000000000000200000000000000000001000000201000200000000000040040080000002000000200000000000000000000000000000000000000000b00000200000800000020000004000000180020000000200000000089000000400002000001000008000000000000000000000000000000000000402000000000000000000000000100000000000000000000000000000200000160000000812000000000100000004000000020000000000000000000000002000000000100000000000000000000004000006004200440000800000200200080020001000000000c00000000800000000001000000000000000000050000800800000010000000200000000000002000010000000000000000000000000000000000000040000000010000000000060000000800000000000000010020000000000080020000088040020400000000080000002000000000000000000000000000004004000000000000010800000000003000000000000200000000800002000000040000008000020000011000000000100000000000000001000000000004004000004000080000000000000000000000200000010000000000000002000005000000088008100000041000100000004000011000000000000000000400000000040002000000000000000004800800000000000080002000000000000000000004000000000080000000000001000400000800000080000100001000000000010100002000000000000000400000000000000000000044000000001000000000000000020004400004000000000000400000010200082004001000000000000040100000000001000004000000000010100000000000400400000000002082002000a00000000003000000000008000000000000000005000000000100000000000000000000010000000000000000000000200000010000000000002000000000000000000000010200002004010000000000000001100000000000000000000000002040000000000000000000000000000000000240000000000100000008000000001000000005000000000000020000000040080000001000000000000000000000000000000000400000000000040000000080000000000000000000000108000004080000080000000018000000200000000000100000000000010000000040004002000000000000004000040002000000000000000000000000000004001800800000000024100000000080a1000010800000000080040000002000100000008000100000080002000000000000000000000000000000100004000000000000000000281000000080000004000000000020800200000000000000001000000000000004020000000040100000000001000000200088000010004000001000800000000000018000000010000004000000000000080040000000000000100000000400200000041000000000000000000000080000208000000400000000000000000000000004000000000000000000008000000200000000000000000000000000000000000000200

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
    ((hi : List ℕ).foldr step seed)[6]?.getD 0).testBit (754974720+i))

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
    ((hi : List ℕ).foldr step seed)[6]?.getD 0).testBit (754974720+i))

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
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
    ((hi : List ℕ).foldr step seed)[6]?.getD 0).testBit (754974720+i))
  have l := left lo hi lowFixed highFixed i inside
  have r := right lo hi lowFixed highFixed i inside
  rw [←intervalCanonical 0 97860926 755499007 3 lo hi (754974720+i)] at l
  rw [←intervalCanonical 97860926 146791294 755499007 3 lo hi (754974720+i)] at r
  rw [cover,Nat.testBit_lor,l,r,←R87SeedPartition.intervalBranchJoin 0 97860926 146791294
      755499007 3 lo hi (754974720+i) (by omega) (by omega) (by omega),
      R87SeedPartition.lowerInterval _ _ _ _ _, branchCanonical]

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
