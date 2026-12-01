import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
private def oldMask : ℕ := 0xced5615b54dfab7a38b9659991464b0228936c471e20e2380589f08cf0ed2c57ae7cdb73c994f84b4113cf6ca1827d14693beddea4c52ee8405346c607554854c4e8a4769391d0ec4c8f7af223a9aa59f705682d447fa47d1962ccf9658871068d2746534053d6105019b0913adf0e70620782017846b149af971f31e43e209b2b8e428b1cdbace5be441edf3191b912ff34041ea4194b36e6d30cf2b7d05430e48ba6f591e20f0ea706d9427f8378b7d8639b9345fa36e4b96768bed6dc173bcb257d2b81361bf315a72dc39624699324cf7a6789acac58b32bb2c8193f35ae98708f52e74eb00282c08cc9a279020547cc728150e5a436ca14832a588544a3c6490b965ec4122ab1ddaca46af9eac0924fd7dc59eb54edf785969858dc67bced9124ce08f58b613688430e80e608c9c648aaa6697a21ccbee47c18d65c377a3710698382ad8372749dd9a6e900af9a1cd266508338c7dc3eceb3210220560faeb4d1d48ec7392fc8529d216243b8cb2842dc70e1fd6321751d0995d16f6dc3485bb3cc83d27810546583e38e6546ab12cabb6288b988c08f92e63a327c716183397edde8a4c91485fa2b8f920ef63ed4055c62984704b30278de4ffbf3e18fa0e207c135b4b424e3f45abf4e40f57f3e1023b962e3298a349d3ff41bb414967bdca467f979c2786117d078e7048ed53da104fd30a9a3c8188f3ceafa5a01287f02a559a7f332e9da3c653cde057147bceb1a8de10f75fd3d44ff420a3ee149cba6e4127d93a474ceb266605f87d98edc465692850e64b6b5955a0a16a25d0307b9117cc105560eb245533d8b401798dbb3b19328335661881c5f00f6c690619f7da66fd33c7f49139377a210318d5c8d7af9030da9e7020c48db679b7ee14331a94cce2847ebb9299564a3b823ed736aae034fb9d2f9cea8f199538c8ca5b861ecdd025701e70beb3eef905dc4893aa8b1f629906a53966887f4b388f0cfdb6758b78a18e05d371b4ad236007be3c89f42c121c450b15a5602a6570c40d4780788f5ca382e5e803d4542094363ac883f8dccf93c1bc03916be0b457c94946702e4df50cbe225272b99885ca7f20020f11c76a9708fee16d430637619f4aea26c86e4ec8d93658cb5e757d06c5903edf1a8a914b6ca59aa58f0080b4b08d19e5cb7bee4846ec77c24ec91244cae2c54e414c944e49504bf09b028a96321f1efc3063bf94220980ca53c54d606aaa4964b1a9718df0970868ad9114544216d90834525f1335924418179bc2c2ed45ca3b1112fc7cc48cf4a2df45cce13e198de0ccceb84108b4ecac4f3b271e2fda58455063c427e3bde2d0a241df26b575974a4387c3b677bdb4c8cbf2ee39b6113adf59a93f718d7669f6eb8adf226d473883cce392bc66da64cdfe622ff7f88435ef91c430770665b96102bca7ce675a39575f194476252ee12facff2639bc98d2d8d16cfbb5081b7ac13d6b8d8ce4c930f4d8006a25a2ac8d15c486ecc6e241b478fb98bba4c7ba48d27e6fe12dc41b8bfef3cc9876d033f40f41b65105129bde2c93a2b45b809de145ae3d6de8983de035679bb1e7dd9e34c1f478c932e89d1fa9b14209768b94bf0abbaf699b28bf3631e419a88f4c710950b10bf7c5c36b33a54db069d19a070678a2d8bbc2c04dfee7366cd1901396b74fd83134a94378b61c0fe42463b7ba8af22519674802111e2508582a2aaccc444f88a67ca34e42322309d9e4c720e5484b243907f45340a9b640373911b1b3668137992b4c886729451e0ee82e58833bb755a7c6a226bb3ef55abc650df8fb84637f617dc5bb61d57e8cebeecfcfab6318fbc6f3a496067614a0c605230c858c66a73c091050c756431683f8d8ee6923b8d00bfcfc13f4999ccebfd34eb91363ed75cde9b8c8fa4edd324b52cf0c61235b3a04d3df6274e39d2cb8f21e42beef1e4c432b5bac8c8cc42092b3bed22fc4112e155b00615d1db80feaf8232fd3d4eed25af22e30ecb61ef6384abc1743cc379d7b8bfc23ce4599118c372315121e9b77aeed6b09a411474605f9bbe60ba14358932e51225f02b7019ff90d2374a6fad46bae0e3b5375d0df290e26fb3aeaee636e95544e52e7e108dc4d1a09a2b6c588a064f0175320866ada30ecb00b0a36635d5b0ae9c63f10bbb84d2a24831bd0319eb6183c51714cda478ad90809def8c645349c131eceeb2610b443c76870ca38ae29e342b33cd1030442c260d32dfe6eb2d61835cc87bf8c84f7f59169d326130a8d854441459eccc76bfd791c29e79a526050dda94948a8b642334d2aa462bd2ec5ce57470c1439d94501b9616381480e029c5d6a8e2e603d61c804bf4ed42298941e845e13c914acd4b688d013c8889c398650bb889ac1d1012b1b4bc1f0ccb2104add21763521440806ce37033191cec1a4f7d392a9d2755319d58c026f17e0a0d2d510f377739a12a99412de8ac21df60071391183a447502ef0498faa26a389ab7fd006c371714490f20806a729399612f8826dbc1060c614b19298d941da60847418007136448b2241985e4542abaa006514d33e7b1a799b02fbbc49c5bd7644fbf5fa1fa1eb9384e33eedbe3a298ddd93ba665ab6084ac469d352f0d5229b30d4e051ae5d62459b896c0fc6de6d91cd85941b482b09f21a73cbdd93a9479839f7241cd472dd1bdb48ba837d26cbb0dbd463d4b683b2d79c252e6399ebda51718f7b9cc8c5e0b271598faa4fa4374ad74cf02caea83ecf560499f36fd9eb259b7e5f974995b0f35e97ab1ff27d632095fac7dfaa3a0162d6c7f8e514b40409e849c8d8dd25263b28e299746145677c0283e1d361cd9a3b437b47d2c3d9189f6078a6308584b0d6e25fe888f1af040c72386f888fcf8381d5598823667093c7fc2629620af75f6ee405c01c2cfa624034db147da8604af335ab8e7aefe2e29a61e5ff86e8f1fa64ba42e2393bca526746258501c00c916fd1df9f660d04801465ae03f4de211613a4622b00ffddfe6633658059c2b8e06651b1a983a7a1b0c9ccd2f6ca02171f040d6fe625038e49023ef7000d6db50edbf55b6d8b14d4d349120ccabff10a7de15910cf05a65d42c27e882047a515e0ca222811a9996e655b4a61c24440071c9cb9c86492a7fb5205c364f094b4b020c3436d0e3ef7b0f13742838d6846a49591e9d4b6bd19c5444c7a1f037cb9c0f0ede80258bbc55dce79beb2d499142885a599486400aea31f823f75cecf7960038d24e11c639133ae9503acfb2694fb66d08535cd356584620b884f0c833209b9c9a49017ad3883d4bea1b7d3662b46f502287b0cbc68e0671caf54510b0e080d0f6a1c6e9668c4b6a6d5b32c9b256fec8610878531c6b9c01cfff4ac2ef81751db86d589ae661630081af3ee47c285c2c7059c74ee1ef6c92a6f48e6ca709cc0a08c735051cb30cc042cee3ce5242541b8c24683a46d039613d7a79fe12ddfd68bf7502a5192d08f67f94ab06455fa6c86c6e3eb59a39aad93745f90fc8200fec81bc46a6581f79eb1c1b84f3e050d59eecbe2f853a10e10711be03ccf9b56b1185f898f856d7686fb8753e4de663536ce282111ba5f6855a8233a21b1bf48490d09556741d34f081755dca75c76a159017063b53601a18830e5f95b4301226a5adf15135845a0a364d256f83ef03861a2a6107db5fc7f9f81470ab74aca9c8c9d43681c2ac89e2385eea59a41d61d221902581ba9241b2e5bc25a1435da4040e20d563cd8a3e44e0d7b1b9ccaf0ba7b1906a5a91432a9b25de04ccd7bc8f9c80e7af735d90eb777e306f9f2b8b04b63112e501bced50aa1b04588f6e4e83e46dc97a43b922c4bd8eb5b2988ab65b4ba75511e6c176b10f090652c3f737a7ee8b6661cb746190c5e07fa125331f9f07440335e0ba3061f860b5fb6242a62641f4c8fc433dc179619227503fcc7e6c8cf132081f6980a562f43c38d8c0df05a14b42e86de2fcc9a074efaa6259ba481846cf619b008f86150d368524e2dc582613745ecd14b251778dbc8fd35843203ee2f17734fa41145d7173878cd886c60a2fd310b40d79a4eb9f1dc1e235711fc79c96c19c6b3cdd86cd8779399cf0c5f16699113d8c7606439187dd0c5b4c16d84e420de3c5bd57885a29799589aee33762b1a23fd60ab86d48084c83e237613813c82ee0b2a8682da72d97761b6e90478732ae10cd9522661c91ed9f0ac8c808344b75be16833f43c83ac8fd43d828c17807b1b567db6a89a38a36cc32e62778bc3b5a47744e93669622772e1b7730e2ddda30499e95c92646054b4e87d758639118d78feaae20955a241db8f200b6e9d25df54534669045e129134abc7dfe46ef990498c214d1b121dcdef23eb3635b7216c974134dfca0cc57832a02d96d4c5cd19c9c142616018d571bde8eeba9322896cec0895b49801de1725b90b380e44fce39746ce4934a1fbcd91a6f9a36058961ef0a33c9a35508e02628aa2cd6a290d15ba908465893a98cc530849d646da0fbc5ce4648dccc826ac60b37899744684286a0a10840a112d1744943aef6141c2800f458aae3818322c81df9fb0d005e387e9eb68dc2ec3bc30495c37d932603a5c1e1bbf851359bcde45475b82c71544867a4e93d444c90a093210dd20f15a157c2f7246e36a7f1b9e646b70913ae29b3977bea31893e701381ba4d284cb11259d4af414e19ce129e9821c8abe00cc89e6ed3494a5df0711d7ecdd0c808d26652bb28eb26258d18ecdfd47c232f3411ccd4e5658393828edf472913c0d06fda3789d88fdebe66b35c1cd1b4e45731108824f290a6824df4cfc930c3aaa78f417e11b16fc877c90624fa9d80d41df60d21e4b62b8ff1bb9d426f05e8bb0c802681be0f3ce14196a759a798c02d0125357498034cd50106f9eaa1ca30418620d1bd638db8094e06c6f30e4d15a6b10b377728c9ebb216d9e05ede030fd54ae5e2242320899df1860c97c13a30e832627897028d167e435b2c27dfdd2144d9e07848f61255f02398692dda482a9902b1d133f84fd2553c6599b02f51510cc39f20e30ce9186403d6a095366019299dc4736503bdef905c171ad606dee7a3bb57b997d00a2d049204cb8d863d0ba1088685518b1a6296404370fc75880000dc29461c056698e31c75b842dd177fdf91eef88f569b168dd684ad2eec801b38f66483088ef21a00e4f1c8e4a4d2f6a7b8dc933d10e6ac67ef0dc70f7dfc30e1a1e3a5394fc82364ef1d12f17c559e3591b46c07d1704d229d10ee47019f200202ceb4166b31c6ba922687bdd9efa1f693b5df168594f19a99cf2c3aaa60547cb4b821109b66cc6f645d261dab82c1d356898e506490265323eb85e3c7733368f1b42214400f3906647f5ad9a19ceb906d8333d8387a7a6c23057e8a516b5fb181cc9527f088077f1f4468a78ef866ee31458c07b87f0af41860f5dd4e2e40b21ff983901737c40600cd00728f21d050a337189249d64d07c96281b82651fe4b98254ea226d313cc0196a2c7385aff23cd20841b528c16862062894774b8341030c5c98748359780ff65e19a0b3d12b855e368830ced361c238934b8ea4cc43a0768972ac9ab92c15695ce34e611320d4d6208636e58bf6d335618843f2565b393fa6df868b23c8d8bbd362c86ec9e1ec8ace0770c20271136a97ca82c0b228d13558a9d289d73fd591d5910e7380b746caee867f96283fcbeb9cf48b187ece11e63bf1291e68778034c8017e502809d5f9655eb61cb925e86748391ff6c992e247604ca6b2e7541d8d81283e89aa983235c9432329d2482ad624f724dcd559ce6c0688d50a9c640c212926ed0e0baa31f57fbbdcb35031e519e3538c8b1c8f9473f291acadac27fc373bb3cd2dc757ec980cd913097c36340a97685f670581d61989725376e48432ce10a32e9d4468c00e0118046e3320cb62d95b275ec1968a00e93581326d8e229cab2f285307cc27e197bb5c7e10821bca9a16ac27020f00cab1dec0208b540ece83d8e64ed85cfc22c400df924f5712ad21705e9dce1b8b0ce10624b50b039905575337c2b98e1bbf04298cf6e052a34075cc966fdd43219ba04dc15011b7ac6bae37435810ee204ef829a2d9a634af1091223e4a9a33e13f85a2ed27e18262beac048010969ea2543be58031fc4c6ef605b0f8ee36bdf8358d9726eb0384d08482e12a511b958c1ae3b2398edc661b552039d96838b23d129d17aa33222113648e46a02f8e499d842103e9b9a1b5630109bef948ce61654c04b0546cda064ac56fece9002adb5dee26a02419aabdeb5cf5e3378b4546852e2b185cbd9f32a4bf8adf37c1b35074cecae23b7902a85a7aa3fc118a46dbe6235620e71e67e202d098516e5c5218831dac8b25d00a40ef16e006a86e8881783f143f9104c8563100578cd111b13099ccfd806587fe861a247f82f702894cf8e82c5212019766130873f98863ed4879df2e8602924500144dccbf11904e0b91a54aa21d91c44d2715298f454e03e727108c9b82c45137bf42d1e0c73c05bd9c84b8177823c1e04f6177257a52ec482bb27d41ec720a6e112c6a8e6ee39902ad00c7bf9407506a0bd5c5b09a8e080d41c520642d460c28f998097074c87662c5588812468f1b4fd92abc151b71830640377d59056d05036b9b93bba28cb854b8a0897f27542e102f9c2e542ab907cdffd6c71563dd986d8b355d2b8907e3179d23d4abdeaf0bbbacd9786e19f9fed59a6fcb959da7decccc669bd09785e366cda219ce5de5d751c39d87df91b4f3c40c35c37eb360cf9ef7e4fdfbd0712759a30ec0d30497b8c89d39cfd4326b2b1404f20c773d6b93b06d93aa5f7c49b4b4ae3922d1932e74633c789cf9b6257358b9c42ba0e60b864185712310f84db9660d266f1884474f675d3aaac12f684141fea20bb83a219f6de83483264d2bfdc8692b4c754ed81a3f140c2953d5c63620f539e884b504a0c61c98744ec118439af2637e57ec5d16ed1a42d112dcc702695310ce9a7266c06d2eda2c40e72ab46c48fd618c33488a3b0f72ec249124ed33282497eb4dda78189c8405c32593d3cdd19ff59ba8d23af20997223011d40182fcd98acb8d000e91a1a938af0c0669e28523f582e1da2a45e6663c772414f6e41f10e164946f3263fd85557f992e7cad77ca06ceda9a3294a6efcf6c9efa968dfb9e9a2c14e7be8b10e8d61926881d1b93eb9ed33610b2255576be081be49bb1ed997d1b9b7f4bdff4f19a72cc7ab2733140fac31c52d115752c6c724a5f98572979ce2fc58bdbdf7484196fc64cc35e75c6b58ce800d5b116bccaa6fce3201c4a6920733450c62477b6c285f2238a05a7d36ac06dce7ca310cbbfd8a3b99f1cbd4779228f94d29947a657860b950a41df339e2eb54c330f9f96ce70d618b91cc996f00551e0c97aeb7cb52dc55808f552df2c8d0b1eff54b98019c645b2ec11ee81a622318b3fdc872162e49b3114377c53076c9aa66d6fb9dc4cdda4551611890c56b22b46184a306d587a3411e196ed6659d010dc4206757c121d904030331f9cd66c57be598345d2120582734eecaa292a522adae7e795668948deac3a6ea56dcd50c737f2c048327de41f5fedb3f52dd7050a5f708b80dd703a87947bbc608cc1fe9615122b8832e3a4f9e88bfc0cb24d52b7341fdf6cd22e839f4afc52f3f4f725ca4f2fa1f743b6ef121349cd1de7253520b88189294f348be80e14d93691792d9847b13339992fe26da7e186144cb667b055b002ef043b38a1e10a96dbf2789e648c5904c91fec19c6a2e339e5d563ce1a6d985640412f2532ae48a01f45b1febacc4568550fb1c74ed7237b8d0f670b339adfe0bf9a5736afb639c743f37e19bf364949ebd1b3694e244cdfb3b8cb0aed3d689835309a400784680c4bee83e18ae5c825c93354825adf3105280fc494ef00f5f7015d0fe10301139d8b37220702920e64430c08822e57b127bba715c8c10fa3023103e6b98a688c970d92f12fd85e10ea9405b20fd538b0ae22a85891ee71c60501dcf60e107724760d996093263f2794e84033f9b3008e46d58972dcdcc563372e48bba24283600d3d4ed0eb6359a758d0036c7a86349b106d11b18914c44de50075a80dc7fcf6418dc7d860863d835249b0eb17d95b073bc521b290e25d7af514213d27b05d4362cb88bece1d7e09475df827ca3983711d24d45ee9da1cef7d128e99035c036e13fb7d71c80e4734e3ca78ecad7e648d867d47b3da67a0cd0a68c393b41926ae571e59578a685523451f6682f70dbd535419346d51b1fd98534f20339af0dc88a6176b23b9d528b72833de97c55db0819947ca4b9af5c1bdbd4e9c81f43b9fffee82321c739af8b7e6701b05b056672d03a4cb1fec333e094fbdc663355338d05ee92769a7afa57ea82512cf1934e53feb1599d669026f79904d9296fbad9869f97755317560ec4514163dea441d512ca7ce06dd314ebae2a241faac83061388e14f946af25f8e514168bc5f4182c4eb72210d1de3cf2ea790f25fe44873c9bb089e2448aced6cd74474b6b21e5820c652319d16cc32d8c97738585f2f732e74f0be6198744e1d518e61ca858fe0ad826da7567a8ae8a9172704b00f368d04689e0ae42e693f763e80da95f6f9b15014b3723c57105c84f6139b4d49f26fa5f329f48ce5c73f75ba22876a61cef1af08a641134c129f8ac4ff08898549686b2288bb445f06eb7020ba4f400c1d384148ac0dc53f033877804874332aca19ed3a3bac3961225a10841f60f37b7270db721fa572bb29a64b1279633ecb000cc8be6ee911baf23c87f38e9ec2145b5971a28057aed372395c4497e15568269289c565286fc0edc07c13a83110f30d02f23f50ea0d6662324d626e6c581509e81c418a23c31f45c85c3c1ff6049c80f4d52498166c8d22738a98c4d9a7e6811b79c10261118e191d26cdb6a7f9218c9b536c8389df9646e77827a53d3619264af08f7cd17641f85cee1eb11090985a47ec110653821066e06e4c10ea86eb3f5ea2fc5beae1693ab09aa8e6a774eebf6739671e3bc67dcf65d25dfae9d9045d4b29a9ebd1543070ff9edfc96a34b3ea0d8267f825dc33e8fe8b32782cd3ae2827c539418146e872335e56b4e3132a8fa5d61435f69b9b99c3ee81d1b6bacc42dbbd372921471e8a8039b3184a267f7378aeacc823229c3ccae1f726c320cbee4e3b6e92449977c772a9f0e1d6c8cf39f4d50aee13671d5a4f6b469cf52f85ff4461d79afdfc8edd3075e4a57cc6f4316bbb488150ef8cb185fc0491f2d538dd887243d4bf20c0244affc340cce674562226c506098dfebf1305e4baaaf98344ab6e615339ea5a024533b99870f73f9a27147f5908ae23817cef42410036238d20e41333201464bc53c1ff1f68d9b3e5317b0089f845e715498104943415651f8e79664cf756179a72fcab2b43d04e15712883fc1cdbce2479b2885c34a823ea8b9844ec030e5e96ee87a87a0b781864701e7c4b8acece421433902f00aa04338ab8898e4d599592bcb224239081b1fc0642248972de91c7a69b97b5dca6df5d7bef1c07fdaf6f9f1b4fe8766a8b029feaddc70d312cd40aeb6a49db0c879e66cbf5295ffeacec739414567d710f50bf0054817a43e27388d967ea7749940ee9f18f199642ce323cbf414e89ff5251265d8dc667700658b60d7f718a5077c0bf1f98a392e3960ce459c7cfdf4a6b4429daa7ede9b6c38a1ac69a6e40b5342927a8d787b88b8065c9b54f0ee680c236f113d85de60b51b664f07492383808d5159e63c999098409c7558b5080294ee1529f6582ec2f61d5971c8aab339e3a3740ba0519461c19c3541d24f7cc34301a761cb2f25b5f5e2750b8c9a04636bd190a82f4b6eceb31d2698331e1518966e07319513cfe0fb3240dd18dd6f13645134ee7b6d76cbfd03bb7660b42a10b9a4a8820a3e24334a21668b408080170b131051d90c67b332ee3d968921c159ad0d77e06c0333688ce4d598089029cb887b077205a17d2bc0a61d8566e4907d4b92b59ab1441b79fe212a7e9783daad7c4214732cfb8594271f80775f6fa928398c1baa2e02f9a719f678d6c09ce18411efb6c9247dc6210fb0a71c5b34d062aae109405cf87f2fa9f2df26b58194898b34f74021cdfc2ef450ce393910c8c621bbfcf904086f80f15dbac6b223bdd4a64d074457ee1666340ddc19b9c52eece5be34f35fef13780588110e3fb519ac0bb00673b2b60fa9fc6f3c669dccee6a32c415606d0c50b8933d9e1e1199742f19d44f93163125aed70112533f4cc6e3a45ca560cd8241b536b294fccb206a79c2f918426c62bb80ca02c42a2845357a8c26eb189d5db183b21ab61f867d97f9da634a5ccd7107b1982e2026849bf99f756e4ea6ad98e3fd03317d87d6561c70cda444f22ff75ff309f8467892e949cb53bc13f6fbb70d4fc30c31be88d23dc71af7c37c4ebbd4fe38690a5d82f10218cb8a5c40e9669d526c1f60be4cee9d430a999655c4e20398dbf9194c60b7863e4034298cf18591422c81454b560410ccdbef2104b827ec6b751c31f652b66eb0001846ce71defa15fcaf81310d29e07eea3208139be4eb164039f5e8ee4431732cf09e31c118f885d00ef0609233cc9bf51662136c522ec68a47d22f42593b189db1f84aa8f772256b926c6e267288d9ee5be49770530ee731a5bf4f98e6eb7c9db48f083c1e507946d4809b66dff8cf3c284cfb938cb88f0d1bbd128879c817e59e40d02d4c63194dfcc33ffba31183f82cdf7ccb903dd699a359c198d37f918f01e38af4761715bf195c23db7659df54c6286614b9fd9c17d04b095b8bd2309277171a66eecb56bba35c70f93e91e389da7f01b23a49bb8259af4952a7cd5d9c338164c616648a5cc73307e8b034598a2827e633593d01c87d5f3a06dfe5424ef56330eab645502e59723f28c1a56787218e32458a55e13dc2e932485a43f4c2827ac324cd4c68810a233c7ac1659d2ad8d8b9e115b5d8586514720a95f03d036c82016bc584fecd00dbaccaf37fca941306a30d593180d8a9e1ce8a43df951f13037fa0d7c9f27abbe27ac7db6eb871af1c5475791ed2a150ace0a2cf06b85c966d19f1bc37827ad96a60b55be67c034e93265bee69724c2007a6c0c620958df48f04545ab24c22146ba39629dc330a34c194d805502b5c70a9b5376da9423885526219b91705c211c9ce4b041cea42ec201352ed06de499154ac94e40e6cc4dc163a1ac4c7f64130677308ff78f106f3dc12bbdfa3c783481b218af5a2388d0a97de664f31e625bea75a776db21b8cd94281bf0cc6b109d9d30d8e922423cd1275aa6bc7500cb8e65b7a2da2a62cd9e300820bff88264e3664108192a2e45cda59a08697cf567f45584151369a98854be2b770d1486e06c99d90e811cc6611691873751d5376270026dec7266b32a459ffe0d227fa6534448f48e8b0b020d725689346aaedb6e2b8da8021e904757a9505a87334639e151d443b2f66c7b56e6e1c8baafb2f18a641b34ac88d6e15f96bd83b20e37871bb96dd834c8faf7424f17015f496abc61ffb28a59dbb495e8a2c84fbc85a36bd8d39982b20b9840a032c9f98e088c9ceb1f378188e484da609ca214864d39791504d439ab7ba6f33f941a96ffa93696c71f253d72cc02e51b95e998cc54f0374362d9b8d826a8a5609a0aef2c127dfb006de33e5b3f94fc972a1bb7a3d3d6a5cceaed21e5c51dbbfdf9609dbb743ac58ecc5767a3137d5ff580d3b584570e7bf70de84e45c3b5c0fc844c5c442f2bad19265cc77278c3bd6402224bb4c4e8760c51e55d5f0ae06d14f08ee1e552248b30da7d895c91a7f9d2bd8180344809201ecc0f9a47d4ea122203c6590a1076191258326493a4a5a08846734510dfd8401a04cd3155d80451b88580aec6eef3208f1ccdccb244c94a6df9c468eb28c2d9ae62b90f9535f03681cc98dc54c0506d49305da870167b3f2d876793478a1e9b74e603491a49520d64ab3327faa292a30132afcedf046c88369c20653a190720ff3c993359c99937ad7fe439267441fd3cd79881862de7aa758bf2ee1df59bf4a76be174b01d26a98f42a7017409bee77084c10f894aa922dbb1c384bb2bf912897026dbff8a259f74e99a741f200a2dc26e71964a4b70850814f28204d27d7f857ee55c07f911d5ce06ad675928c9896b01f4d2c3bc60a33040c9293a3b4789387d8867e0361b3ddf2c481d33c98277d33a5018964ec1eb6023383df2164ebf9188a25668770a4306560e92f00b10d9086d47228cdd53052b4189c6ac3b405249ba46f00c47ba92f84dafaddd288e8d1005b37d385acc80d68f82bb3842c6678300404df75ea604a8406467c66d5b1051f3ca0351231c3807401638992625c49243b1a4feaac14877c41c846883e319709640e1acd1f06864c2b53b1c09900ee5780c4a892aed36c30190c82db61ec9ac19a63e2706198980e6997d8db884e0f8b6681231c807b37c1538bf4ffa1941aca98e22c256c7970ad4525341330108af1e30a1c489f8e31f6695b14626636339c21ae6efe3463a599068d01b21c0a68fa9650c16ec4946b89518304d86c31869ec518661d23f1abae81d8b7fe61fe0d83097683204a5842c8c01e993fb46182719dde483cb576d9bc5945e433299f69365c8421130e9702ca17c9580e07314d75652ddec0f817a04b88777dab0648421c74343aff248cea629938c2d872a649ff4ab694180f34b9a9a8af924433312b11dd0af2b71bf8cf12dc3259bef0c010be44695088c14421daef09c36d963a9bb8cf53861466db08c36ea6e949a0f847ca332c2d069e83e165758411b0b44490758d8a4d741703a1455cc0d7e1e84a891f70bb18237106f215613882cce88b75cf521e55f977b1910cd615f4762c0b9d23a083cd1a394f030a2721b25c4264d61638018a7ea6a66a11e22034a328d980c58221e5090708305887a7a655a67081fc41c648807147bc774d5c3c5c7a0f3cc126da3d369793580e65e050828f63ec61a91f60c73c66376b2e93e66d100c9bc5d0eea87f105ddc084307e1a97d03a4e1f28bb2184a4f3ab33ef8dcc1ea0945c999c4e413997930e0b6bb6e8b716ed4e7fad303abf104b997a8d37fa395320e1406cb030b39d1b2881754e6507649c06f5fc6ae71a6208170c3987c8531a0bd322861e2ac2b15fb2b50c5f730a83257d0732bbd467c727482e780ad874da414175452fd26c37c9b8565965f119133a938c8f2359596318c49052c2f3e83c022491c639d5201b4a56ebbda048496d599a3adf8865260e4cf2966230b380dde7ab626d4380a49a023b9bb1c80922e2618498154853613829fe46f92e1c32cf98780e2a130d8a264d314aafb9e1e81a268e508c432701c196cfa398c7d8021a13b2c03b4d5df5a4ee4b10b600e33c605a917d8c49e6fff7caaf4f7c9b1ec38a1b8a9a2368fbac186b79c517e0d28ecf8360811107ccef26096edd45308d491e502d7ee78b55c699e0a8166139942e52625b1af5cd30e496b12470a04ceb142b1a1c82962863bc040d64a73e031cf1b5d563350388a9004f6e03128c3c6236492297966668a092ccfa91ea16a79101ace0767015a6558ee8675733ac9607f02f0d4be7b8612ee5d32ccd5c71f21628ed86f6e33e9d441a2d0b7231b573cc546751fa2ccb4e2e726da4c3ff483a570b106e5ce22e0b5bcc8f85393063dcb3b686b42c7ce3c4a086632fd9898690232e2076107c0ef7da4f924ea22c98afab8083468f1bc3f80558940d8c316467c3718a01988908f639ec3c882929193e49fe048731d3848147694744daed58d91a249b18bb8f258624ac78175eb766f152d129ee44f91131c9fbc51fd17cc38664c3e03a2474478d660ba0cd5aefc8539aac91b3c12e096831b7e837421f34546ce980c8a169941fc281aa36f74c6317a9236577c87ee1b362ed1ae3e021eabf8cdc5fa3fa9330059833e992518ec3675d8319d1c67df24c211e40643fe098b0f4ee426e8ca2efe73424d4165798a6b617897a4fa0e0c724bc04c4ae23fa574cc9a50093c87e86da45813242d05348e567a8fb9f813536d0a6dae2387dba309802e0abb3ec80ab39d52432a1b9d7d24fda85635fec868933c0174726343feb631ecf03c457bc5331ac3ce263ebd018ca1635533f4508262f3923e8af8e49772c7d8941ef3473e510251ee2ae609848973d571973de58432c0405d947c883d4e8d33e51daec07712f65a44718a218c95eebdfa825982d4c26cb5313028c06df12a2fba98d521c72e59a5bc02b37e1fa84d91c6dcb06a99f806d1e718b2b9f43430f4184bdc776c10b404300fe49f2d919e266ba8e349be2472061ba026f48f02f3182aa8d9f0ed23450d0c62c8601177924c80a04c2ef3ccc69c5a009ab52d0ad152319d15c83659193256d92669b6a020c828650a704918c41f6047173744a9cdce31b0f48810ecb3c2b8d0c281e6c2019284cbecd3a8d94eb925e6317f3147a0e111e60168cafdc87f54e76d107653a7bf519a6ccd6d15ac2c6adae751bb8eec26e83d87f88f265a1ba4057a64093a66eae654100a31f07d08c020c62a217d698689a762030f5cb290b98ea2fb11e58da6c151c1245b32999756e70e34e21a2498fa1bdd2188501245ebb06485c54431ec401def53a824d16740ef1ee3829296a806623620792b194590143898fb517517ddea4550e0816385b0c63c88202beb2bc21be516bba6c90698d220b2cadae5136019eb249ca300ce6338d11fc16ea3396ae77c18e59e30c139230c71994ecf18299d1aa35b3480b65b48fc86e23369ab05fd1e65dd16218514201bd32e81d118d6065194fea333375668e26ac6e1f142d69f84793ef0951dc4ce03551b871fd224ddd85f28c85041500980ef975e01903906e234c4715038f8c0038a6fb9a9002c4bb211e6beaeb4e3d4024f871506a32080fb126327e85d1831cb3c329996ca1ef6e195c372613674e711953dc5c7128c0b069c16e9b903105ff678d6d3150ef36adb36808b9404431b65bb7bc028001da3d01242683aa86c4236af97382d9040ae5e13f5132d720ec46f186109c35cb2a4594c0e0cf7aef306a8967e62a0f907986479730dd14decb843c1a534502851759c6c0d0101a20b9b599252e4a80f358da6b87798d9c09c260cb1035d8a9173232adcc46d37b068193a8783ee36b3b5ebdca8d2a21ac3c0ac28432c31417a8ee9805b54cc2d401212076d91e4816708d38fc1351709153c583569f0b71cff9fea137011984a1eeffb19d22ea0771ee1da4f992663c62bc918f58f326721834ebd8a2413d8cfb663e712fb8d382ad92f0d550dfeb92211daaef1888414518b782660a20253936471d27ffa8145920637bbda12901cb2f70b307eefc46261bd184db242f7294c5d464083cd52851ae76c604998e2acaef103ff595412339c690b05a09b37022e82801310a20b087b97ed7f147be1d847cb816c3d5694f5a57f5b2772849b6434a054741744a09c6dde54613dce0058872cb3248fbfb8c38aed99f20e90718050fe418c11d35289942ec1e905cbf325cc23c15ba778f4061c13545f1c8cfd01739c3e8ac06ca29b830c835683c310e8fce6cd0124bd020c58946789185f8d741737c788b7423b2b1c56058acb73038946d0a4b3e85b8cdc822e38641ba75e845e129a96d0debb2e41a251716479d62d909871cda4e03dee8655a70f92989da75423833bde3156945264c2fb3036837d184ecbfcf26db21def42468e3688031419a1121fb04fb584515cbfe8c9aed3115f2c7fbec52621c3ffe9ec9173fbda181ca13e143a45844f2438df8ac2c5da832e33004e22caefc3f5861d557c783e90c2621163130bce217c1281bbfd592e544d860056b24dd36177b30840d100d9724eb3f20e199133fbeeba7f1de154154d90a208b3df5977195f94ece1900ab03586ba6c5a9333f3ae149e01419b74cd5c86c109bc5944fd27381b3f8a97a274c51cd58ae30ac083cf4c0443039d52f86f809a773c359e58f705f1c8988a3e517131496626da708e1995d0dbd709001a6a363ab71be04c18ce17e5ccc5d96d404c43b0ac42993401be85bf3741d601058e84758db842d1428a8d1578b24c41c220b86b24ad44415db78ae8def840c4c986aa5290249f3d94a864a783d5095c34c6f441bdade7967daba0ae1cb6a0192e6ceda4760f644908bebd18660a25a72a7b1a9142287c64fb1663c5bfc62c72a39bead00a8f8927953d2021855177303f7c71269b510758d53a6a94d7eb3f7414b34099b244ebd038c85c61f1ff576146e878329b1d08cb266ac4d6090737ee96829a0a87c51e5e1cea4faf9103d9bdc6dcf3c8134e40735e79625df205693fc36513f00f10e0595b5b83c36c8e36edb218c3fc267c91ed5ba432218a76bee4ad2a31a91c128c810938671004261b3bb01683bd6ae0e1870cf453abe07185782665df1192a9827597e9aa6f91bcd34e8d1e2194c53ee11f86c890ccd412bc5492682642040cf249c0751f0194cc7276d20a1c0f06eb11bb8e18e2d4a3f119857819b6b412b85502048a71aade92cf0137a0408d8229c441bb43f9be016f1e545aae464b98204a4ec5f1f6cb386680a6148925147b0e11c7026329f51728751e9062bfe266313c7ec08172187000156c5364e0b42e4a5d334b1e9c5d8f02939fa45c1364fdae6d513c59862eedccc4c830449ab0a59caae8f40bea8c15641778a1472702b0e65e208e726a748b39b9a6674778470015043df7004bd02c2d3ca1cd1ecc806347124b0c692449aa69eda0af6de661d0891c3a2292b6f4280661b12e590f942f30e40e7a6e24441efdd3548039599b7b4eb7477ab7ab82158c7c2ef13180f58260c1032f48b20639e508f00048025cf25415443ba1fa56cc5bd94d39ba588c6806a36ccb287107ed167ba50dd33759176a7bba2668b2809b63c8f48f640186bd9e681ca9356cfdc67ba31d90874f02a72c903df0fe714945791dd7deea9bcb30c0e64b1308f3dc83a9b7a2b6c9aee71c90d05d871ec887f88197ad58224d03b25dcb571783dc60b860d2287a44598690d5093986d9c37a4b90208e3463953b2093c343d0a881f8b680bd1603b46eaae48291010c51c4c0b3a9fdd005f89366d1410ca7f2e2db9a694a2c65721a046c67debf3d8543386038b69124d82258a3753e8f1c2ce023dd41dfb098869ff2b08465485b099698e26db32277d8c4c5ca7a89b8772063842c920849792ab314ac7530e4146e9cc1bf38e38b057095b93d71466dc058622dfe4329294b520f399979d04e15af9d5417276e7c500fdabcdcf22604982ea7f82054bbc1d860cdf213e01dace81277ab9b042672645e20dc23ae32ab5111967cc61423994c8ab6439e3badf4c7d8450b716fe0d69d391c0b5dfe51e6f1a99343f377bb9aac0abec95caf1619c2e50322a8cc26ee26ef4b5bcc6404ddfdda0d8b22f1d7297e19c43554549f5dad90a373c336ff07739763033da70ccd6f3d718641f8d0289250d930ebf4d2c127c22e27668ac8e966172ec53e6f8f5c1680334dc1dac182914ddbc2e0937810771fa92411591db9d4ec4196369ff88a3974275dff64a269e3dda0d4164b333ae7d860ec7a7c3ce1f629c906079616741e24523a0cf14e405c08490247cdb2289196f8926fe69b6208f4243741b2cb1c6ce61bd258e200ff0614b994086b827993b5491e244d512fc90a0ed326688d71c54eb7671100c811ff0c42e85da45c3590819b9cc60963ae519f86af1e168588ad44b3cf698968cef07765f9a5d0736925aa4c49996473bd77b17a6e23778ffba55bca14fabf51e83ee61a51aab91e587862032c8007e916c412cbccfe67ddf56acde24e44cdaa9b267662bc163d8f3c658edf8142ccf64dd5ea71b85ac1f733284fe6439270138be40d5bac5da0bebccd19db2f10872dcab563b6e50f846789764f395660b78a704d9ce0cfbcdbaaf98642e159f25dcbdb3a893e489b3c6891c7ed38414d37b413254a8dc16db6107d92204ce0013fca161138a9238df98b32e189e13a20d70375fccbcc3d4247988e20afb32358b70e3ade7cfb99e0da4269ae23453903cd616197231eb6e019028864a6344133cb4cf5ee087699b20d050382a1b413c8485f7c29cc58764604351ea11e65862a2fb0c0c062160b987cf928200553dc8a3065cde184050919323020840e5ecfd7b815cc0c47dea00c9236a8e627d5d6446a0f2016b9268d89fe9a6da9b0b86d419249c4242818b619b2cd12460419093a4b52eeef353303c61e6f0681764cddf631ca34c8eb2b41ac22a41c9c30d73eab8c68f231c1b0301fdb73b6396510cb34caa7d24835e4c515400d320f77820733d64f30e9463a2375c50d1dfcc1202c12aa4d50f22df71eb31191d89ae0deb7179b24ec91a26c5dbfcc3a24e709236193e51c33081893ce9666f925e09630e4d5014c3b96c20be42129aceef12d7f70470dc04a2f954cda054afb1a555e25dd11e712a3aaa56cce1dac2ec504d42e32cef9cfef711fa504403c9a2d995cc21771663bf83f9e407a567e5b0a2fbf3c70c32d6c7e67a9b8508c6fce211b6cdd10ef1573cf8ec54c71e25191c883b4fdcb18d3ff1784d392ccdd4e65a349bb8fdaebe76558064f867c8d2e425d32f51b5115e588d47ac0793956fdff4cf3136c6a8cdd47b37dd9fac1bbe689b6c89aa335ad3e6861068b67a78e1d8168e9672b57f845c68a115a3ae63c45f13c4cd154d9a030a33b0cd460d63749c28cc19b948b3fc364d3e4f216fd44c03e4ea856b0ee460dbb6688e481162d54cc70923f001ec4825f230e81a119e7e69be292405143c0df44006326e96b2c1a08c155409f13049dae5e9330d54a9700d168d991cdeda9c1b5f0e6fafe85391b18af107c8539c1c2e280632615961913afcf6ade259d25d11b26d0e8206b225de81ce983be76947cf467801a713f16c73e239309a4dfa1e7e34b1014cc6a71161605ad8b709be89b696d621a2b557847b4cb7c3c86d4f43ecd2da0a2fff7ee365cb9a50c6f872a5b40bbb3718790ffc0c31841e3d9f9cf469e504e5d3c53660cf83bd4582e68d383db053448a222c19ae789bfa558b6ddbebe578537d8285404b6602af8c30b1a0551cf588efe677ef9181c081e3203b81a89ba0b08b612e3bb00625b2fbc93e61b2350ee882aa5381bbdde847235c2b3ee308156bcf129addce30007ca802c9642e7794042f0ce9f893c63caa48936d2faaf5dd9f719e2cba0a710ed0c4b8e1b600bb0ac88a6065166382235c48e354b1b29be06c4b9ffed53c50d1429519dea59422e8bf0dfee31bad077c58a29fd7a3467ff663b97c4d1251445adfed3e3ef0138df685d8f1356a1e33a180718e5367a8e024f3fc69e716dc5635c976831a57486623e45885f96f87638601dc7e45f3508649aa6eb26f27e918ebcd6cc59db75f78028873def416b5d720bb84bf27717238326ac60197464c20a16ec34f3984def64a104912a443489235fac24c0a6e8c3d0c81904df39388d5e2a7c55e771175e8a5e2890fb29854d01bb8390bbe570d34f4904d942827112b4ed85e0d6629b28d79c510629c518d2fc77f9346f8ecd3556179adb8ffcfda5fb80d57b202e8980fcc6b641e964a8d2b4c87851f54c2aec96a5188f865f76b04300ff186653bd271d3b1c40969c1986640b324dcd1aca1b63041d448da2cdf327584af0cc53fec030ac4db811e79d05dbef5107c2904ac5ec65cf9d090f1ca8ba450607f4e68e7195616b380b70138d3e09117341c504d28aa344a8d59d67e03fd0fef0c62fe72e2b10e8c36a6ff0988c612f2a973958c76c62926d0f10e08cb0661cb0ad295b44938823a92cc194130d55e74db644d9deb6e2042c82174ea85e5f214c95cf0a71643db1ec46be71cbcb268452863003f5b984a861541899df622e2148b7882d9d76164ea1c2176ad93c460a160f99e5984b4e75135403131988640310ba5ef4e651ea43b08e6e221e3a8ec55f63602d0b20904e34d39e3cc4bcea9c22de9844cf22c499b64a8c6e79231469531b62b3f59d104ff0737589120972b5f2d9ef11d9558a343a98b1a0f696e07710dccea07c9060cf015c3087ca89f00c8772e9ac2c462c3153369c880e20ee9c61df9fe6161ae332f662d36299bc3d5582514d3f89b5e54e1d41aa6dc45a16003b9a7a680e8f1a241792768d7b81097900813772ba24c5dc74c0112e9db9409d075899207c1ba8abdc1c2ea579193416a0e42b592e65c3f4e87790c20ba20875f5bb12de53c63cd7674b9287b3eda29aadc6ae360dd547d5fdcfe19361dedb547912e95b6764cca0b82f39634b686b92de9e3fc54db149b53fc3f248bd7a407eb2e192937e8bdd5529dc5e403dfbb0628398e5da5085788ac8e05e6c9b0814de3c7101ea9007679f8b36b8f26baa0e8bdb32887e0714f3df702ed2d5922980356be379b999fba734741c630cc66a3093bc729cced85ef39cb83ec1b38419857c0795553338c9e26074ad8fcbe45cc1c35ac2ae9dd430e3aee4ea676e353c16af1cc593bd879c1c9b827d41239f5b361dcd9771c5d62537d0b559e2dc706718e0b8f0e519b77acb085e0331244cf746032cacfb5e4c5dc8918215c950237219c29503cc57a6730550690870cfb84695a2245a7bcc99558ae713898c6ef6276689f9cf28f20699907d0414009d19c9f4aac852668c1726ceb405072131b4436a53c05052609b3a80eb1a30a7f449081c460f76dbb18c8aeaad1d9bb8c784630211b58116f1c04c1d6ab01127388bf88db041d97a33f1da44b1ea6d109f58cf20f8de56c7a868d5339b9bcb1241141bb2f0437ca3c9887e045ed11298acae8e3ea5347b21fb454d2012f98b94ef3cc38665e121a9cca2d81d6618b271aa7e64b1c030adb064ca60a8d2476d7966487891f67e4dc52c25f309cabc31350081dbc7457b61b41a8a17fafcb94ae78f3fcf2953efde04fce73169fa7be972491ca3de5fd417fd1c4fa7240bc8084418e62e6b4bdc820471fbe02208facfcd3896f0de0632bf2b4bfb8c0ff76449bd6d8e6e66bc9a0d5047a836288d63e277ba2481827d4da969b957d802a9f9939ad9a7629122c36cf140f2b2a9e907717ea41e92220c44ca89e91654c803d39109d304f41ce1c3bda59a2a8fa803ac5851e213fe318e6c9542660f13cdb6e21b213da88226e47027111dc34846801302d20f80e98ee1e6044c0e352189b36ed9291db58c5ec1f325b1145c04913e032098625ef621b40fb8838161233a7f426d325f819499a6784390a93f004ac76e1d26666cef3d299e6ce42559b37e006034cb2362eeaa1f0153a08b3cb987754850b08fb6ee007804c99a28e384cd043167fe53f536dbede201571a45cf1e8dbf310140c44678ff1370970af664b52a07c0c7c11183b441d86c3754fd4e7c426e48fd158fa0f7b8200a01f230916e89bc8ede8b67e11007c0cb40ee032c4212b80d6489d8a84c37f3d7b964c1e617793629a938290a550d1be6fc0d2db3834ede8de1d3f469ac701e243b6a203ff47328bc6944f63e31092a3c00a047138056a65c4bafa09bfba09421cba4d9019b4442f4cc984471d18955dd627c3c633ae5494a246e0a897c6a6c6d93541e58664272ab3052126852759f1498afaa757ea0b08a41546fbcc1e666cbd6811071cd1ea7f0898801166896803a933e2c1de04f04b26530a738a7d9877a28c3305981466230ad01b562700250fba8cc7b5cc40910e58726c5009018ac5503871da59dc45732c1b22690eb8f5d87acf2b0e9857e0fa1282ff066e2188d0e4746fb76c68a92c6d72bd25a0e3a26e69081cae52b26ef8c6f8a7e0a56139da147a93e1688842c827cb9bba94242255c33b07bcf1c79f4811278418b339d39ec527114112706e22d81c55b30dd51cedbe0691d5f3c110841ac5aed0507aa331fc9a0c8a00c136bccc918308384c13f235b96549b22d4136786438e64db364d9cddd712335833b4e888a4155d13cee26eb2709f06756c61a211b0e864ae994b25528fc5e537c58920665cb5e9f90e4485c2eeda7d0a946a2a2bcf03842ea33a03d1a5882c34e43a057562e718934d1bec547fb1fb836ee60a332191418125b279926ce2ea337335229c299d26645156cde2484abaa21904b34b318de1b1cfd976a5f19ea89f884db13c8e51e5fc308c9ec6583b2391c52e170f32dd2632cf289d0d97483aaf41b3d3eb0f85c2f76510e0ee024ba41f9ed5e36451923da51c44c566c075b54c2d3e3953e0c0a651cc53848eb87fd9a15527765cf56eaa82360bf645709badda34c1311958df7d416440b606e46c70d41ff0dc3a0e6e7286758d55431e33995c6c99f2cc7f064eab716db032dd0bceaf11192ce250e7a29bd101605f25a05460e260863746cc4a895dc2b5368288cf2d4312f10f2fa55fcaa4bc82be052a5b84d94de433f1b80acc5cb8742364c48774c52930c8d966c1a4ee8496108da8039d24da71a66601acd1c62113e75bff9ce2483858b2ab9a7f154a390fa24ed1b11dcd6104dc3b33194bccd1d73e1172ed90bcd3843ce6d4f6e4724a10c724732fe99b986a86b1699bba2f87ba5d6f4a065a4446ba195294c9c3b9d333c098ceb37400790e446e0815ce2dcdcd4168b1541864968a533a8f9604cae0b1099b46f82b47c5c1e8d2e63a82488ce2a443728e1ed33ce2567da28ae86332f1b3043e06631a339d778fbe8b74403ef92493a891b28ec16336b156cdc5ae977411c8c274ee095dd3f38c4f486b9800448466eb8e3fcebc54909139966400dfb78158e9e23cb1bb0d113c8b185192d6069ee7761f8cc0438238a309b7666e0e7156f06184ece7f7e0993889ae23171360bbc07567cb16d5d4cf0011a2ccb78e174333d32898d0c7ed027c8c8a737ba20ed12160b826c197fa4c1aa368b465cc45a860db888946fd8dcb4fdcdd6c12a4195a948ec71d403cf5880f433833aed3eeded71a1985d880a46a0354754564a01a163df7445e5719910ec1dd534113639cbba75cf7
private def leftMask : ℕ := 0xc6d1605a401fab7a383965189146420228934c031c20e23805893084d0ad2c578e5ccb730994f84a4113c36021807d0461236ddaa4c12ee84052468607540850c4e884468391d0a80c8e7af223a9a2117705482c445fa4751942ccf9658860068d064653405286104010a0913ace0670620682017846b149a3971b31a43a20922a0e02891cdb8c84ba441ecb01913912cb24001ea4194936c29300f297d05430e48b86f591c20e0aa70699427b8378a7c863889204f236a0b16660b696dc0638cb25752a803613b205a604c396246912248d686781aca458b22bb2c81823152e98708e528746b00280408cc8a2790204458c628100e4a4344814832258844423864909961ac41228b1dda8a42af9aa80924ed79c496354ad7780849858cc629ced0120ce00f58b613288030e006608c94648a8a24972200cbee46818d65c327a3710280302ad80523499c0a0e9002c9a1cd244000338c5cc3cce932102205208aeb4d1c48ac7312d48529501624198832842dc70a1456320351d0895512f4dc2485ba30c83d07810546482a18a2142a912caba6000b900c08f92c632322c716102395edde8a4c91485482b8f8006f63ac4051460884704a202781e4fdbd2a186a0c006413514b424e0e05a9f4c00d47a2e10033922e3218a149d3b34199004967bdc24676958c2584002c078c4048ec539a100ec00a98148108f3cc2ba5001283f02a519a37332e9da2c65249c057147b8ab1a8ca10a65d11144dd420a18e1484b86e4021593a434c0b046605b07d886d0425692850e649624955a0a12a005030599015c8101120e220450398b400498db93b19320325661081c4c0056c690618b7d0647d33c3b41138327a21021895c896078030da9e6020c40d3479976e043318940ce2801e9b921954423b003ed7220a2034b3882b18688d119538c8484b861e4d8025700e20ae93869905d8081300891f601106a51162883f4b180a0c7db6550b70810604d351b42d236007ac1c89302c1204450b1105400a6530840847803883540382c4a003c45020943632480108dccf10413801912be0b416c8414660224df100be221272b118818a7920020f01826a8608fee149430237619b484a22c86e4c48d932588a5e555d06c1903c9c1288114b6ca592a58f000094a00c19e58369840846ec66c24ec91040c8e2c14e4148100e415049f093008a96321e189c3043ba942209004a53850d606aaa4964b1a9610dd0970828ad8104544002d8083452531235124018171b80c2ed45821b1112bc7cc48cf4a2df454ce00e1080e0c48cb80008b4ec284f3a071a2fda584550234423e1b5a2d02241df262565974a038543b677a5b4c8c3e2ea29b61022df19a93e718d6269f6620a9f226c473083cca392bc64da44ccfa622b57688435ef818030570265b96100a8a5ce475a31555f1944662528e12eacaf26389c08d2d8c06c4b8108115ac11d63858ce48930b408006a21222c8511c486ecc24201a478ba98bba486ba4852766fc105c41b8bb6d3c89862c033b40700364105129ade2493a2b453809de141aa3d29e8983de025679ab0e75d863080d478c932609c1fa1b14209568a149d00b98b689b203f26316419288d4c710010b003f7c5c26b33254d2068d012070678a2d8aac2804dfee7366c81901396b74fd83004a90318b61c0be42463b7228ad20109604802001e250858082aacc8404708267ca34e42322309d9e4c720c5084a242103b45140a9b44037191131b3268137982b4c804329441e0ce82e48812b35052046a206bb2ed10abc6501f8ab842377607dc5ba20d07a00e2ecc74b2b63187ac4b324960636148082052008848c66a524091050c35643168358d8e66923b8800be8bc12749998ce3e924ca91261cd55c9e8b8c0ea4a5c220352c50c61214b0a04d3cb6264e3912c286216423eef0e4c422b5bac8c84c42092b3bad225c41124115300405d1db801eaa8232fd194eed25af22c30ecb616f4180aac12414c379d7b8bf402ce4599118c352115121e9b37aee56301a411470604f9bbc40ba14348132e41224f02b5019878052374a6ba106bae00335355d0d9010626eb3ae86e016495544e52e3e108dc491a09a2b6c588a064f0175320064aca306c30030a34435c1b0ae9842f103328492224830350319e16183c115048da478ac90008c8f0c6453494131ececb26103443836870ca30a629e202b23491010442c260532c7866925618248c838f8c80d6f591695322130a0c854441419ccc870bf8791c09c312524050d9a14148a83402134c2aa062b52ec54e4345040439d9410138612381400e02905d6a8c2e603521c004bf48d42290141e841e01c914a4d02688c002c0889c28025093881ac1d1012b1a4bc1f0ccb21008dd21362420440806cc07033190ce81a0f75312a0d2700219c18c006702e0a0829100e342738210a98412168ac219a60051390083a4471002f0498fa822a009237ed0068371614480f20006a32939161258006dbc006046143192989901ca6084341800712644832241984e0442abaa006510d33a790a799a00eb9c49c4bd3640eb65e81da1ab9184e32e45bc2a290d5113a86640a00842c469535270d5229b20d4e0502e0d600193896c0ec65a64914d85941b480209d21a52c9dd93a9478831a52404d472d919ca08b8837d02cb905ad02394a683b2d79c252a6309eb9a5071876a1cc8c5c0b271190faa45a4370a974cf02cac283247520498f22f49ab24936e5d97499580f31e978b15d23d632011eac3dfaa3a01620687e8e514040409a84980d8dd25263b08a099746145677c0083e1c361c9923b427b47d2c3d9189d20782630018480c6625d680871ab000c7238278809c7838155098000407091857c0621620ae51f66c405400c24da604024da100ca0404af330ab8e72cdc2a29a41e56f8668b16a24aa02c2381bca026346258101c00c9165d0cf9f640d048014050e03744e211611a4622a00fbd5f62413650058c2a8c04650a18903a7a190c98852f60a02171f000d4f6405038e080236f30009649508d9f540448214d4d241100cc8be710275a149100d04a65d008274882047a4154000220801a1894e64490221c04440051484b9c86090a69b52058324f094b0b0204341250e3af730d11742838c2800a49591e984a2ac11c1044c7019017cb9c0f0ed6802583a851d4a70bab2d419140884a109482400aea31f02166408873100038c00c11c638112a68502a8fb2694b360d08534cd3565046201084d0c823209b949a490122d2883c03c81a6d3602b44d50228790cbc4860660cab54510b0a08090f2a1c6e9260c0b4a691b32c9b256dec8400878531c639c01cf5c42c0cf80651db84c1818e661630001af3c647c285c287059434a616e2c12a6f0826ca7088c0808c331051cb308c002cec1ce104254118c046838421038612d1879be10817d60b77500a5192d08f63f948b06455f26486c6e3ea59a31aac10245d90fc82006ec81b846a4581e71ea1c1b04d16050c51e6c8e2e842210a107119003ccb9a56a1181e898f84252602db8353e496063532cc082111ba5f6815a8033a20b19248490100556341514e0816140ca35c32a119015062a53601218830a4b94b4101226a525b05110044a0a3649256703af02861a2a6107d357c3f83800602320aca940c954340182ac89a238586a19a01d20d201902581b21241b2e58c25a04145a4040e20d423cc001e44e0d33199c42e0887b190625a91032a8b25ca044cc5b88b1c80c186621910ab571e306e9e230b04362110e500bca91022190458836e0e83e04d497a439922c4b50eb4a2988aa45b4ba65511e68132910f090652c3d735a5ee8a6421c2746190c5a07ba125321d8302440205e0b23060f860b57b4002a62640e0c8e84335c179219227103dcc764c8cf032080f29808560f43c38c8c0d601214b42886dc2bc49a074efaa62591a481846cf21930082801501328404e29c582613345ecd14a2517305988fd358430036e2207730fa401449317104888886c60a231310a40d78a4a9161dc12215111fc79c82c19c613cdd86c587790994e085f16699102d846606418187c90c5a4c16584e020d63852d578018295885888ca13760b0221ed60a806c48084c83c2234138038822e0a2a06828862492320b4e100781308e104d8522060491ec1f0848c008304b31ba16813203c03ac8d943d820c07807303523892289a18a324c20c42738bc335a05344e93629402450e0b6530e2cdca10099e95c92646014b0e87d758639118d78fea8e201558041d88b2009669d25d7545346690416129134aac5dee46ef990098c21451312098de623ca1631b6216c9741149fca0cc57832202d9690c5cc11c90142616018d5713de8c62a9322000cec00159498018e1725b809380444fce396464e4904a1fb809126f82160589616f0a30c0a35508a026200a2cd0a290d103a908444890a18c8530849d44692093c54c42485c8c006042093381934068428620a10000a112d1544941aaf6101828007458a8a3818322400de9db09005a107696b60dc2a43b410491837d932603a5c061ab6840358b4dc41431902871504867a0e9190044908083010c500f15a107c2c7246a1625a099a446b701112e29b28673e801093c401381aa49284c811249d4af414e08c412149820c8abe00c889e0ed3494a5df070155ec550c808900652ab00ea22258418e055d47c032d30110054a5658313828adf432003c0d06fd22689d88fd23866b35808d1b4e45731000820f290a6824cf40c4930c3aa278d017a11316fc813c90624ea9400541de60d2084b60b8ff1a39d024401e8bb0c800680bc0f3cc141868749a798002d0125117098034c940104708aa1ca20408620d1b9630db8090c0646f20e4d15a0a102325320c9eba206d9e04cd60309d54ae5822403000191c1060011012a106032627887028d0274435b2c278b91214459e05848f61254b0221869095a480a910201c133b84ad2443c6589102711110c430d20e20cc1184400d68085366010289dc0536503b8af10441512c206dea5239b563817d00a04009004c309862d03a1088285518b186296004370fc75880000cc29461c052210031c7590029c132a0b81eec88f569b168d9084ad04c0801b08d66481088e700a00e4d180c420c29623b0d4913110e6ac20a70d860a7ddc30e101a3a1194fc823242f1d10d168459e3591b06c07d13041221410e647011f2002020e8416692186b2902086bdd8efa1d693814d168590f188090b2c1a8a60541c34a800101b464c6c044c241cab82c1d3568986102490221123cb85e1c3633328d1b42214400f2904647f58d8a194eb902d8313d8183a7a6402057688516a49a181c89527f00801771b0068a70cf8068e30418c03b87f0a34182085cd4e2640801fb982901727c40600cc00728e01d040a337189249944d07c96280b82650ba4b98254ea226d1134c019602c6081a7d03cd208409528c02862062014774b8301030c5408540209100bf40e1180a0d12b855c368830ced260423813028e804443a07681220c98b92815495863066113209094008632e58bd4c235618843d0465b391ba6df808b03c8c0bbc262884409e1ec8ace0730400231132297c002809020d0255881d288d63ec59011910a63808746caae067b12283f89e188b48a186cce116233d1091e6063802448015650080994b8655eb61cb921e06348291df28910e245400c06326654010d81283e88aa980231c9412329524822d624f704ccc159ce6c0688940a9c440c2109246d0e03aa30d17f9bcca31031e511e353848a1c8b9473f291a8acac07fc133b20c5258757c4980cd903083c361402936056270581d61909721274e40422c610a30a984468800e010004663320cb22d95b245ec1968a00e11580326d8e229caa29285307cc276112ab0c36008012ca9a16ac27020f008091dc40208a540cce81d8e446d01cfc204400cf90474700ad21705c95c61b8a0ce00624b50a039901070337c0b90e1bae04280ce2e050834065c8924fd143209b204d815000132c62063643481064204e7820a299a214af1081223e4a9033801f81824d25e182609cac040000901ea2543ba58031fc440e7605b0d84232bc78258d17266b0280c08482e12a5013958802e3a03886c86610512019d92038b02d109515a223220112608842800a8e4809842103a199a024610108baf948ce61254804b01464c8064ac467ece90028db1d0e06800419aa9dab4ce543278b4546852e2a104c3d9f32a0bf88df26c1335074ce88a03b7902a01a72a3ec018a449be6035620e71e27e200d098514e5c5200031dac8125d00a40af16c002206e88817016143f910408460100578c5011b13089cc558065876e061a247f82f302804cf0c80c5012011766130071a98863cd40205f2e8600924000104dc4bf1090460b91a54a221991c04c0514298e454c01c72610849a82845116384291c0c73c053d900028077820c1e0436177201a52e04823323d016c620a6801044a882a821100ad00c7269403506208d5c5009a88000d01c520642c420c28f988094074c8766285000812068c1943d922bc150b71030600177d11044d0103699192a9028ca014b8a0887723540e002f902e542a99058dbd560715629d002c8b245d298102e3169d23d001c80602bbacd8784a08a9ded5986a8b150da71ec8c4661bd08705e346cd8209ce4dc1d741039c85cf11b4f2c40c35411ab360899ef7e4dd4bd0312751210ec0930493a8c89431cfd43263230404f20c52156a93204183aa077848b094ac3120d09126746330781879b2215258b9c42ba0e60b864185712310f805992604266b0804074f435d2a08802b6840412aa20ab83a010f6dc83083264d2bfd88082a40654ed81a3914082953d4861400f5392884b100a0461c10744ec118439a72637a57c84416ed1a429010dcc302295310cc90624640640eda2440e72a904c4875218c11488a330e528c2491006d332020976b4dda68189c8405c1259352cdd09be59ba8c22af009172230100401023c990a838d000e01008818af0c0669400522f50221580a41e64638760014f6c40b10e164906f3263fd05157e890e3c84334a06c09a1a3210a6e14f2c96ba968df31e922c00e7bc8b00c8c21826881d0b93eb1ed32610a2244476be080ba48bb18d997d1b136b4bcf742198704c38b2433140fac31852d115612c68524256185709794c21818bda177084192bc648c31e75c6b588a80085b106bc4aa2fcc320184a4920733450460453b24280f2238a05a7d368406dc45ca210c895d823b89a043d4359228d14c019428257820a940a40df339e2eb54813068f96ce20d210b91cc996f00511e088722948a529c51808f5525f2c8d0b1efc54918009c645b26c10ee01a622318b3fcc052162a49b3110334c13066498866d2fb9980cdca4151211090456922b46184a3044582a1411c006e92651c010d04206657c1219904000331f98924843bc598245d2120582534a2caa292a422ad8a5e795628108dea81a26a145cd50c527f080003075e40f5dec33652dd705081e3080804d703a8314713c600c01b6961512238822e3a449c889bc0cb00d52b710079d2cd226839440fc52f3a0f701ca4f0fa1d74396ef020349810da7253520b88188290e248ba80c14d03691610d9845b013399925426826e186044cb267b05590026f04331021600a92dbf2789c44885900c117ac19c0a06109e5d542ce1a2d985640402d2512ae48801f41b1beaa844568550fb14646d7035b8d0e670b339a5fe0bb9a57362fb619c343e37c11bf36414083d131614e24485fa1b80b0aed3c281825301a400704680c40cc82c18a85c825c93240825a4e3005280fc084ea004571015d0e610101129c8b17220702120e64430c08822e57b12739a71148c00da3023103e2b98a688c930992e007105610ea84051207c138b0ae22a81810e67186050048d600107724760c996091263f2584a84023f933008a42d5086248588540370e48bb80428360093d0ed06a6318a748d0036c4286341b102c11a10914c44de40070a80dc3fcf6408dc1d840862d03500130e107995a062bc4213290a25d7af504213d23b05d42624b88aeca191c09471dd827883983301d04d00ee9981caf7d1206980058036e11f23871880c4630438850aca572248c867d4733d247a0c50268c391a41826a8171e51558a481523441e2202e709bc531418146551a1fd985303202390f09c8086146323b91528b72033de93c55da0808947c80b88f581b1ad4e9881f42b9fffe882301c5388f8b7c6601905b046672d03a0c31fe4332e090abd4663155308901ee825482729857e280512cf013484236914995669024f79904d9212bbad9861793741317160a44514162d6a041d4108a74a06dd3140bae28201ba0c82061380c14b100af2528c5141483c534180444b72210d19638f22a790f25b640873c8ba08942448a4cd6857447436b20658208652219512cc32d8c94230584d0e522e74f03c4198704c1d418c61c2818fe0258225a756588ae8a9162704b002368d04689e0ae426693d5636805295f2d9805014b3221841000400f213804d48f06f25f329f404e5833d613a02872a000a91290886411044128f8ac4f700890109686b2088b9401a066a3020aa4d400808384148ac08c40f033874804874212aca19ed2033a83941204a10041f00d3537270d9521fa150b129264b12714036c9000c889e2a69112a702c85e28e9cc014534960a28057a6d162005c4095410568249289c165204f80e5c05812083010f30c02d23750ea056242304d426e6c481509e81c418202c31d40c848381ef6001c00f4512498166c8c22628a8044d127e4811b71c10261118e081d240d9283f9218c9b52648309db9640637826a50d0419260a708f5cd15641f01cee1e911010985247ac110652821066c0224c00c882ab241e80745b6ae14938b098a0e42374eeb76639670633043dcf648255d2e9d9045d092189eb41142070fd96dcc94a34b3ea098247d825cc33e8768b22480cd38e2807c531418146c062325e563063132a8ea5541434e21b939983ee81d0a0b88c02d83d252901470a828039a0100806573358aa24c801228c34cac1f5224320c3640e3b6e12449873c722a8f0a0d648c919a4c50ace12671d0a4363469cf42f017f4461d39a7d7c0edd307464a45cc4f43162bb488150af8cb181fc0401c2d530d8800043d4b620c0244ad8c140cce6745620268506088cfa291305642288f88244a26c615330ea58000133a99870f3371226147f5808a623807ccf42410034028d20241302201424ac53c19f1f60d912e1213a0089e044e315480004903001651f8c39624ce556179862ecab2a43c04615712883f81ccbca2438b0081024a8238a8a8844e802061296ee83283a00781064601e584b0a0ece420431902d00aa04338a98898a45198192bcb22423008031ec0642248032ce8047a69a17b59ca6de4d632f1c077dab6f8d0b41e8766a890093e8dd450d312c9008ea6049db0c079c64c9f5295fceacec7314100271310f50ba0044006a43e27388c907e87349800e69d18f191042ce323cbf414e01ff4250265d8cc603600658b60d7f718a5067c0bf1f98a192e2840ce059c3cedf4a494421daa7e5e996418a18c6986e40b534292728d786b88b0064c0354f0ee280c236f113d85cc40a013264907492303008d5149c43c19909840187148b00802846a1500761824c2f609592140a8a3316382740b80518461c19c3501924b3cc302012760ca2f21b5e5c2550b8c9800626b9190a80f0966c8a31d0698321a1518946e05219413c6e0fb1240dd18c52703645134ae514d6603ed02bb7640b00210b9a4a8820a36243348212683408000170a131051d90c47b032ee19928101c059a90d75606c03236888c4c598088009ca886b015204817d03c0a21d8564c4107d4b12b59ab1440b71dc01283e9583da8d7840147228db8494271f80335f6f892839801baa0e007925193668d6c09cc18401efa4c9206c82210fb0871c5924c022a2e109405cf87e22a9e2db26b58184888a34f7402049fc2e7450cc392110c8c201bb4cf904084780e15dbac6b2233dd0a24d074457ce16262405541998c526ece58234f05bef13780588110a3f8019ac0ba00273829402a9e8613c269dc8e62a32c415206d0850b8903c9e160199540319944f9316312586d50102533f4cc6e1a44ca460498241b136b2946cc9002059c2c918426c6093808a02c0082844354a8c26eb189d5c9183300aa61b827d97b99a220a4cc5700791982e20268099f19f54264c04a098e2fd03303c87c4561c708da444722ff65de109f8447892a1494951bc13e6fbb30c47430c31ae08d03d860a37c32c4e39504c38690a5582e00218cb824840c8668d526c1e60be4cec8d0000889251c4e20218c971190c40a7863c4004218cd08591402c81044b460410c859ef2100b825cc4b451c21e652b66eb00018464e715aea05b42b81210d29a05cea3008139ac4ca044030e0c8ce44315324b09c01c118f884500c10608233cc93c116601364522cc60844d20e4241311814a1f84aa8f5722469822c6a267288098c1a040570530ee720a5bd4f9062e87c89b48d081c0e507944948009609df84a3828047b930ca88e0c1a91028879c017e19640900d4443190d78432ffba30100f828cf7843903d5299a359c100c21b908f01e20a70260711bc091c21da76519c54c6086214b1dd9c11d04b091b83c2309047130a46ccca563a031c20f93c916309ca7f01b22a48b30019af4912a6cd599c218144c216648a50022306c8b034408a2820e603591501c8545f3a068fa5424ef54310e89644102e59702f00c1256787200e02418a55e13cc2e822481a42c4428072c324cd0828000a233c3241259d2ad8c8b9e014b5d0586510720a05701d034c00016945049ac500dbac82f17fca9413068305593080c8a9a1ca8a41dd811d11037fa0d6c9f27ab9e270c0986eb850aa085465410ec0a110ac60a2cf06385c962d19f1a427827ad16a60b151c01c034e932649ce69324c2005a640c600950df48e041452b2482214238390219c300834c114d801400b4c3089942368a84030851262193112050211c9c643041ca840e8201352a506de0880442884e40664c4dc103a12c485564010676108f7789106c3dc10bbc723c783481b210850a2388d0a879e664f31e02582a75a276db2130cd94201a70cc6b009c9030108920423c90274aa4bc7500880e651622da2a62401e000820bfe88200c1664108192a2e45c8818808687c7567e455800113692988549e2a650d1486e06499d90c811cc601069080375145376270026dac7266310a4517660d226da4534448f48e8a0b000d725680300a8c836e2b8da80214104715a9500a87334608e111d04290e66c395646e1c8ba8f92f182241330ac88d4e15e928d83a20e17071ab94dd83408f25740471600594962bc611fb28a495b3481e880c84fbc85a362d8d19902b20a9840202240f18e088418eb1f3681806484da609ca214864930591504d4398278a6e13f941094f98930828703252970cc02e5139589984454f0154362d1b8d826a825609a0aef2c103ceb002d6234490f109c95221ab78113d6a5cc62e90165c51dbb7de94098a0703a858e4c550723136d5ef580c3b584550e7b370de84e45c195c07c84085c44290bad19265c873278c29c60022249b4c4e8460c41645d5b0aa06c04f08ce1e502248130d849891c91a7c152b98180340809000c88069a46d0e81222034459081066191258324093a0a52088467345101f58401a04453151d80451b800002a46eaf1208c1ccdcca204c94a2d79c468cb28c2d8ae60b90f9535f03681cc18585480506d48305da870165b3b0d834790478a1c8864e603001a08520c04ab2327e2a282200112abc8de046088369c20653a110700cb3c893159c91827ad13a431267441dd3cd79800862de5aa7589d06e19f18bc4a76a6174901d06a98f42a70174013ee77004410c814aa9228ba1c104bb2b7912881026dbda0a251d70e988340f200a01426671964a4b50850014728204d07d678576e05c03f911d584062d66592889884901f410c38460a330408929381b4389305d8847e026031d9f2c481d33098067d13a4018864ec0eb6003381df2044e3b0188825408770a4106540e12b00910590068072284d5510523418146ac1a4040483a06f00c06b892284d87addd28860d0001b33d3850c880d486828a184286058200400de71ca204a8406426c44c5b1051f348031123103004401418990625449243b1a4fca8c14837c410846883e209309440e1ac51f04024c0352b1409900e65180c0a8822ed36c10110c825a61a492419a63e2706088980e68979889884e0f826401231c803b0081518bd41d21041aca80620421687970090124141120008ab0630a14080f8c3176695b04426632319421ac6eee3460a119028500a20c0a08a28640c04c04946b89410304d84c310616c518641d23d1aba881d8b63861fe0d810974020048584288c00e99379461021118024818b576c8b459456432099b29365c8421120696024a1340580607314934652dcc80d011800b08773dab0608021c743432bf008c0a601930c2d87226016e4ab284080f14b929a80b924423212b11d50ad2371b78c712d03259ba70c010be44214008414421ca6709c369903a9b384f538614669308c20ea6e14920f843ca332c2d041e03a16565841190304490518c824920150321451cc0d361e84a881f70ba18035106d00161380288e88b75ce501e55e017b1910cd61574762c099d21a0034518084d02020301b25c406490163800807c80226211e0203423289980c40220c1090700305886878251a630807441c2480031473c764558141c720f344006d839361612500a654010828e62ec61891d60c61046266b2c13e66d100c8b05c0eea87c1019dc084307e1817900a4e1f283b218084328333ee05881e20945899944e413897910a0b6926c83716e54e7e0d301aae104b997a8917ca295220e1000cb020b3991b2880444a6107641806e55c2ae71a6208170c198788400a0bc322041a2a40b157b2910c18730a8225700632bad026c6234826700a9874ca414064450c506c36c8b84258647119121083848f23584963188490408253c8240204914631d520194850a8bd2048486d501a304d8865220e4ce0944210a380dd252b626d43802492020b9931c80822e0618498154852613809da46f12e1830cf98780a22130402064d11488989a1801a028e5088432701c104ca809885d0001a0332c03b4c5db4a42a4a002400c03c205a917d8c41e656d7caaf4234991ec1081b8a8a22283b2c186b68411680c28ace8160011107ccc8220942dd45308d0116502d5ec48b55c699e0a8066139942e42605b02e5cd30a084b02430204ceb10231a0c82960861b8040164871c0300d1a5d563350180a9004e6a0312883c6232482286866648a012cca811c202a5110128e0365011a6550860435731ac9607f0020509e7b8412ee1c30cc45c117016280c8676e32a1c44180d0b6230b452c8506651fa24cb0e2e3245a0c3b74032040b106e5cc02c0b5bcc0b813010629c919202b0087ce2c4a0066223d90902902326203410540676da4b924c802c1884818081460f1b81f8055890018c30646743718a01188808f619ec1c882808193c413e048511d3840047684344daec58d91a249810b88e248624ac6804529360b0528029a644a1011188fbc11ed17cc2842442e03a20704585660aa0c55aee805380ac8133c106092831b7e837401f345464e90088a168940f8280a236b54c630329016457c074e093226d12a2e021689f88dc5fa3da93300590306992518a426714831091c679f04c201e00642ee09830d4ee022e08a0eb0734209016570886b417817247a0e0c720b80444a823da574cc9a50092c87e86da458132028052482525a8ba9d811436d0a6dac2307d88309802e0aab3ec80a128d50432203957524fda85011d4c868832c01446063435eb2116cf03c453bc52318c3ca063ebd0188a163551374408262f3923e8ad8c49352c6d8841ef3463e510201c62ae60884803295700735e10432c04019945c803d4c8d13241d2ec02710b25a403180208c91ae98fa825882d4824491303028c064a1202eba185121c72a09853402137007a04d91c6d4b02809d006916710a218f42420f41043dc766c10b400300ee4972c118e224a88c349bc24620609a022e08f02f3182200d9f08523450d0822c8601073804c80a04c2673c0c69c5a009ab52c085152300d15c83658192252d90668b62000c028450a704918c41d4007163740a1cdce11b0f48810ecb3c038d0c00066c201828001ec93a8d84aa821e631773147a0e001a60168caddc83f14672d107652a7bb51982c4d6c11a82c4a48e751338e6c26283503788a265a19a0053a240932666aa654100a01f06d00c000c622216d698288a122030f4cb280b906a0db11e58da04151c1205232111740c40634c01a2488520b9c2108401245eb306401414421cc401dee51a824406740ef1ce3029296a8066012003909190510002818fb51510794484150e0012285b0863c0820038b2bc21be5161ba6410280d200b2c8da44136010e2241c8000ce4130d01fc16e813900e77c18a49e20c131220c71894a8700098d1aa34b0480b61908fc868213682b01fc1c215c14208114201ad30680c110d6004190fc2122375068a26ac620b142c69784313ad0941d84ce015519871fd2240d98120888404040000065875e00903906e034c450403858c0038a6ab9a9000c49b211e41ca414e3d40245070106232080e3126107a85d0800891c3211860a12f6e1958372603464e111953dc487120c0b068c04a9a802005fd668c4c1150c216a9b22808b9400430b652b6bc028000d23d01242403a206842262597282d9040a65e01d5132d700ec460086109c35cb2a4590c0e04e7aeb202a0927e42a0b907182479320dd14decb04241a50450284071986c0d0100a20b13118242e0a80f3585a6b07310d9c094240cb103498291512322dcc46137a068191887822e36b3b4eb9ca892a20ac280ac28432c31417a8ae9805954cc25401012032910a4816708c38f403511091424582061f0a71cb39ba8137011980a1eef7a19d02ca0770ee15a0d810663c62b8910b48b3265018344bc8a2413c0cfb6636502f28d382a892701540576b82210d2a2f1088414500b582660a20253904461427bda8105920207bb1a12900800e30b003e65c4606199184db242f729045c4600834d52051ae72c40489022ac0cf10356085412311c610b05209b26022e82801110a009086b87ed7b1463c05007c981683c5614f5257e0b2772849b64202044440344209c4cde54612dca0058872c32248fbeb8c38ae519f20c902180507a410c11934089900cc1c801c3f305cc2300102678f0061c13104f108cfd01639c3e0ac06ca01b830c835683c300e8bcc6c50120bd020058946788185f08701737c680b54239291816048a4b53028946d08423685a88d8802c386412235e841e12981650de9b0e410201506470d425808000cca4a03d6e8451a30f90989d874423823ac6315694526402bb3036037518464938f229b219ef02400a2680031419800217b045b504104c3fe8c92693104f2c5f34c5022043fbe88c917379d0181ca13e001a00800f2038cb8a8085ca830e31004e22caefc3f584144570783a80c2421163130a8e017c028119fd412e540c860016a24dd141371308405000d97042a3c20c099132b8ae1a7f18e154154190a20031dd4956195684aca19002b03182b8645a8123f38a109e00419b60c9588641099c5904f527001b3d8094a260c418c588e30ac0830e480443011d52d867809a772c359e58f605d1c898822e507121096424da108c0911c091c609001a6a163ab31ba04c18ce17e54c419961404c41108840893400be85af37415601058a007581304290428a8d1578324c41c220382b048c44411db38a68de780084c186aa1290249f3414a824a30395011824c6f441bd8da4927da180261826201926688da4760e640908b6bd18660225a60872129000287c64a90663c5bec60c70a09bcad00a878927143d202081514730377851249b510758553a609451eb1e6414934098b204c3d030485861d17a536146e878228b1508c926288456090437ee06029a0a05051c5c1cea4ba39101592c46dc73c0134c005254780249f2010937c12503f00f10e0595b0b83416c8e362d82184094265411ec1ba420218a66bee40d2031291c128c8009386710000613393016039862c0e1870cd4532b6071855826658f1192a982759769a24e913cd04c810e0094c52ee11784c8904cd412bc5012682642040cf049c0540f0114c45226d20a1c0f046210ab8e08e28402f111856819a69010b85500048871a8de92c70136a0400d80014441bb41f89c016f16401aaa464a90204a4e45b1f2cb3044808614892510390c1187006329f51708711e9062bce066313c7ac081521000001564536480b40c0a5d330a1e845d8802839fa4181364fcae69513c58822eedccc4c830449ab0a49c82a8f009ea0c11641778a1470302b0c65a0086722a748319b9a06745380500150435f3004b4028293ca18d184880624712430c692441aa49e980a769e66150891c382012a2f0080241b12e190f1027206404300404441eb5d1148039599b1944374662b7a982158c280ae1100075822001032b089006390508f00008024c925411443aa1fa56cc4bc14529b858884806206ccb287005ed067ba50d50335916425b1a2668b080836348f48b640102a08e681ca9354cfdc679a20510830e0087041039f09e314844791dd3de8a9b4b30c0e64b0100f2cc03a927a2b6c1a6c71890c01d871ac883f080962958220503b05d4b171503d840b860d2287a045986904509310689837a0b90000e3423953a0083c14190a081a8b680bd1603b0660a648290000c51c4c0b3a9fc8005f81366514108a7b2c2cb9a694a2c657212042c274eb63d8141186038869104d82258a3743e8d182ce0035541c9b098869ef2908465485b098698a068a3227788c4c5ca7a00b0632043840c920849792aa100ac2530e4146c9c00af38e383057085a93c70426dc058622d9e40292843400e189971d04c152f105413274e6c400ddabc58e22604882887f82004b3c1d820cdf212e01488681237ab8b002652445e00d8218832a31110127cc20402910882b6439233ad9042d84409716de05299311c091cde11e4e1a19343f367bb9a8c0abec95c0f061982e50302a084260e24ef4b5ac84000dde9c20d8b22c1d7297c19c42454549f058490a373c3266e075397430319a608c94734718241b8d0289250d9306b70c2c121c22c07668ac8e904112e451a2d870c1680314541d8018211448b80e09358106719890411411cb1d4ec0106369fd88a3164014df7608208e3dd20c0164b032ae79060ec7a741ce1f429c906079016641e20523a0cf14a4054084902464cb228919678924fc6836208d4001641b28b1c6c041bd258e2009d0614b9900849804893b5411c2449512f4102069206608561c54eb7670100c811f70402e85da45c3590818988c20823ae519b86ae0e068588ad4092c6698928cad077617924d07120258a4c41016041b577b0386e23270fdba51b4a14e2bf51c80ae61a50aab918505862032c0007e906c4124b8c7c63d9f16a4d224e04cca21a047662ac1231893c218cdf8042c0c64cd5ea71b85ac116332846e6431270138be40551ac1da034384d19ca2e10870d8ab563b6e50b840789764e391660b58a30059ce045bcdb02f98440e151f04cc34a3a893e489a38608185ed38414d37b413054a89c10db6106d922004e0013eca041138012185f18832e109613a00d70341d8cbcc3d4247988e20aab12158b70e3ade4c7b91e0524249a623443903cd606197231eb6e019028864a4344033cb48f5ae087609b00d050382a1b412c8485e7c21c058564404351e811465842a0b9000c002060b901cd928200553440a1065c9a184050818322000840c1acfd19815cc0c479ea00c921488e42641d4446a0f200691228d89fe9025a930b06d41920184042818a619b24d12460419093a485282eb343303c6122f0681740c59e631c024c8ab2b41ac22a4189c30c73c8b8c60f21141103017db71b6116510cb34ca26d24835e4c515400d220a75820732924b30a846222235450c147c81002c12aa4c50622d3514a31191d89ae0dea5078124ec912248198fcc3824c709230193e118330008934e9622d921e09630e08501480b94820be40129a4cee1257b30460cc04a2f054cc8040abb1a505e25dd10e502032aa16c4a11a82cc504d42e22caf9c7ef711da504403c9a2d19544201716403f82b9e4072544e59082fbf3c708325487667a9b850886bc621196c9d10cf1573470ec04c71c24181c082b07cca18d2df1384d392cc5d4604a248990fc8abe765180649867c8d26425c30751b5111e588d47ac0792812fdf30c73036c20845d47937989f8c11be68036c8988130a52e4821068967a780090160a9672217a804c60a114212863c45f12c04d154d9a030a33b0cd460d627494280c11b948b1dc344c3e4a2127944c03848a854a0ea460d2b6488c481160d540c60922b0016840253030a01a119c38698c292005143c09a40002226496a2c0a08c115409f12049d805e9330954a1700d1689991cda128c13570e2faf685391a18af107c8139c1c260006326059411138fcf68c2259905d11326d0682043225da01c49823476947c9427801a711f12c436231309a4dda1e7e34a1014cc2a71161601a18b609be88b696c621a2a553847b4cb7c2c86d4d42a8d01a0a2fe97cc365ca9a50c2d860a5b40bb33208780f680431841a3c1b987069a404e593453620cf82294180e60d3035b0534488222c192c689bf2558b65ca8ac478137d8284004b66028f8c2030a0551cf588e2a651ce9101c081e22029812098a0b08b612613b00625b271c03e2100350ec8828a53003bcc6847235c2a2ce108156b86029add8e30006c8802c9640e7794042b0ca19883c22caa408165218af1cd9f111a043a08610ed08028e1b200b30a80826060166300205c08e154b1b08be02c431ebcd43450d140951994a59422803b0dee631924046c08a207d7a3426fb601b93c4d1240044a9eed3638f0138d5285d8d1252a1e13a180318a536728e004d25c40a5105c5635c926830a47404203441085e867816206015c7e4573508449a22eb04d07e118ebc0244415b75778028832dab404b5d620bb84be27317028324ac40197044c20a166c34b31809cf64a0009122443409211a8c24c0a4a8c3d0c01904cb1928895a2a6845e751124c0a5a2090b2098545019a8390a16540534d4904910282711284ed858092609928d6905004298508d2ec67f9342b8acd21421718db8ff8e5a5d380c579202a88807c843440e1642892b4c81051a50c28ec02a5088b864f72104300bf086641bd270d331440968c1986640b3245cd18481b43041d448da2c9f127480af0cc53dec030ac403811e38d045ba74005429048c5ec01ca9d090f1c280a050606f0e4887195412b30035012853e01017201c500c20aa344a8959d67e03f909af0862fe22e0910e8c34a4be0988421072a172958c40c6092640a10e00ca0661c902d291b04938023a82cc194110d11c7093244c996b0e2042802034ca85a572044118f0a51241db16c063e21c1cb268452063002f5b8848841501898d7422a2148b788258966164281821762d83c4602060f99e5984b08550344011319886400103a5cf4e6114202308a6a020e2082815f6340290220104e14d28e3c44b8ea1c20cc9844cf22c499b64a8c2c68031421431b6233a505104fd032758910091291f0d90710991508340a88a180f696e077104ccca07c0060c5005c1087ca81f0008652e9ac2c462c3110168c880c002e9c215b93e61418c33276408322093c195582510d3f89b5e54e1541aa69c45a160033987a200e8d18241792768d3b810879000137103824c19c34c0112e9d99401d065899207c19a0a25c0c06a07819341600e422592a65c3e4e83690c203a20875d5b9128612863c574348928693eda292adc68e340d044695d98fe08360de9b547912e95b2764c4a0182f38634b606912de82064545b109b12ec3f208b57a407a92a192907e8bdd1529dc4e4035d81022831825ca50816800c0c05e64090014da347001e8900767118b26b8326b8a0c82c31288740310f35f500ed2518229803469e37199196ba5347410630cc66a3012bc7018cad85e7390b83cc1a3841985780795441330c8c26074088cc9e45cc1c342c2069c1020a3aee0e2666e343c162f1cc583bc878c089b827d00239f19160dcd9771c5560130d09459e294706718e098f0a518b77a8a085c03302448f7060320acf9564c1dc8918215c950213219409502cc1786600150690870c9b04610a2245a3b48985180c51189006eb6276689f88f28f20219107d0414009d19c8148ac812268c17048eb405070131b4436a53404052609b2a80430230a7f449081c0607569bb08c8aaaad1d9338c684630211358012f1c008096ab01127288af08db041197a13f1da44b0ea2d109550cf2058dc4647a868d5138b13c002411409b2f0406ca3c9887a045e911298aca68e36a5345b21f3450c2012798b946d38c18625e101a98ca2c81d661822318a7e6491c030a9a024826028d243497946087811d67e49c12821f309ca1431350081c3c4454b41b41a8a15fafcb90ae30f2b87295246da046ce62069fa7ba932481ca3cc5cd40775180f27200bc8084408e60e6b4bd4800071f3e0220852c6cc381670de0612830b413b0c0d972449b5658e6e26bc080d10078836088d6320773a248180610da9689957d802a8f98392c9a4629002c36cd040f2b0a8e907515a201e92200444ca80e9161408015390099304b40ce1429885880a8fa803ac1811e2137e1188648502660e12c5b6e20b012da80226e470071118c30846801302120f80e88ee1e4044c06340189b36ec1201915841ac1f125b1145400913e022098621ef620940bb0038141011a3e424d304b818418a6104310a13d004ac46e1d2666682d3d299e6ce42459b116004020c12222caa819014380892c3185554050308ba46e003804899a28e384cd0411457e12b136dbed62005718050a188dbf110000c40668fb1370870ad660a12807c0c6c111823441d06c3740d94c38426e48bc158ea0f738000a01d230814e89b484da0a61e11003c0ca40ee032c4212080c2089d8284c3653d3b864c0a617391409a9382902550c13e6540929b3834ed285a193f029ac600e043a6a203d7453089c6944f42e31092a2c00a047138046a65c43aba019e9a0842103a4c901994442e4cc880470d08955dd607434233ae0494a246e02887c4a0c6593541e08604270ab3040026842759f1480a78a657ca0b08a41446fbc818666c952811071cd1ea7f0898000166892802283362c15e04f048265202730a7d907722843301980466230ad011502300210ba2044590cc40100e48104c5009008ac1503041da595c44432c19222806b8f5c85a4f2b06105340fa1280ed066a01889044302fa76c20812c2832bd2580e0a26a210818ae12900e2086f8a5e0256100d8147293c068884288270a911294042255c33b06a4b0c31b4801258408b3398294c523114010606c02581855b00dd40cad34069195f3c110840ac42ed04032a3219c1a0c0a00c0122c48818308384c13f231a92409922c4016784438860db344d1c5dc302335831a4e888a01055124ee26812409f06756461a211b0e824ae894b21508f8164338589204658b5e9c90e4484c0ec9a55089462220bcf03042ea13203d125880824c41a051562e618930d0aec547db1398322260a332190410124b238924c62ca135114229c298d26644144cda208423a021904334b018ce1b14dd876a5f19ea89f884db13c8a41e57c308c9e46583b2391c506130532dd263049288c0986003aaf01b353eb0f0402772400e0ce020ba41b9a95e3645192348518444146c055914c05383111e08026114c528408187f98a10527661cd56aa0823602d604609ba98a3481310910df75416440b606e40c70441fe05c3a0e685204758d55431a33884c6c99e2c43b064cab5169b012dd01ca2311192ce250e7a29390016043218054604260043342840a895d82b5168288cf254312f10f2fa05f4aa08c82a6012a5a84990dc433e0b00acc58b8742364c48770c52910c8d1464124ca8086108588039920da70826201a8d1c22112e55a7f9ce0481058b28b1a7d0448390fa24ed1b11ccd4100dc3b23190b48d1573e11626d90bcd3801ce054f6a4724a008724332d6989980286a16193ba03803a5d6f4804524446ba1912804943b9d323809846233400790e44660815ce28cccd4048a11418440680533a8f9604c8e091098a46e82b43c5c068d2e43282480ca28443728a1cd23ce2467ca280a82312f1a3040a066300029d578fac8b74403af82411a811b286c14232b104cd842e147411c8c274ca084d1003884f486b98004484666b0a3d463c448091399464004eb78050e9a20c20a80d113c89085112d6068ee5561e00c04282288208b7646e063156f02184c8e7f7c0182889ac23151360bbc07547c31415c4cd001122c8978c174323c30888d0c6ad027c8c0a517b220ed12060b02641935a0c0a8368b461cc4528609b808106fd8dcb4f9cd96812a41918908c87154034d588034320310e83eeda171219859080a4620354744500a018163de5445e5609910e81cd1341006388bba75c57
private def rightMask : ℕ := 0xe14610954c2000000a004811002090000002044020020300080c0087040004020209010c01000010100cd2c80020010291884840004060000010440010548044000a030901000e440010802008828588200200100330428082000000000110480210000001152001009300028530a0020010001400000090c01040040042089018040021081246184440054300080003530040080000300a4410c00200000000000a00410220104020040004f8008101020130141c82244180108084410110300004c0101001a6110012d40000009832042120008200c0011000040011d3184000081006008000082800001020000010240120050010032820402081001008242010210440000020045042040004040100500481089044080059600009465204090244008000100140040088082000080000206200801c020001410821007080100418080880320408419060000a7080800225080008210060821000000140f020000100440280280508d20000220490800440040b800014010010480622801001010c000820000000181420444040202008102880188000000240a00541001811160000020090001b20200120e921414004822100200110000d24aa1a1600d0022018001a00004035400a2024021051000218040000802240516c00224100200408020982140202115100823000010040004353080228818040c2ac20a000041008040a480000000302018c2000003944000094005102c2d007340002e000980a28010690000500e922640158041084c040200000060a6b10000000402580006a8107040045400904503258900130000b280800823000080101700a20000009c20a02c431075081010520200300410841a81030000210000085a20820c010000a00c400046c200088060800820a0214a8c0144995058ca2020904308882100000c150006010509020686001144080aa0a00028800042806006400308500c19021800820880100202081000000123800e4000018000014a02020005044050600400c08a00221c8011044000000288882f010048380a4039048c03051014800100c08450c00004060989005482700000010c5001108888024000400000d02a806402002800004484304202000040006430882814008000800000080201081190048136a400440110200000204024044000044944208000a0008020000200506ec20200500000880c000404000002000241108508030040048081010504216110000401f0100800400028042000801482300104404048020008840802130090d0008422041000048840001200428804000004180042219428080400000943083084002c02260980000481046180001381248811101091400028988500005020800004090000200204d046004b19000000410440032060008000214068060000803100000122006000900700031249000401120b134000a20402008088804482040d0000004a084880440004004a041b0004b802000410a489008402028c0008048210408145000400841a21000000900280000040a000040040400458080000030008301e081180441a0000030a8810008000200200180220a23240100088012208410800e4440094001080080030000804d9001018800000802109102400100001028500000001004000130084060a0000c80004000b880602410270000110000080022200c04040880840000000000000040800000604001001905440200098640002800802040000019000408640041000600065002398350878002200810a45a00050c205004400a010000a141c5448c09060c84806218a182428000005000204400030401086282180810008440010003a018080020185008344001e0000480814302191103202005011808900e813249000a00000211300050142050008c0490d00800800110004100010000084020009104102a00000a040800610514080e005020041340804210200a2088000c0220421415028003041000882100000800800303040000015024094808001002420140002200000010800411201000120007810c01400062c401000e0a0020800629080090004280620a10140050c620009845020002000180006400000000802050008080080006220140080046140088b8040800001a800002b200004021048200001008015e4804000088000600200000a001c40020002808004140112c5102040000208001860a20840011c00536008471800128800413008d81000104020440680568002024884220008c8808000086402001082400880c40c01443081010180400a10040000800000c042082080019400800800e4002088004004013010008c490001011088000318600a900820101000011010020000000420000403101040000823000109100408400c18209c22551191408024c1520005044103177501802001000cc0000047400602011800000402c800080020423808845000641203000100008020408088010a082090010408410900000c0405020045400005030008800000050410200000001040104021048010210a049810c40443090520200e103008010e9021001808c8012001a1600080040811080402010100000418458024408000005008409808c8010004029002200210310000000981856041c0000041a51400200242641b0914440409000a20408210640980840414008118880002000005080084b0020425000402022882c88040001014090480108100201001030205000220ea04001008412840902000000d044906400b00400600048000004000020428840000023200200201220440800010002400008108f400080008400309080428880c10604000000680086480000c058082326200247d42408200a1242082000801808a00200300104750820008005030008262040802044900480c198401040200120005244000104014000000a011018220100000064a000c090010002800023004718584220008001001020240190288100202040449040c00210190408618220000241000804000409200602641b29090080014912008209800808401000ca01000542400a0000000100a0ca002810081124011248410204000208181040040221e1000040442000140000800248061404802022000201404600001040d41431080444000a060200810000808002009140488649040000800420010490006000002000803d31ce484960000124210000102128100304000004480640010149300180000a880208012009808800000580108014822011010600022102000200006080211c84100000040004044200200408840284449000100502008610000020c09000001e30802240130108021508220400000810032800800002c0010840cc081408220840c00200148020844150000220c00420023004240000a0020000244c0310010620040025c80088940028100000012420022020110808004080010000800193700210088200984008c00820001180300008022c00090908830050118004003002e0004581003010510000016c72842104006448601024422000110004204000222201802d08000c090004008201000341d006085400400070013130018088004140100200000018841002580100034042028804001840000010008080601c0141089740088c808800280400009600016804084004112219000800880001040b02001021c000400001141018a200400448030488103a4a08008120040081000140088160484880067291144804261601001012882008010020001004c50881b00400c0c40800429800803390004988401108800121248011011804164200008000000a00202800926410930008001c0452004010a1c070001300088200100000482224000000194c81400090120400000400204186000010000104800244204000018804b04a000006009204088800080200001a8080802006088008d86010c040120c044002001405c000010001489ac0c800000201840d103040001001440028384580440000cc000340c0104628b0901c030601802101440040b000802080010310c104000048001108c10000310029400010000800840008240b500085200291101a2c21102018021d0023801080000002014211010480c0090084005230d054410208040073220008c100066180101800ac048000408540e00020d40080080a4000808010004818144d24a00020804c03222064008180046500800040220322010160000501020400c014000020401400442004100000404402000900220183040002080000cb0010400800480080008902018000c0004004010c0800154109022120040100089200204200008100108000824401010840c0000020008000800028b0010089680008902008005004010102000a400800010084083000504d00800182000092086002309200000400608aa00460000405a81000250832888400004002404a068848246008044820ac40224888604000000800108400100412000030420040400008048a241000000881510b20c0006284e0e2280004800c30004400000240100818010b011001088204064280c0004000004882444081020102001c20610805100b600042087513946000109028020011128023088027002001005000430001004000040110a008a0801002080084004680000080060410c600880000042604090282104018908cc8a100c20030400ccd46000808000841004091200000648330048850c8620000c141000401000108804000080000100c3800000808003400400b0048064890020988980d410300001e0002001401b0c422f0400880880200102020061001026182110c00000003404000044410002c960804030410000002c02809000460080a100080506300925240800601010100012080206010041e0002220888d70840c86c0102088220000100009160a00000800544d00008100200002000140218008248000200800b0110040078011102010b00c414004819600c100a800600300201020000901800460000005629018020a1600024681200181820000290402004885001108200006801000020000400000c05000000014090608014488e010302840c11555d410223000020002084600002e2c800230a00003080282100000a1482084106086a80c820c000000474c04c10700202040a040043000000240c8010221145000000104600510604c0089008800009c000202ca30020a1140880206850089430060003492000084001299c40c2220000060801021008020802360150211000081801088884064000442002080420430004020100200000010024000020901882000640220002040080821000c024141161000040023e088060c044400008200626021040004800000e000407014060800b2084881000214000000010000092000100010000009460002400001180001740a00000800021303840000a0c330408a204000001210801400002088044000040000808906081516804425409201300080142200800000101c00081498424880000108850a4822104012804e04c00100044422084062408221110010000221200002500000600200098001100c02ac00000800003408200400048000a80c02228013000a8020901031001c401041200334080408004840000422a1460010816840086282020104834001080002c002008c569000800001004080700100274408282022044a49081001c880008000100003005400200008000088400502050150040280000410000240c002806e8000908012400309810400101080000080110840000000084012024902420934c09410228000c0012014024200a0648096100800600812041020080100a00202c054000c0000018044803000140000823000000000028300100000800800906000002882281871054481002090080028400020000ca30028000014402080280020888400822800015020b1012000000029848018100010020000100800450500002008408b70001809400022000104414640c0021008009c00011b48409aa114010008a00408029804104202300110008480a0061280420a4026000022600008010068400001040000180486084019020ac04018011098304a0010490000040000118000418a012110814200b042020c8480022110289020810022011040604202580019c00200048b80191020001040000c2604104000040281a0000810d008000024044e6242020000028405090a2100104400000090810a00400040182801101804000c44242000800084008011011800248862100000100604002000810200802188101080b000000004000600488400000082900008000c05030000200c10001001104b8800506988000040002050209080820240202008060120823d8004224085998008002024500044108040100080010004080048004012305208b040202a20100880900400021af004060000400880c849011000300800c00110570008c40088045408010000e10282086446388028000069910060028030400b088060800414000000d040c00b090003000401000c0588000420b130c400a20101b0081004022004801240400020a011aa00418400080817804102010010c0000002003444780c00041c498410231010208052107050004aa96a9099a0099406411d0a4008a4540809504c00c4800801014842120002010c454a40410c001031c812001000800837480004e0020c021b100400408a20040400004300009080000002a081400420427280900902c9000580401042002280201132844430c288c80040521080140000004000041800000100048204409040710804244640010aac107000100f680018000209001600402000000c8c061010c100000020e10040040014022202000c000840400800088000000000110800004106459002002005102080500400010020a102280092488080022002420008860003200080a0530600400248402080400800c003000100004c20401818081041500081210120082000001d00082c441804900000090a1a13000000000a284010080c18a200400202c01241000a41c00000494600000408041491820502d4480020e5290008420ce80401840000808948a2814a20202102816010000011010808000120010011104000819e090006000000999350112a0d00202c0420030000040820440000014200420080b98402000860e440041c8040010670004c04000003004400050001008820400202014426000010000802465248005a020020080000a80010a200100c3aa08820105189404202202945288052612860101004112100800000c30091002c850060890100110600051804108c234900d4040000000c80c000100230028001800000084018a8020000101001082004040810014043040036c8a242840305c4001004114018808002000400000006900702010219044424890000c40001000001d100030010004462c1416410100021000803204c800280212084a46008104094040042068042844008210524048020c00120201a2900002000251400b0091103085806a802080c04a0010020900102000b0a08a60040240102034184240000c030b4a400003540224400422003000220a1010004c104704100000000900431001400e0419000018201003012000000aa005810004144484000011a00080002928a0a100045222200a20840804090848008602c330408421481060800000010320300040200004006810480000110b90810800213000054008000080209400420088802904009002080810490968108208482044921200c1006011408810008800048008080bae0121006000200801140050910101200004100500b186001801a00201010101200000008000000000080024108000820414808102820000000600022000040410712cc80810801001b2099428000820004881486040000194a00e0042005001004082201802104040100082000404018132948c442320240001224000600d104a00a100510010900000380400880061001080000000410005800084004201000608208010810248804b13400101300500828060400060140010041000412080001806047a080240a004421100410420445601c210c0041088190304024002295d00c0020104a0422860080c40010008448008602008080000021011200e430408020020400001094480310401014011200840100000004c00318aa040082007480080c1080008100084000030011000824a9280400c10000400001000428600021c2292401220100300001404000004080048001000451080002000304040210721a18e2006802000401800613d83010182010220110008808451800008804415010400cc001004148040081024a0840009000e0000a040c0ac0106010821048460101d02000060800c000280a11220000480c40ca500d05c8040010101000a200028a004800440a4001800004002110804480000803508001621712200808e2010040208100a400804008088004d205032802000032400100d000000008008000c000220088088842429b1000010503416105c8426001b050982488000000088404403148020806261ce608608a040034c001900800908008440080002001344450489400030064004151000408005013c01000300000012000000001a1a0c08210250008001606038401013200c25620a01800012492308030008402846801092921002310012c20008105100000208421039000402a05040020081040028204028002403a00100000100200900200c642202012000041010008804000823001205c01424010004908000852000104001001100188008a4068008080002000002110002cc24a50001000843280380040006a4080104313600004880003490220108408014200080000801c4000003821000206c40106204411b48a2984ba021200a10022802860088084100001809c64000015008e80058044443082000d0401000020843002000002005002020201021008801303020402828240019000000281001000284e10200090486000116800a08400e0091160240400380320820441608001013084220384120048840222010088ae002068020088a4c02008000812400500100418088062950540260030104500c090410210484c004208400c480848830018001200200200930088040c8000004480090f000181508720210090040200027020000020000020044000101049600008498222901000942200109200202440010880044088a050000090008200138a300400032218020c4003100004410114168000809a124106100001801041001810084041400020a4866403200000a1030032100104804102000b4005084205102884c100801608118042403084c80000480400b0008041000240180c2000010020002000000000020000e0950150200002002908180d000000009401811c1020192004004011078c0080084040112100e00000883020c0244820000085402894a48000880122202000040fa0040509004544c4102000500148150008000005064023600140480a100018600020020020004888a1001000801006410004010000a0000001500090080020041120004000405040022002808040900308200020012240000000004a050038000804109804200c4000022000080112203509400600400380800000182210801000008404109508001084002980482e0000140871c82290088021440020011060000c01404204440041008601c9000500102020000c02044120c000802442480e100020080104100012040210050009a00022000000584d10000000682a2010c810010000201428008120080200080000020060090000801103100010000060032200240608200100840442a0280010000420100000102003001006200520602980040880262080010092209020001108222122608380022424021021042205002001804404012000100c00082002918200c210120000a080102012082411c6000330200812145040080001000000050d20300400b001900183040000018c5004c0100218180000042000f0e000006800100008009003804404040400132400601408880021c40c04403c30c344410100000000043135000400b00620b0220d01140e004089840e400004114004041008030104081090202c00c400100631002802001000340800032418210085000105002000b08b206a2000f8000028022800c20044220001003208240010005121038210100c040d0460c84140140c2100200802000004920804314802a20d08017000017106121400304400009000010292008006100248008a020000102004090c820000908802084118c00250068294b208280008021100000808140021221000480100884c8211430a110404002001881b88004020308222403408042180000220014109100000c48240000400222020310010100000003000104480408c5010488400100501402a4022000009202912400935202400002008400631000040018002e0401003400834000202084022008203002d42581a0089103800006240010290400c000000d06a41e0926001048211000a0088840374140002002c16104002c0009a265e108504004ce80280100109033c1008000800448840402008201040848014200110832024503488000484000000009811640180004182845011058b104002830408c3040028260009e50806004001408890000230061220e2010489a04050900281a288520c003010410a825000005003000d00120060040224800cc5300520a01059000827c03141380000690202025041004000223082204540200812122800800002018232040010e12100411200480130800218030481446081082010488040100850900001010088104004400090b02c00288200038080640900000048d22140000000200c0101001020c0440002021506020208000109822023021ac743440021051440107910120040a880000000800c0441000018300040c92000144a2660020091001a220072000007008002200181d00d004418200402046921060940030a00409010045023184020211405a1020884404208a81501c010008c090018c202240010004800804111108490400a08000c1602080042a041204213000940e0023208028218a0000000020082a580200100904460002006003c2200520110088c004081980400110011d10c86022402041001082881000438004a580500000cd80300000029002642200000008000000c524120801009001100404140000a000002001130010020048005002001000611401070000901020200040402020822a0088be002013820200006008010802010200090468225800000400020a80005600105002100039404104013292084a04a0800080282040084008240008020041143080100020801110200820c088a54208010106004a8020e610801880a01400a2400004000009108300800201100080128908080008948002258108800000201800040004092000009000a913a01202040a824e202614431c001522000020190161008800002700000880080000a400820040080241100069a10a12328464022a193022d0000404882c2184001000c41020051b04104000800264800010097400100084120400c100000e0002208080004400400e2080000400c0400081212400000204000030005081000d00402510000a20c450000a0002340140910039800400801040002016c40f0001042202000382000a00101812001024000400800044024000d0800010008810048004010085808480040200030004409040000044800000a02080812002300000000030010080941440406009100800600420042004640300021213302201491041000160011000180010830020044601000c001004002000090020f520100208418110006c6008022040203000088100208202000322a014041030a0438000200020000200000020088000008481030840800058100384100180028160260027800183040912501000002c8048000002002000081080000082001800284500040000004a00a10100004101220000c200384001300040010220068808600061a0101925c000000101c002100210100010004101202028214012009491002006680000020012068040020098082544008808020008000882042100120198442000418202d0402c0000008c8010041245004a04000209003130024462010040405042040480006045022d10000000c20340000c080340023088240080020000200222000045000c80600001104082000120c1002840028010080010008160004a01088402420080880830048088000004000011000000104d053004401090280011400433740020060e68090008018802804041100a4450134023010086181000848910600a240101020000402080006081020032490048801b21000605810100122c4000001118100002010808e4000061002e1000600d001d6018000020002812002500048001010183001806095dc00240000112800008011201e400400000001080100c006890008040044450020d2402816204180604c030048421800301a402484e0028018000000804995009410100020098000a48000101000008c002281008008000c200084a0c000220049108080442090880081040600089081100010404800016424080880500500022808028c804100118010a08404802401080c54060080404000068080008100000110203000221400008044400804011200003960010100000480420002800200808c02310a03082421000c0260460000010a1226860a00c20020a000c000418001a4090408004803262405824001c840840080400080114c142c40080018c1200214029181180400a0400209010420200a00812c22110002910000000010c01000200300541400000120280503000040081210420c128112588c404800044000800401110020402629020a004080a41a010221d00020000042038185300004064001001040a200131040400008c0050b060001060080008210040131a00500082140882104800340047020081042d0510038461c50600080800485010400111042392240181301449058100013a118c04021111021044001240b12018002000800850000302064b008048010009820a920000060c0092022030300080c2a240080080801a00310380400120020100100008110018203c002800040200800806081009882000300226306068002404000c012200809245a3004288020010a0400001086104c4011092002310404001040c0800ab20000a0d58820203820082980140c080004019c401601084030260800000002704082c00010004490a000030a30101021000081220000400102200181008004412210040800400040800100000200224000c60222a001c20104001000288000003240010040020060102119000200080c07280a81406800084c040201480008e88240012801202102f084200002020041120890060821200e10084021481000a200830118561040403002008c040004028240068480a570200040822020100008504092021c0222484042c0001002080210c00888400220800520068088500448002220088ab2a000200810142a80040040c080100468030800080010024380028000121000208c000023003048100290400108508000800031803050100000018130ca446410051014800591030416004110000010240830010040406082009004808a948011a0090a0002a004010246813420000040881804000010414400128024244001488224120880a012260c008618020ca2804401821380200010813810040048140490109c08405120001004044114000802000424484020ce004244410009820020508180c000002040400c00620280200080000010000821040000042500100c042086102002100900000a008583220800200091008000a11012020a18080c000c0006242a080090100030524042a00420800020006000310a40042004200084006000309410004080020080a820042001001018310510100051680042010009434001900c24802000004400340800420020c50886005212444004400a210484402522000100004028342110200009500a0300808400010451208800a00e1c0844800008004290680041a20890a1001010800808c40500002004200100882181140621a8200022001000130004140800200008a88800690200080c4000000107120000a00028800c8004100008100902804001900148220108100418204130a02088002000200100000220400124440840003000000000000202880002818200009204ca804100014c110440000a10420061104000004020804040a040006041011400024c8849040c042092205088008000c00c84800f00000204015040080802804000000a3010100880200008207020040107400000580290008a023100440406c0000004090288901623080022120010f81041018010000001800085c4001020001085120000910200200201809000000462262040230040801410800210641049a205002080610410c000800028ea0202000106a0808804180020108298a100000989048823000022281104000222206a20400045001000080100211004481821100200183000004a4004026030018004010644c5020104000001822801100804061084028231020600400044e1e0025089005824200500400003040b80104000d0c05d20c010015009808a140001000000822400211000a00002000d0800002803000102a2aea00204000a8014008020801a022222400010314220208810c00c40a08040000106104600801001c0108003021812411101104024381212040ad2224016008184044010419030c0200011a00000002800880c00108a003000004008001220002c0206000f100001014000040044000832206104080614202060059040095300000104280180803400001104040801000100008848101084200000080008158800000c060c2100148a0022000800000c00900000320283c210800140c020c000108140000000000001280600001b40c0084012000444914000000010028100170005380035280010084e0642011000104004a09110122280541240824618240002084018450c300220000a0900200398008242c7101b000000502a0c110888210001080cc08000140180200600020003832010920428004000043600c2001014b23700304a8a0002202c0045820020014809004080800081086048200118e208aa0000a95100000384080100a0003100000000020022020011104005003ba1c840820004114080208021520052000140148014301500801029844060300600088208a10001010082008988b006007000008e008010d01208042a4021048801200000c14b81004404080144510c0000001000048800600281800402000200104058200800041c000c0010000100018544000001080200022204440500c0210100004020b2804184848202004009840880520012808044202800a0502120790208901871050040108802042700020084a2502201011c0004044000c250002480091008c3c440441004884006861008030000211009004b81804110b00048aac0011a00308a042401802441601100830a00040030143045044024009600424010022003000002000380200609100c200c108022000200014020401080a205180400410200403000c26040a00000c10000024c303002110001c344a001058000000c000008825210210009106040000a0024048a4c109210202e0400010180148c040080002058440c033800060a1700140104100a0200c000c1040000029110a82a00024010308400410030c09008300100104002220060021084104a1108000240200005004000000400008084c80c000402a0240211000116041804008001000484240c8802410000000010b0080100009042242d4001482780c00090404088000042002408098428400680410844140600008020c384000a208804b080010e0ce0806001004008aa0c0020082081222b1801420804005314008101022412230160c0000a08019100002104003100084420021000000080000a8486c82110003040012240294008800c4030a5050000401810101800ca066240800103108092821a0082c006420082060e0002809d80808008010240210a6162158004603d024010000000201000500182408004c030008368206880814000120102100000a00a008808008001000820100420080b8000812508200000082440828020002000405000000000401081086180a003020d102180001040080200108010000844802000000000020100211900804c2050900008040289111100108050a1c008001000902402005402000200020000490021000084022880410002013200000c144806400108000000c040040208220020000000045206014002200100022024008002032220200006000060187000104800206000224004104100180007001302805c004001806500000184246108804000400030010c28c004030a8814000000810024002020542088004800083100060207404200140028460000d0240408804416c4000102000808200449002004208c6c0401c000000a2280148420042031004801840810c00a7a6e2000124802508010110a720a84017800020000005424112180c08060c1002640220030e00010004800106000044401000000045118081102180c2000830049004102401420a000830640012832a80408020018008024042000841d10280800302410040a211980044102232880040070610901490c06086000c000c0040012080118820092201208082414101050000400044801018440224c028208804002800420880010000a44080280d0002880584100420020800060000120100202400801d004800010002428a0a000010100100400200041500440800291000c20d020110040002000100804444094090405423000003280205000400211200a140020218800169000000180200001000200901042251000255000000018899814002080280200010000321420543000040a18c11400c008000014900561040000004001e0032001085207318008d00601808d1404062410100a00808c1020001026220800542800c040800013000d24800041201204022024502084022600885001860046102398448800008c0801648700010a300a8084042804034120410610080000833020022000040140a81401c0000220084800e0220009014c64048974180882207000200608001500000158a9008013011093006002200024a10404280d008600c00020800000208184500026020222000000a0620600802442085800000248c012c000804959424003600010062824001811080000419020022000087026100804a06100158014044030102448000400082000560180000106005008240020080004000c000000038102000090880020201820002024210100480408e210500000006200103084006202310000081200050026880a0e4124080830004002001000800009084000402044041080131404096102008c0021181000000404210f2000408620400480a100024900aa00089944330801014204005781280440801078114028344400010098060820200004800000100000c040ca0715140088c0004001288126400210040c860044021001000c3201000020100000e100200980008020010000084a0049008ea48000d12500002040244012840400600000410042003302404800008a2001a8c80202a049321108d302801200812448104608080008032000200004806902001000004800002180120000a80208080b2200888008200000352cc1001000000808200d020208040000c030908900c840208c00010802000100002000a00001000040062001000244004000009182000401000004130000010c080c002042001000a00a0002002420c0006014008868a0200000009c802000044004000101021020000a440006381144044040000000262002039402004000201039248c00000a4800800801009248402000001208208402000001013043006c04011001400c41008102489414300a1400ca024000000004080012222800080030c0a03009005200390000c0240a8100001040000040011005020000014404206100180140800d09c4402000100001109208c20e3011100808000092101a00480080244c324002202500006000c40412081000c0064420040000100450000433064000802001082010084c5005010008009008520140401005040000110210a08004008e1c0406c40004001044000c00000e2004400000008008c016400238001c00001a02300202240304004008640c200938000c468c000a484000201101888405000022101048030481010001280400000080804c61030122801240220048000600080828000502840300048000000040013144810c408212004a088103200450e200a8000980c802220508302040008200000e14800841000940f041048000182860180110104c10004120108008000000c01200820c00800000220120130050048c4000360e080290040000ba02002001002400c8100016000840800c2204818000a4e003a010400002804504004300e04b20100040444084010080ae000000d00880000000c000446c8900808004980a00000110800000842940008280212410120800220c021c010c208018200080002802406800e0018a200010e4400000102204071822800000022000010110000040000000040d02501220110101000021054800804220100004e01c402c00008164222408112100460120000001807102100940800001401840cc4004104604084126042039c0482608008080000000200001186100028000828116121005104000140420000a000108100400044080d4026290080400001003200a80b00300000082820000000ca892040b2000c2800200281901188000300091203001001491208004410001020020840200000040c004860100410000812680e20449083708428880231009044900004000800480a0045000082031040a210018210c0680a9342011840000200084a008002688700348012890310500098032004554062015c000011441041803816200004b681002014600620000050041006880020a3a02943068000048050001014486421a04800314886618000800044800082000a408262224810000d68c199000800000841044012010300018401004022100020020000420400000cc004390442204010480080020880245280000066000000811005d28100504201411202007128054280049200008012101009a8430800a4104c840003000304081e046020208010c01020140180030121104440c003414008210004c198028005002000401008442820128008050000068007048022094011004001206a04100c4104012102210180c000010000600010008000ac2082200180408000402001040000000204000000d8800041101804e1103820002400064050000000080b040000744260600802040080820010d0808100340000410820240004008000008506640440c272223008002222450000c402808801018036442000d0f000080100600a08420404081080001000004020044244c840010da06220004801442800408010884c00020443000804290508a0000800080200100090020210408090a200421000000081410000c204200081110000812000140080046211010030000002003008202400640aa41a0040c20141a0c44002360040b00800020431000800c00802212800400220419000080421120004810004280719c0041a0530000020060340200e901c0458200321010202002002000d002000090000a015020018008000c0120008800000800433090800220c60040cc0c40020220008022504091902400001040180011200208408004800002000882404800020a24011020006001014000801072820004406040000488200090010010000013080980142c0501001000a00409002600411020619080080000152032005841c420806443000121c100080000a20600d1034424424110618040000000011060000800a009290041280390009c39c00830400411820248082000442040000320000444000856400823a0400190c0900004108a4820020892081404080101220006028f031000d0002202891830804a0504908020281084102000312201392190928300040c6004002000839002840e8004818c200200108018000c060511201841600004a50342200c410018c0ac01d410400804480142050010810000100100901c08800041000c5b20100000004486241710a109024800000000201041010000410002031120040044030c044308004980018000000003400082000180502053040000002006080085200010728401050a2202808c004021200801442000048980000000000100c1f028004040000122c004000020000402401080100000001080a81a00210048000444082040810c004008090b9085802000008101048000441400100020100118008000c00020200000310a40000a080400e08a10800020102010880b100000120030031401010014005240000000088018040020000800412000a000008e14030240012001400010000000906020024020000005104048408080042c1020400090600804c42404800082b830000080180704302000000203000001480580144a0813ad8604d8c71140000040404910011203001689044080040200000010262822004802046008400200e809410084800000203c280ac0840e606000080908004008920540402010208000c201822001021c480041a00000020100118818a30081200008a10000022149002024840000020c004009000044c002810108c000c0104081ad259228010001205041c20292308e0814404001010c0000102010008200000020010d404000001002c004004104008200000e1120090068180915b0084480120080000804000801001022400201300c08820120222247002032140110810668008008020000032204000004e20000900c00010102780020140a034024020600102003108982200850808412840040044180084200000020228a41c51098408201000240c506080020014040465046000014022004150a00c00780008180401800201424024400440041000500a080200000a000112400880e4481062100040001004002004200b801440000800021a01521000142004122200820000810050a04a804040201001c0c414234400010102001000006a0222020000456320000001000000400801020580b84a08212801000c8005800030000308010440101000008420c284000050008002c08810c226c4800000050060032880012106012418000180820111a80000040100a0040e00002860110400104000000080110001400181208000d000100300030a2180100800800800040810040208000a160400250418888225000081001062200000010a041028308000c44530000300410c0004503080290a8804e0480002130004210040a0444010004828084542900020430024480004a2402260d84400028080203902005892214008004000c10ab8042400008012011c41049600100704100100510a000600410210022088040083000110408e0000506040000010018410104801106080088a00412490cc100000300000020430614830254122002418604002200848014100200021080080415081180804ea2308900000c01000030006024104004028044a104410000200400c0300044810222422902000a082003018420220a0040a000241060300160408300114c1180000300db004ce00000201140802110710220802021323100080010204010520040400888a00000a043310101008201040001008009000000088c10008400041082001222008128140a220000228600110c15480884402282800981c081411000200248041d9650c00000003920044084200020a404280618420040824084010086a000410051001248a0260a821009204510100cd80041301058020800000002008068009001d0940208066082040001400c001910040832084600020130050020000a448c100000001000020a4100005c04200000e00086340448408008c000200000410800003000000500c22430801804005180484020207118000444100000000480040100200019648180240410000d20011404020124040084000400010311a08082003848002080021102010420001010010061048010100948c401c300011081800840042006d06040000210c2044002e012006800b1281b002c078000060a0208040000004014808000003240008c9360001900040c0000080d41c0012011400820900a401200000002002100910090024440c1801002088200804020020004020108005621008ac840202030003402411a3100200412811040144104822090900c002104805200c182832010000000640110c3f2040c00010000000400a08402888014100100020000d501010821c0309133000014021001800200100262158c0041001821010002000a6002104084240002209110000a01070120080004200806c010020000828c2002020210102810000740002000802218800041014028008094a04018210080048401800040080840e0000004c0440c0000004204024519000860080c001802a050040ec0081080480000280000050064000a0020d300000511900440105000130214020000a2

def H1 : Prop := ∀ (lo hi : List ℕ), lo = [69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] → hi = [757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028] →
  ∀ i<131072, leftMask.testBit i =
  ((let step := fun (w : ℕ) (rows : List ℕ) => (List.range 7).map fun r =>
      @Nat.casesOn (fun _ => ℕ) r (rows[0]?.getD 0) (fun j =>
        let x := rows[j]?.getD 0
        let y := rows[j+1]?.getD 0
        if w ≤ 755499007 then y ||| ((if x.log2 ≤ 755499007-w then x else x % (1 <<< (755499007-w+1))) <<< w) else y)
    let x := ((lo : List ℕ).foldr step [1])[3]?.getD 0
    let part := (((x >>> 0) &&& (2^(48930558-0)-1)) <<< 0)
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
    let part := (((x >>> 48930558) &&& (2^(97860926-48930558)-1)) <<< 48930558)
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
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro left right lo hi lowFixed highFixed i inside
  change oldMask.testBit i =
      ((let step := fun (w : ℕ) (rows : List ℕ) => (List.range 7).map fun r =>
      @Nat.casesOn (fun _ => ℕ) r (rows[0]?.getD 0) (fun j =>
        let x := rows[j]?.getD 0
        let y := rows[j+1]?.getD 0
        if w ≤ 755499007 then y ||| ((if x.log2 ≤ 755499007-w then x else x % (1 <<< (755499007-w+1))) <<< w) else y)
    let x := ((lo : List ℕ).foldr step [1])[3]?.getD 0
    let part := (((x >>> 0) &&& (2^(97860926-0)-1)) <<< 0)
    let seed := (List.range 7).map (fun j => if j = 3 then part else 0)
    ((hi : List ℕ).foldr step seed)[6]?.getD 0).testBit (755105792+i))
  have l := left lo hi lowFixed highFixed i inside
  have r := right lo hi lowFixed highFixed i inside
  rw [←intervalCanonical 0 48930558 755499007 3 lo hi (755105792+i)] at l
  rw [←intervalCanonical 48930558 97860926 755499007 3 lo hi (755105792+i)] at r
  rw [cover,Nat.testBit_lor,l,r,←R87SeedPartition.intervalBranchJoin 0 48930558 97860926
      755499007 3 lo hi (755105792+i) (by omega) (by omega) (by omega),
      intervalCanonical]

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
