import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
private def oldMask : ℕ := 0xed2e7a3e237208cfc1516c8438fa5af0521cb2a0ed23c4d294204b0de898b029917f52f14c1abbc2526978163865934910250bcd96cc2a66eeb8a7911b2a1907b4459f4b0334f301a110d30029f923cade702c1065d905511e14a55b6444b74d20928f8e29fc7a101d1440ebc08f0d99ed592f2ae6f8653c4342b5590407c22c592def854dadf323cae97e686c0d914f7c6e34159a65cb96e31937a29a27e2703ab980d07de1330334e5894c24236d4cde0eea1b0838d218652ba3bd1fee024331c397a8d7f253a9348e0766ee7244d1d002fbc268c934744a00e1a03d14a46bbfb492cb42bba721c194b80634078fb33dce2ccfb60b69c501e243b99b09de48fb621ac4cd2067f6a03889d106d3f06878d1874dd3c97912fde71e538be8cf3e6403319f38c74c885269d747c96031a81b2c1abedee2e3d0190e2821221c8cd845a12c4f930fa814a4519a0edb6a4908114e0614c213683900925f7e8e730cc8c76a6f007605a24f2e7e20980e8521ebf69744f21b00fc73cc4dc2430b70199a2b94417e0d006fca6f3669b20c1346d232914c9be0dc9bf6e8d6ee5eb26a25a6b48826d176773b94460bd4079cf4be6014d0898c968696609a77d82ef421524d07da52e7b003b16997009a081b64d8c74233b050d844a0376c1d99cc4c422aa40644126ef10d39a17ce562ba82fea412f8feaf03c438c5fc592a504ff26d4131eb44ca851164cdd04bc19d74e8c2c9e33e416313d0968aed6db1c2ba434fa5f04029d592f26df1b10ac32ee3f769ee896f45b66fb38495a6ca7d99795282fd867ca8cf7920acef9fbbda82e61be0c90592c4c2f51decfc87c372ac29b31f44f8be8d72e788b55a29a57cb152c2d576f8a8237316a6190ad6b5cd0c27367b86814b9f295d1aa0885147bdfda6ba222881b96cbbd4b639b041216abbac8899f9ca432e0319dced2ceced7010493e2c7dd8118f01eb83f9970bc25b6a1672f26ff6c7815a940c9ca6c31196d0bd04591e1f3140acb6fd261fe147c0cd5b49b40f7445c2767b11fbc08da9b81e44dd2184ab3252f886500370699bfeccb0e4904157cf2669b18f01f63e6966388b12673833011171884f847733d01d8a6406b9741e78349ab4e7525c0098b022bc2d8e31641cf46a9dc3ae83ecdbd137ca95ba5727c7cae9040125f0a38c019742f92c6c8a8b7505db583426e82d33d8c276ab206ffad92380468631dfdfcb05585484a0686ab3153e09847e27844a7b9e63a1bc5f88a1ce2c0b2683a1da6653f0dddcdf42a44a3077b0795873b99b30c98a043573a195e906697a84cf108a85b3941154959208c2194056e06e4da062128054e1a253a876e648b7e01a46fcb3c0210f40513f39039ef5761745947249b9cca26049693114d8bc282616c8b412c715482973c875a2297338a4341495006e18c62c491845fab714e304c6c32de34c40a8602015c26ed3c63d61da7a840465b8468cbd26d1aa1c7eae88954d6506bca93563993f7515f150a192cd86ee940710321d2dc0331199c921f9159be2d1cafe56f1107388b06d55619e3062dd8934c9e07b842ea60812c89c1e0df3186d39272428a5158e25dfd0774831ff0587180153c4dd27cc3686d6dfd03077c90b6080171270db72c1e0ca1eb87e19e36ce79e99863a408d00ebb86d0f654011cbe4490fd8f64abf00a002c92b8b5bb494480c7152f8c60ec1ff39884b266f777a0c84b2c18229039990d7702889e0416205816eaed78f40c368e20378e3062e3624439e848c017b4edb55c31d248490fd94739c55db8058c35460187b84a30dba4322dff8a7f72c0bc8dcb674278460a5b38e486608340aee084e018904cc2955dd7dda887de2359b089d20258f9a4987fda3b532ed907d820c30fb26b29920cae324f824cca4e1cc79045e0a868a31397c95a55c17432178d6c8936abb2978b7b257833c6f9d67f375f218918e9374b9a88f9ff670d893621097e0570365f65b4083798b4ff596107110164fa9f70ecb0649ed3ed1d213c092014930e099660c10663cb196eb93bcc7b09d1d984207c2170085a35d96a8962244b2c618d79cc04579333131c3346bd3e591bcd5c95d0395b6c81ce65b23049b1cae77b2608110f64ee3fd133244c77a751533c89ce5cd1f41da34442b0749d976948e31c232079c94c7e5a83ec00247c3273b8d38a99c4118930449214663352996a4ec1618018ee68413431d02cd9d6d0d718ec82a66120075c2ad85d98348fb04988355b1a01a4932433610dd8ba644f73649435cf0e364e5946dbfe27698079528c2acead00084e24b9e6729868a2f11e2d29e602915623e1db799a34a179dd8f93ce9240be4ac07a4240170048059c2c8777d538530d0696a5166c86e3b8256249d8f0ca7a03e9a15b3c32327b4d7cb0dda2307ca114603cb9ffd91fef4f575bab4a05e032fa322b0c236a91271eb9465c6f3633839cd7e342d1804dc0d011613517833071012b80fcfe4b92a01932d425e8e4ab2c9d825905c4fac7a97f01509df584f2ec66601545903ea903f5a95106cb3572337a6c61b4354ad424ca72676043499486983c5de05944fe6008daad4c48d6edc3356a5616f2767b45d876cb155889ca4627ba6fd0adcd26dc6e33b49cb2d937e9ae59d336173209ba28e5ee75ab5e4ad00521f1437cdf8ecd16619c167f4923031096c892eae101f0837128d411a91ab7ece3c3ed99acae46c132ffb35586dc5637750170ce6d10af9cae8dfd92f23234640e473cfa44768613a76929b7616f50ae1932269d2e3557bcd1d2b4da8003a81e4ced5b20190b9c165f5d1f4127a81047db46e93d66616dc29bb2167f3135ab2ecea5653419848b92ec409b3981fd157016411c241427b2f37a10cb86fda701c6eb26c7872b5f018d0b267083dc3eef90912b4be337c500ed8785629871b7d2d28c38bafdd99ae41553ee9142c249a0ed427521840c4c1ace20d95c1d63224510085fbc80322aa188d5042a661986e8018407fd1a00d27ee02113d7744468f61ab2ac0d0e743389ea45b4da9a913a13176bf314571c5549c6787b13468813462d0a94eb263c083777cd3546a003d5c58f104538002ffda3f4b12c73ac8162a623ecf198ecf0e0b0d7a04a16110b3cf1fcfa443b66bcb15e3dd622011a9f0c0ab3a3c3c8dfe2ce750b5bc395ed06564b9a852d701d248a9c1a4e723f9869984e493dfd65515c3d65fd91106d966e72aeb9cb93a6f7bd8b98f18627577d0d645d8b6284046e5d233e3072aa43182a566c8389b150b2df96a9c578a4d8e3065c1d56c1465181880ed9a2795213bf31fc23905005ac37c1329e01590ae8295193147a413c73f5a27797ff8e51d1191547736f58a85c8e9f6edd186f9c330cb42bbe99826c934e30082085047433ab76e5b7d7e3064188b652e571b3b5e64db3ca3ec6ecd67e21c59efdda368f50f3555926c8e7eb2ca704d37531ed01adf9636d15cf8d920c9ba001e7b058c370cb68efc424b23ae0cc1c44e423ba463d5bb492620c6c9448e11ec12cebcb27338425c4dbce08be4f0d73c021a698078d5835650787688e606cd1f5a595869143796171498cf86210ab009866f653a518be2e6a44200d8c4b0ea0265bf6c57b4526ea3082b066c528c69af0a9d02635f2efb487484f8bfd1523f18eb4ab087a0c818a0c002e101712d4b18c8c4f8a1813d003d0a3837ad89ad0e65b63d03884a27e2bad8c8ac50c03923c5015254d3ca995cf44fc88788a2803c2ece216cc8bbca487c30cb6c838712820bec296b0e49c1ebcdcb21cf53689501c418a3e87b24a457343c8975b93e340d11728782cc0912b9eccea5a22bd80843f9d3c79f038052c6b605451f605bacb12311001f14563979a2417442792214c92a3fc9f705fe21064de2e88bc44f08e997326c7c1a6c03b222be9443d3166c92d4dc12f25c29f53857f49eaa6c835c41831501bf8959160299b284100c7af52ac176b17d31642462f85ae225988c39749c2f4d388e9bc5f4124ff9ac48932360ff2c968bd3a501b8bd8f2307e4dd1196a7e31ec3bee8eafc038c82a5474dcaeaad30c2a4f7047c130ae41065bd19b66d23db21abe611ac22c9b760d944888e426c3380f5f317b085302b2667a3626cc0e600616a09901483e5226733259d2df60e93ac584b50da69b44d1e487d318b641829cc66434a7138dcfb19b8f28d66cf6306b8f64c69cee5579dd95cfa19289788aabf213508594ec0ca27c919cac208e41fbac2bce26e29b4151e80e3aa70029df85222cfa1caccaea74ae191812a24ebd930b9054930430b93a019a0a861907093f269ec438a51744fe122711f8fc81a834ca93c9cb8cf51923e8bece5811575308fc0e406695b1d903b4e7b1b3b2fc0a592728381cc48f7a2db367741e55625312fce24231653c09df8792370f943e8b02770cad4cfeacf9802ac8b9706f27e4bf138e24a2def70079f62632bf23b4a74d2932ef386fcc6d0f4cfb3ed301426c9bfe9d33421e573f13f9ac721202c0ba61e40b5997a8190d45dd16748b62cebc04edaf809a63b951346ec27644a15ec1597f493309a879ff20a605fa86dc2ea40bc100fbd44a2db05981f336432b2b412c8c1f57e93a099a92e207a36c10c268f0ac095a78708bff95e04385ba277d0bc8c70c692578795147de6a6a84935d1b436083347318e0273d835cf2ae162695f18664ee2229242fd41534832aea0f705c132921cada24d63493b04c1c610ae113c9c24335b63c75d152d134101f61546857c88990e0cbc285522c2d1a3eb49b43b5e20d71221e020c80a078b818e51897eae6f94aca037b511e19b740e6d753aa834d15e6aa6303c98a2ace90a8ef25e05df326f9d40c41bdc5ae3f41da3ad334279aa786835d401b79ec42e162065bd9122668b92e31ff447aa218388609cb4eab3d4048aef45f5f88098079a390870606a2a06681f87366ad04f19805e13caa3737c31a775fa708ea858a9282308c3c41da69759d954c354ad753e8c3a70c5b2868f004fe0760af71145c967301287a4458e5950106986a90c60f1e024cdecd119e30d3eeb03086603c026c147ace238325f870637cbfdcc205c66f81b9f444784598430fde0825958006ccb067928813c788e5967258103927ac23d8f3014cc185fa79b24e86e514711521dfa0c67c6f2374924237d1945b869c8b363f41118ecb369c6510f00bbc6d8bb4868c6297384da9bfbba93524bb0c9541bbf236e5d23ee726b2a40d4e822f6d9480210c0c1489d1618842627388ecd226329624ef7d466c33a018e75cc76b6c01a7adc63c431123881c16203ccb301b05651461dd33da26e3cee14e1bfa481d94b9475ff01e780b38074c2666cb75cce3a4b1900fe9ce35f99260fb22ceb8812c04bee9939e03c61d8f8c237608973d15c77997f9f870031dfa794965dc03e4c9b5dc3dd5588170ef3eeb859d0cc974c148c302612c5841e2c503222b08dd3aa1610ae68ca38700a23122ce74633805d9da811e66b1b3c41c0282ec899829f65c33204104f764dbbd16c23048da356890635826a3511b18ccc464c9418191ba4e137ecc268ed0671d291f81490ee5933f823be74b738839a5126641b4793272c82ac371301ccc4a7bb448f85e841a22b1830aed28e7653fb5e9461c32a7bb02484293721d73e180e89f510201f2e669c65ca13e02e533eeb908d82221f8939c68c65a05192d47b01fbc01819004dcdc4321fb0ddd7621540b13822254d07388e9ab9c992bd98a58cb5057a1338fc0daa410f7299524613722ebb6b4c4634033bc65b86e6081f66dd12df1130a09f9cd6a1b2cd599ad6a42902b6c5a34eb4325a79a963d52b7ca71dc2087f32c1fed4aee97b877adf2062c6334414b69192565c073c8c3fa2e796b24d30f7a529b309e00da78dab9842fcff47b4912fa88f08dd0d2553bc7903f87e29661e74285bb64cd0aa322819d97004d2104dbd614c8a9e017515dfeb165c9ba0f1d36e5521084e3b8d99b640f914c5ab7b8b2760c883e4cbc3301bc1fdd31cd4ce14e932d69bc34ac15086f18450dec073853347be6ede08cfbc4cb48372765510ee9374030f670e5864762b9a910d818b10c5d00048021096818c49f64c8285140d9a6fd3370436f91c5a3f1d2a0a380ce0a11f1d84114112e49d31d166130632418ac18803a6e89ca829c9308f31292f5c116d9f2862aa6ac831328f02631127078176555abe01a40c665d137f3399702d9a1ae19e8faa8b7fb18b90cce83bb69d84ee0e1760e11aecc843c426b89c634f4cb100d82640a761aa82a8c211cc3061084d6266c83c0bb522c5d8348b956a8ce04648abea65877f17715ada10c363018f32ce91688001c1185d1c7f6f87e2950e19916c3998c30c1052cdd2e830c18920220bba6cf10730a44941e03cb75abed837e3afa012da836db2c2eb28bee4aae7079e7d84f04b4537d898a530232d893d4450af60825ad81544fc85d7cdf261f03036ed843f2b639e3ca149291a738d3ce8b7d0ea15265c0245b8b19ce9051c83ce91893c62f8111830c75a221555c25c4114d387b331021ced07e22822ac450285123fb09b06c1785b94153a0097e5f52f5fe399079f70c536f80522960cb74e576a2ff36e63c813c21a7f88eb85b9b56859c66cf74c18a7b88720624b6ac601fa4a7122c0ac2d415bacca982587960507736e43cea702b9f2c6501f48e7af630e49231b3400a486e271de5cc7aca65a090cb990cc760111df1e4dbe7601b4a5e732e7138e4cd893404264eb1522cb7e6599b54c263345c176442569b598398498c19a764451dd2cc91801122078d0744239680923060e7345a1c64d202447c8100910751c310d90b6183a41619e0054c51d3f54c4ce8077463919a59696593ae20f726bf7ab95ca10d4662043233dba686fdd62cf2061a2edd1d29a19106709bd37c50f3469b885ca04e1b0f82af96e40282aa30f330ee549006808b95d3673b20d985263109ae14cc64eb65b88ce94605a5d87a0802d1c9588739ddf242143b4902f88c216171a3e4c2ee627139e593f741b2948426445fe35d7104451252949bf6f4b6294511db784c665120813e0cc63e36650a38c8efca39a67f2cf1693b2d54c48cc4803b80114511eb4f118289c436900bccc96c4a6603a9995a4812370113f09d90fd4d6d6b0c5ac7092ad5d31c1ad616f1316ecc65b11031dc05e345b4e67ce7a043d7ec1dd14beca6a1c811f8be0660815e5a4720e23eb99b23c8055fcf099f6aa50f6560106df06b6e6b12f87b34c74763cf1feac6d830d7754018d63b22fd5f0267629b030aa4dadc1058704f990e80b4af38c800f6d4fd9f38cc8e234d493c41935f3502bc42be660f7814b8d3f51997c73d6275c70b7dd39cd895e24df11e9de174fa6271c6a1508624f0175cd906021117945a46b0cd257dc8e395a05219908c783c420293a1e006e99a58610b2698331470035c621636d11c459a1c17fdae1617b650848b958d3c830771022d08e602a8895abbc7d8ab277343e2449b328bbce5884915537be5f13570011d701933cd1dc55413c696b3b811d7ebe77444263cc751e35c2181b84c52590e697601a93eb31413309ff63c5f3b171491f50392dca28e68714749a091f08e46a0261fd908d51366cf128d56fb269b2664781f310025862860655c0d3813d25933c4f99cd8d2ccb10e29ee01ee87f34ad8d40c93b2a0b7096b49b2fb17c0cd3d4224e38459e34ec6b29b32a40ed5b7ef24ecb1bc02dd2a25d4a9eb9713d8303b9c13fd7f94aa73f5b4fb12d982feacb1facbdee5803205592d1c8978c2133965146e4071ad2cfaefa9761707986582f3c049ee0324673122af8da680fe107c1fa4fd15c1052f021f62c6a927fc882e23f0a9c59c2ec2250b343bc8eb77656d8429c4b32cf9388d513625aebf197f8c03153389cc83b9e710d24c09276a570131cc32488ae78e5ea06ce4e30173881876b0a318020cf67414e249583cca12488b0b0aa26601c158da80739518472ef205fb463b0790e7e9e2e0964425246e1926617141289fdcb9cff22c7fe348a107b6073fa06e3ec3174fb3c37cd8eb8b3220ec517a50a565f284f1e37a6ae0114c08070227ee851ea3c77148e83cc4790e1c93cf1d06b587a1bc836a435340c85a21c0f82c10f99c9b025632310ada254c3be6390d6c2fea3cdafcccafe3de8733a8d8218b6628f4858eb2d04dbf0cda6294b189829be8b42df28c69c086c35871845fd25fd2cb992e50a3032946f0738653372140bce68d212f9717cc604e92915d8a9426077f21b949ad2abcc1c6aad252a50bf278eedde6a78a3e149446472920d09d53cd0eb2387888676c68036589d76c94b8329f61d67be491f0ae48a6b0883e2cd6a9f2aeeb0cd9f20eb4241f95f9a4e329df57631924252a490c68cef9729f1139b3cd23439915c7a06b2c4b6619020512b929c944429f3a0cfec6500b674de9ae9566621a11f95ce690976db119d6dd65072bba18c73293342270c642402702089fc6499371da2cc90ec77b16c43d51585126ba7d813cd724f19286ca7c73c4f2482a6e4734fa5c7f528595a26d200e812248834b08d4325cc3bece6c5843adea9ba1e479b331793c7acd80680bf2c748d06cb3ad62a6536b0c3cd91de3ac374019dad9edc07861f4baa3cce2c1135c900e2c264ca06dd2c246b2b68ce63dc61b99c82d77e837abba16a1c1c7518bdf5fa4f021732e88a247519f86fdce68ec7f619e2c5358353ff027d5a6b55bac8d0b14928b004b99a4c13802758227f4ea4b861a24de31ddb640e34387ecc36e1ba86d9219aa1801a992c73b748739f858f10651c144c9d3a09ba87881c3262cab8eb3434c8106dddc08404c23cd48e5ce2774777470a426d71336b9d5998e5166a13b18e3c75e9d82e3dfea53fc3b9dbcc72a7eccd9473f676b56872b856f6e0951e78b811ef51c8530ce671720e91cb5c800c49038b05917fe1b7880c067ce8a329a9aaf88de2675c76ce1655748e72c1dd28f250898d05e9da54a00004fae7cf679118cf505447324b1029cf10860331ddb34c4aa13cdca9e8177fcd88cb8e0e525c312a12a8fc76b33626b0b68cb197a8e2a5e1b60d852f41e875719a26c076d878b24369a6e057b2d18d28ca52220b30dd5aea1c4ab66ce866ea9b6bc76ac61229e4ba5b448265788b288d4e61ee1fe63cf007c16649f44a4ea72c3a4b60cd9261961428457a4c915bdad13e5f97b4e112cf8f40fbc9864563e21ff738d0c8256c23ebec0a749973b279b66cf034b46282c6a95c10a5721893e4b9077d493dd5173bd75abadce27507b1bb6c10a6016ff15cc8c413d6843c49dc67351ebb74db806a8ba08d98408ca26f1df28cf3e7418d9fafb8754f7b83addb23a44030a3bb49c6a96111b05320bc2b129c04963fb0f649f27541a72a4932c4e5a0e53b67e7ee21d1e11e0fc4dea63627bd90eedf2aad501f68ff7fd3ff0f081bf34d39cefa114cdab62b5b8ab886f0a3e6f8abc76e99978b100e800c92a71b8ccb1a66542dbdc886043485671e22e5897a44ebaeac22e604bf0add6e49fb0d4cf93ed43a648e40c6bac227b9d7508c2e4460b94df90618f69bb2fbead1b2dbfdc4434f740925a0cd396017b0a80b9a6cc356259e7d603f5e3a39059d32c37785fa458845abe1d8d0e60013221930cf16c470cb30dfd6750df665b8fb17cc3220418e9a56784184e0d3866e84920859d164545471c1af2111728b39244ca682f04794581a63e3340119b2c790678f65ae25f38f39928dfe5667e34bd905ca9870e456c6d84ba2750badcb1caf80b63bdd680e89363987dc005b04319b5dc684201471b19ba264a22480edd48d0374db115c1b23e419a764e8440e6198e47e90e71a220347aa15e784a166abc23222b27804b8c8c1379e2d16ae49d1aa361489e3446a19360142ada661264130dda670499538c77816519b9f0be21ed5ea0c9364684e75f57dac8d1e8439111d0b3f00305c6ecaf9db2df08c0e9c5997a8f987196610f18efaa6e4e03b09471cb7498392c08a8842bf64c435a09937ce03177ad9028917a63fa919cd9b6adf7886e4e62491b261e0a71314615a56a06d398b8b06542b652da304f899b2bb94a694b84c95c65fd51f59eb04c9b077c8e1c5ab79c04d16585766df8e1e722bde4fd3ae49c0c265b114d08148200fe08c1c8431f11213c55e736b6b3e82917ee3065e13b864d0be0d31bb7643fa316cacd9d55d523a030e90679387250bc25fc132019f761d641399f3feba68eb20e58e9b028ada773c03ebb5c03499e7d4f31e15da366fcb1dad1b87d46210bca3511963c9a1d43b1611493369840002efcf5e5f4440110ce2822bdb6b8bb935430ba938c9222ce2276184769ab8270bf05e1b035658ebfd3350d3e332d293544c22f0190e0a79f3ba5038e40207559fffd8ef22012c9a0b3486eb9a651246d37c010e094d8e24a60455b5c3745643600d2f4ed075af2996008a6795f319604c40b0b325eb00e6419562690c6c6fb047cf3d87bcf332724b4ac18f07ab15f72fe9e8a1ebb3678b20d6935cb8b358eee335db9385d6f323685fcc13e662ce3a359b29eb0250c08a48a72c6271ef0ce20109d2be51987851a8f5acc44e1a138458bd3b2b46d4116d7d2af55441bccc146ccdb25a9855efbd2549bfaa44be64eb7234d6269c5b269ba8af4ac005d87ced91b62aeb921a9d243d0e50c88c55fc37ec39fd5c2de220cf1c6935343f687f1e4fbc323f699aa714b6557f5f21da3cb1a8859e4be169e5b233c28dc8a2a913b9348266684ba201f22673e859eccaf8f33777fd29cf06d205492358c2cf94bb9b49accae0b10c5095c655da3d93b7830951bd86ccacb6fe2575166bb96b774bc186208a82eb799fa1b86348621d19d896bf537bc7a3a546c24d9d3806cfeea562034a9cc4484d8a8c79c532abb4b3204eec98f605640f3344325bb1a8427c5bf3789b0c4a4ebff1bd07d976c65f57c9d9924945f1e19b18ce5f586be55c8f3ad7e03e18963cc0b149913c42c933a33a31a71417c5f31ed5d468642066f6bb47f30540d25e38e2dc61913dd938693d198449b46536ae70338a2d8d6cefbc86ee2107ccf661980c67b389d415234a91e13ee58e1992ba75e8cdb62c73361de199c38b328a980bfa7a10d4182fe286372f1796990e7427d0d2110065c326795c69e01dcac5ba66f3852ff53611d126ef9771bdb73258677f9046cf90d7f3866a49f0e26c036c4c9886540398d30672eeb24988680586e67a2ad419321b2b1e0d5d1c486d2c6c1b678f43e99367b3b390a56326bbf2261e303295f0efa30707413e93903411a67a985b405d3454da8b5862c0332b52efe2662d7e3ec4056442a7763b153a10dfe7d968c44e6907212cf8e78a1b1519d7f4468000594749b059644d180d5b0a86112ff79c64629a296470f64aba6cfbb7d0c43ccb0239049645433d4ac9fd00d03acc3ab2351ae1be13654c704586601618f17f930623d77a66baa35a3aad50a7c6716dac5df2e5a27bd528f48462ebbae33986ee7548bd3f8a608b180ef9337e99661057a6126b47c98772589ffe0d21238cdd2cf17413f8dfe5da23e198310c2f1618f79ce5d4fac73ce0aedecdd0a0ddd4dec88f14faad18c2446bad5ce81d22cf13cc12edf49abb6ac14042d16c4f6076cb1a060b02ac328584cb1a54de94ce665011cc7479364eb888c9f40c69aa60c93e279ad18d00534de7042882aff98889dd2f79cfc18df9a376d10c0dc10e0908e3a14d3f4bf429484420fe43408384e2ef1b651ae504132e9a642922c7c0017283ec49c96a33da7050b34b68456a1e4d4ed19155d792c194b56c5b0f2f8d6666727e84c12d6e9856b0bbaefd6218f3a0faef4640cbb0685b692350803cdbe731e2730c33900f17f0980430e25313578bc30680f33c0139f44c12568b0954a04b341f8ab984964d9d1fc0b077f7d377374d8f25d2022312c9c2e15ab3252c8d479a18185adc4a8c1620390887360f2c52ad1126fc93200fc73947116c08b2f485f74e4a709dd2cdacee7e3b16677491b48b2f752ee28c2b0f88547ce2ec01c03c2c992eb7cd80ccf87565e12c444413249830cb2a0a02e02e18eef000602f800c86f03f58950c9838143713a491e09a0fa01506e8ce7b261a7ab012cf30951654fc27ce3995dcf6947c1a29f3c6ce02a3248a310b7af2091fc8035681fa9a91950f0424346c36c1c76742f2a18c41aa63c587b143051510b682b8e499a106b3b28dd32c28442a6cb4629c37c67892be40727f83205a84370f198ea4b78b03779ed88268e4108595048372741519c6c840c60976f453342950fd4cf8e4cfa246bb160987a6a8315aee19e4b839e5ac20ef1ca2168084c0636c4180110b9d27c0bec26c2b26f8360d415cd2cb4b57b2eaf952c7c06d0601ac71e3324bd0c1c28476c6a25c1a2318d50c69db6ce4e464a90be47f12ddd10604ce2e2079b10b9a63c93a91a1bff215e7ac718bf90316b88bf2db64e096723e59a6241347589e75848873e432527803d572800c136af807641c02c063d3ef196c4ac9b64dc35008de2ec90a21c50f4c009321b8ade26e837883be4982640300be8fd70dd3ea0869c418cd42711ca2161e845f53fd44856c030b4882146c978a09f06ecd18030b1a096ca643a7402f8c62ec03a3b6b19a042024a7ded9102776c25a80d00ee83a8119ee66d95697d70ceecce00a99b19dd4ce8fb75998826cc30bcf9e65c022b76f3b6d96238ed402884b5062397c157580af0a758a923ec2b49b0ea292de7a8c72013927ea32d7cbaa0cc4455d5ea111d2eae97e353c69ce8a8b474b8b0cefdd52e11730e8664c32809a91569dc6ce43a88652382a9bb18cd2c707e126598c46204840a08549cea034619000e0fbabcb300994ac26112502daa62aa35cbd8865c87882d551b9154d2a61b43db27d8d5f1b155cc4b6778130ddee807d70e338c01208b2bbc0dad2ca72e1bc01ef09c39eb12664d6a6bb50582582e66ffc87081f8e683621ca0a990761ce116e88a04e25dd1513464d297813f27082dc27a07cb6988acc01aa9bb636472131bf65c35c0f6c3a145c33551ccc30410c0df6b126e1c5209b236ca20245eee6b0115acbb675412dc473a06ef154db8d9828ae22b6b95f0da54702673a69c60037b4f8ac97a499590dbbd5917e0265be60f6669ab94cb99c21c9260eab86c14146714708cc074883313592575612f239bef856803478cf66fe122a2c3ab6291278500acc8116673261cd8ac9f87bbd49b9c4ceae6ee29663196ce996e498545053b261dd1e15c22c8e383acd366c033729b536a0312a5159e4364a72eed9a2ecd772c0ebd069c459c03053d4585b282635bb498a8774f2d2881206eb16729518c8260a625b4755d216327254258367801f6ff83d688d2509b3e6e84565558de7eca6985d0b42596ade247f0b139d64089fd013358cefcab961c8289ae8167cd01224588120dd322c411f48e183365a2b41be46428d50441dcd928be4010a24ffd0c49a27546af9cd80ec21431b32a401f406e0865aed69239edb745c2edf62a9f35a8372bb10011e873638a61d93057eb76deb0dcb8940f05a4c1d6edc349304382eccdaa7b860bdc3eb43f8bd1e554a284607879392e2186953d0e0183327bf225f819f5acb0409c09985da075402640075c0d9221d90201782298d28e88973b8d9a23828b7451e206bc907461ac5dc8da0465704cbc3d8272044593444d02f1261c788b17d4966d0612f27e53915982cdfcc7b16c5871b8e3b43fa99a8409be1c30b9c1e2b60426196d9dcf6e33cb5e498e6e87bc55bb34b74601a8b2aa0c82373ded188db1e831256ba0d5063624ba367e4aac5f89bd481440025a1b2ea64445652579e46962c22041fadd27620c3596424eae0b81014b113ecc678ebb68a67404280620cd83c96b39408cb435c24ebbe2c58cf237a1c3d0f20e7134308c16d869232a1a51c3408a76133c4d9c020b676dfd6c6585a24bf1ae0966d76118658438e43bf324ec627579009b8f8cc28a7231b2c58a7b52009314e06ec5dd48848aa4e832cf1d34d6138148c196cdc78639b3f622b0effc2a513cd57be87579b392d83e89ad11140c8f4f2bd2a8bb854cf525e959a5cc8a0a95daac4de627007b43cf27c163e4920ac34e292b101959c9283add0adecaa4eda311a39c0ce07e08e2d8a4964d5b8930c9a3e08b52c01b521e426603f29cf80d34c098c0f923c5b5421cfbc47cfeac2bc294e0ad649b1d25bcb233f0d759982e69489ac4d9c6f9338e895d481e6c00ddc6f7d5dd875301975b4ef0f39b72cb40e958b1de3ca050a54e91e78b32f7a306b991fc418e701838ddb643739156ae0ae4c1ff079caffec91245909b58c8042e7914f0025f4798374190ec507a4d112036f16270f694e85188c290ac9cd5ed5deb92ccc8900305638d686f2ae50b11a4b6f642238a0c821667fa1e8a02b4cabb1d19500be214f343640491501493e1d897dab023783bc61cdfba2497c8a1afc7e1b1e71680258b296c050447e833671384da37d21d2c13b5e05c8fd0c7d27826997bec74dda4767502745d8f44e8a2718086c19c32673de8de378b0931b4afd61cc1a1698d8fce43fa99101e8a610f49882c04764592821a4bcea9e3f2d9a5bce32934cfb4c58d2ac75b8b98bb5a63719fd89720fe2c691b7354eb6bfe7401758577c55aba58cc63da37c199cc215122319321e0060926074a3fd12f5d33203b86208c1261f2e8ec0706f86b6e91778460d2ee8884dd3314e2f056079046c9c94c307c2bf530318a064814425250f950f348001ed84f3335aa2c812bb505614021900773304b110a02c27148cb152d302bd46665c28c26c268f9052757c1a75eb81f097e9ebb9364e596e51011107c3fae3ed23c619d6b91d8d0aca10efdd3380105106ac1aa4099d4d408a6f1b361628ae18833aa82d210809abf498a45d210441a414db9be80417c08410afa93589f076f0f5c8b91024192e58ab76c18923af116c89864812f1cd4a92cb9eae0997489eb424e59a881e1e83b09f90880653ba4bd2169c41a6d03c7bec863687b1033ab2c989af59e34ee22334220121f12ca5b494801d545c0a6c46973c4caf66cdbc94cc26e743ac04d5de2410e30acf407e81e90d05c68ce337038446d63425785c09964705bb49230d0443b348ac4209c7198737d494964a21513dc59c4cc8387b9832c0a8654b0c42889187fb61bf939e6113248af069269db7597e0456e905e5a502a85d8472aca06d2ce08b28498a6107b160cf63a4f324d8119608a006caa421c9ade09e60c61a01c42c4c5861b03b0cbb363ab950d85ff046df38c60fe0126099c1d500c1b1e6939bc4adb0499856e4e3b633156a93905a4b32b304d71e51b317b204e4f504219d10c4bd659a97ad59c3ac2300ff7a44719174cab5f994373219162c5b2fd8010d7cfb2480b0a44c30078096ccdb8ae8c52c3aa33609c025c9368d0edb9ac23200a236730660d71a671f32fea5842e64e39f0508c4e04201b8cd49a2cd23d60c49aa888882038e2c8f61c053eabf4996fedb55331930eb1474d390591a4e80d47355391b9103d242bb40d13a431679ee9dd348ea7c72802aa1d95d9316a5845c6308430225f7e244ed4db8430f14e061738e9ed24621fb4dc29052da4bd6adc738232512875cce2d6f9b18c3aad4d1f1641863660096305886dcea27ea9330f02b8bdc9472df830e5a4215919ce9457829622000003071a2ad9b2f71633c866a4120b165be0a0000b7121386ce99360b9e30ce1c2c7c38cba3e01828fe8991ac0dc04a4193fda9644611390805da3f450d1c304cc01226e4d92d902e83164f30ccb49a5b229d12c4e023c801a15821664a0b506d9b2b4d10038d7acb6047a4ba0cddfb1c7339acd9d2788b35c257a32a5329f9944d10c136e35e43f8079538b18c1ae1288937a07c29f610778c560f1f62c6032a18c36e139dc141686fbc371a98e0d9f794a40ba6f8c4704f69568cde222c16795682c846b1c9d3bd1e8fa2b893c01b8a7c5b26e336e142d86659040086834442124c581e52b19ba4a5754712e81a39549e6330d9851d86d43930b062806edd5975c90f2c89b229e9b4cdae819c320f9fa7c540d9dfa81f448a9a61c867c69e21c1b32dc02b8230426fcbe0233ee9b33ced5656ad18a9cf869ea2ef376dba30c83c090c5a443c17c1990fd41f9071fa01c929645ba9c52ca748cd8f99e053685a6dcb9162794a7799eb2a5b026ca612b88f8c5029c62fe1c7b852194b223cf9165f9303e0918b44626c5df5e40aec4cabbe252350291ce90c3006d316486106607a8953869180e3c0968d1389a22c03440dbb2177893617984815721b1b441a804640670430cd226d34211931246ef104830cccb92809045ba4ff27183669b923c76b4224d1b64e8f056015c74d00e102266929d7688018e0041c6c67af65ba4aac851c6d5ea01d6f7652108511b50f547e2800ccdbdccac69002ffe6ceb4e19538d43813fd4e40bfd391e13931d82c702b3b4691a02c3a5efdd87c09a0a2439b8a8874a19a8d3cab2d5dc1449117f1db37333cb078caf65d629313c2ae928b6a81d8e96f73413186bc16f63f1f1d8f9a32c193e33f30e48b2e787cc54cb567481e2d5e1f4674b5a0c8e99cb156373d9e6cf3b506abbf05e71bf12909ea547557b0ba9c2cf63166838c487ea7b05630444f67ef1fe3e81692cd743d98bb00c0733cb76c483eece6142317730c79551fe98cdce90f8ba85976c164d943c9d9ca2eb1a2580aa4702761d81a654e1164aa066d807d64888af4d6cc8434079820d5001301d58c8ec4b3c139128d3307c596962ce0de832f4cf25ede8d1fd1970496a2827b3242670c6076f0bc50f04a097610db4884e637f322709324369894cf382ca411e567704909602d9908ab127180126b887aeeb16349ca9c0112370a184ce41046be11aec9a648d23258c2b064aa56dc284360be061bb242c4a6c174113124734a2361452cc2e846269d1aca343403a03008e427dd3322daf40ae802958ec6fc85619e37f799b21cb3e193cd0e0ec63649bd55042621db2d1e58d0c67148f04d94c105218c3afe1e9a1401f699d23c2da29c88cc73c15a23b4e493d92669199f280b6429a631ec512493554e8d0c4d0076c5be18ce8c3e7bab86dd32e0825831c094fd7ad4308c5a0f38824939d18ac75a31db1ea34c091744deacee0fb2801f47cc824260dd66dca43e322e7051a625d85d48177002e515788e04fd3472c8d90549f7469fb2d03918ebb572dfa07aaef30c5560cd532f09e3f3f5eb79edb3408637dab2027f13149eeff2681c1094dde6fc7fcc0e4532abc2521379ad4632531b74aec563e9c248c5ca4d071007d07f86ac47a1400e5c822c7cbc998745a2856e51d969f4f5f0304bcee0f4710150c1df2355b981907d42f8158af546caed176f8684dd2666152b4b0d95ee8b571980dd27bf33a01e288ca4c71911344bd60c83780188f50750f20938c090c127110d8bd0ec03d819283fc86c2702ec264a8bbf0797b401027b134c7384107e203231738830c772e8970c8678270e11c49c62dec5d1f69b4404b034802c43c92a4a6ed2a8b50e613f02dca51c69c7e5d232ce1783aa1b884d8572c14c58d19dee4cb843bbd6f4108047134cc1b0d74293240d1e7a910886f86c2dc160acdc92a17ca8cc23c051c240f382a0df6f792ae3ac58c8be1b6e7f42ffd0f51ef384859066c332061817b4ec6445f51dd8cf03249a0cd5a36b0b921ec3b5524b667e31c0c764a2703ea999220150918c6914241318290e64c51122e0abeaf1e71669b149964e6b511b4296cefe2f2c2bb589ef9e6819ccb0244d6c32308d8ae04a011995df3977ae65958d516c575cb1aacdac04074fac54bc6a772e8b39e3567ec20286ccd8c484f3390f5c42ce2b7799b1eed82426d1b28826669fa5b2a494664ff70580fc8ce876b2cb3d986a626739b5549c6672834e4bc52641ae310810c1ab22481b2ed8b3c88938ba8186286a6ad11c24cc854b1a8304134d41a2365d8141d3904d80d56abf16945d65ecea6eb18870ef186198791aa90a34b1921be3fb42d2bae9334b8df5c7710356a5c3c9812925dee95162224232b711a8f853e355c3244a1a08fa353cd0134b848aba49947c4a18658f5b8c3b788853ce602659988e4be736842844c68362f9a334df812cbbc102b5bc0782688f208e5ece4b1247cd31a4011638a8b916cf7c693049ba04f2566a4960fe3c57f45eccb64b40b15d2a218472673db69e7d2a90c03eea580e84abb6aa938155b20f090ad4ef666a61b14cd9a7c1290721c6074001a28b9ee05e296b73212541ca4436b90bc2324a60248c80100496e92080f1833627a3700d89cbe9224b5198246326889a2d476de1d2b6edf801b6f25aa59d99fd500133045cc897130f51d481604c309b18e1b4c85921c25ab23c30cea5e8b4913224318618c2e7696c5218860f8bf009d3e271eb9ec5b9248a275a4908dc5d06ec8771bc488440d62445326445d1877c1310850261b9222c0d11ce97244e02658e8605999a8cd02cc3912fea887ade6b843115a211a601abb25012705b9c94aca54a1e32894946fc803c0cba568b13061f3305c8e7cbfa9474593b9845aa91dda71e985653609e418824f311f2b109c0637585d1cafe832432f0fb260965cd202d502576733621d2ecefd6d8f02f708b00f83b2587a2461c32ce41cce8ce19352cbaca1f64893826c1f01fc9d668e98d6c7b608181530e11cda4668e516661b1b8c5b44a0d5fe293874589261118dec1f5c56a8766d9c47f769b688da75cf05f0bcb360e487a4b14419da5df881a3d013fd74361708ba0d804ef0d8c841e4a9883891608aa52930ac295e799b3edfccc0c65526db381ee8e0dad11ae0c0b7a33fc0d42f549e774298d5db7a0d6a93219ada259821531d2827a7ab01b39c23aa4539a26af924668f10dc0de0e9921435160420364bef3c54cca270420f45057fb95549a88a42c44b712658ca1f137812225c466005e47bd6b62e0aa30d788568fd46d48b27c288302415ec14794cd2729c7d8b24a12c1d285ecb122d453a0de92e48d0c67964e8c04699961deeec1fcb17a74d11a06debb0c1d27565bd448c405699170791de6817caa8bfc04ed26c85619b69124ce016189789eb7421671645cc0a7a78024e8d4b518d1842864d520731b97a080ed79460da58c45670c871a29de243374575758c43990ecb28159567073c7286186c590d5e7ccdad62a60aa3d0f9baa40b0441ada2ecb35a7d00046155b0933ac0827344d1068549f62cd342384e264992a350874e1c527f999809ab666c4fd223992749610f9fc660d937619616c9ad20761924e533702b029123810ce27890f6310ce29e1a53559046ed55e68bf834c0666a0e36ec1e683551f0c2bb5c200be8898618ba31cbecefc1dd636eb98f5c1f4c3282f947c766757261a1ce4c63a019ea98480a32c1ca409020631a29beaff6fee22cabcd546d3b6e3934ce3a6977dc2f04f71475cf9b835946feb3d6e9949e43e812ebd4398c76e23026cbf86b367bac58db00d06160b6bbc011c23ea9fc7802360f2535c652c1256e5b97cde6bae6583920aec6590f2620c6accc9217d4957d1f3b7899168fd3d83d783242a6cca7891acc46b5f307658a01f59e7284ffc79e02aa4ba8698fd21dbf34772019da7ec6847d4fda6b2af1ac619fa46b866f511ce1cc24e3c9340f726751f87741db20e26c51f8bb4ce9a7b40b76d607696091369d20e17f91004da6bc61341a2284a76062c718440c17c4fb3b482f043d9b51e9dcd0ccc133d9920c9150d27bb6e1ca7ca93f8ee48a332d2f15bbc201b204389e3c45a64a076814c45a0e5082584a75244c2ee094790df0209b2a2c18639e339e9923426312fc90f41a8b6791507b2fd8f7b4de26d44509749928ddebf068a7050af82882d26492b3da280ce2151238e15cd387ac9f1ae903eb938f705892cf41f23f77927ce3369328bdc79232c511cc8dd76c1e84bd9d006c030c4c5f62ed834a110255c19f29102a2ac81a4212ad8c9c42c96bca1684da07362f8a880d2470be4138529a5fd9b71b42fdaa2c72221f76692d4310348cdd1f8d1320ba49628233534d3ecc526685f54295c16f4d630ac9b020c4072528910462221019580ae58ce6d72a0cbaff986583fbaa53cfbee01a0ac01c275501c1888adc74673bd394466b5ccd5c83a2ebd4133c0ddaa66680220c87ce4695e5853d52a9be6279dc1d0338ced6a28bbaa89472da70098e2e1961bd0cf09860071a150e108531f3cfa46d21c3a6cfb24b850bb5298925fcdb0573ab28fb526a88f555d08e68e16859b2cc8d975ab10e099052685a913a09e4ba037041bf2ae214345b39e12c4c21c1eaa9ea0f900619d828472e65a07feeaee74e1597fc60146cdf2073cfc80cd964a990d1857e91b110cdd565533717a25ccd89310b39e645ae82209e20df867cd7b0219fc30e978209daaeb1c49371b307ce3fd108bf36cb412e266b0d80b476d772436356c8718e319270f7596f821cf0ef60a4336588a9db49b36fb19e4a3da413d918c81b44d97d095ede54af56659c5ae00d665a4dd89197a983ce2e65b163d322ef9075ef0061dcfdc67c5e8d719215d500f41f3d2a1809294ee115da5cd146dc6d3ac58e6dadb282bf5146cb9eecd1252afa15c3996c690cce78c02f11ce075b1ac9db8fd76c1650102d550f2b4ca380496c308161730cb1eeb6690a70e602422f5aa2dad92d9b9bc89f1d606c02e8b953adaf835dd91220b06049d11a5d916ca3b4807ec64da032e01311e9647f01106de7e7dc571434d7b473c46dd910878965165ab00c6d0ff8072294a4a5bfbd7aca804e42b42f13bef9e2481c4ef2a5da7c093b3120e306b21fe199dd88fd2362796e252c651e155aac51085f6e4abae88abe26447828d8e6f5d58534d11e8052603d6fe8b8d279158815ac7f397e07489d06c71ed1c23bb621912c1120da40267087318f12eb0ff6864df61e007617157c5e5e31202a806f23c41e3100c0864c9f154014148e4105915d0730e216e8560da3b5e41a08b639c5e413469a0c88eb8032cfca29bffd0f8cbf3860729b275bb30c02f3a07412c3da7af2c259d4c89c5d8f751d2989a4a61011bcc3942bc0dae77f570c19c717b555a2e6b2f5baee5ca5b975c91e3dc73963caf14518457972bb7849b66203649f0cc5f212ed03f0450e760e8978c12124c610e7447c52c887a119cd9445e0d19b380ca9cd1a2b8d21cb9c6137d9f408823ea31f3d85c8406cb78be8cf26ed363afb147860922d19f048036a3230b395cf8ffb4419e48e644214a8bd85cc407a232146f18650ae0c4ba99a980867133a0f7ba64fdbbad8ea26d28172dd50c519d13e10b4dc03428806a20ce69c44ad309daa4fc57b5db03f00772319ba2bb70027960b3fbbaf17962848f54c5b01484d31dc5a302e91964ce22e31473de59fda881fc0d1b1c6220f3635b34c415ae3cb7ceb89c6c430c592055ce90e40ddadeb6c1d4312f6993b7e10a5acf5ce28c93a097e0fce3a6d0f2c29e97f045705a0c89567b27afb246d17986419dbb84fdf3899d545c3cdc164729c97821c7318eb877b06b48d59206a85c4b71d5a04ba246376617051bc0e38fa76c2c62e1b50f1285d80193d140951dd2f58d20d02c701d8897997888a64601a94451c7a8cb016dfc4a6aec724452c0f046b24107760314e48b24fdb0d1109b7e4fb2442ba61b099ec48c391371037c348e6f9608e94f08dfdea09b4d5a16e907b1311842e4287776b06c288f30e3312e944b8ae97bcc1a0c559728b98d3ad8c4379b996c000e655b9079b20881301980cdea4a3b4a18e90f53f75430be9dc658b21a8f09b4663ae609528e8c7f52a889f007b2691d19a07fe26cab48615642400662581b45f1fb025482a88388814e1c21c82417243929228c0bf33c31ac88c2afa717eb88782d92679f985174e366215f0ea5162a4119e148c64ea6100d28c42d9320019866e63522b829d7bc75a11c0b4ad7a350076f0029d6bc6889b925b945e27d39504d9aa0e03f47c84b0eb5151cf91c62c260621530d4126c0d9ca6f05b8b403600e14460e90cf6b9004b4e69b89208f106c436802a08dc3f98cb13111639b205cfb679d732f30f08c64c66c6b325bba5eef1b86d8fd8ee4a75a31c3a8cda2c333a99002e54c18161bb5cf56e19d44ab499872a32e06ec3b1b7cb794db6c5e7d1c3bd520df83d4437ab247852c3b27499f1967632e9af7868e604150330c7185ed3111bdb76a5449219a948fa5aa12050c4ef52a9023274c0c230e7509ba025cb580e293d04f877a55bb128d5a2f0b602eb9c452c909b89340cf2d222a532758a28491cf2bc99c67c07107f2b08e3a5310e1dd9a141f7313c14900e0275898147e18c52823965b06effb23b8e0945e8bf0613095041926518f05e63003de0163d9162a5b741c41294ab35661d17857dc205cb10648679de2b608eb904c3f659abee356d16e187194504c862d9919e034d513490171eb0d25a5d10ccac000d010718d08745230933172bce302b07e5bcc4422c5fc449c22427c873a8858100a64f18055d40e17ca7bdaefef29929e50f07e418a18a0dd0245e7cd1807cc4e6c11919247067dd38238c8f2b9c37e16d108455b7dc096a05228130709580b4e6e1b77961180c5d88a13bc2d00ef10d98b04d806483a80a2fb22687b613e41c862d2140220c62a3979c010cf58c467b2b1bd9688d5e2f4f2203fee07a07350ecf46d1b30b1521260831673310bc20786883f2620b6b0cb047cc22669a121897ae70ce324b9e1dc06ed29e21088cc7f4a6220488bcccd71251b83b04b28600f44c90e3ebb29b808d85183b0298bb383b0ab20bbe04b26faf79a194b26fc5671f7dc58a1b57600391ccdf795e93625838e75b66a26b845ea2be99c2fa037d4458148d91224ff413ec5fac2132
private def leftMask : ℕ := 0xad0a5a362362008f81106c80387a12705200b2a0e923c0d294200b0ce890b009812d52f1440a33421269381418659348100509c496042a662ea807910b281905304194030334f301a100d30029f1218a4e60081021d905511a14a5536444b70520928f0a28fc2a10110440cac00f0599cd582f0ac218643c414291590405800c192dcf854d8973038a817e282c0d91437c0614159265c296c21937a29a02e210229980d07de1120334e5084c04236c44d206e8190830d208412b20bd176c0243218197a8c1e243a9348e0140ee7240d1d000fb8220c134604a00e0a029148469a73412c342b927204194b806340307b33dcc2ccfb60269c400c042b89309ca40d9621ac4c90062b62038095106d270681811844dd3c93110f9e61e538be80e3a6403300f18c7048852695744c04031a01a2c18ba1ea06350190e2821221c089845a12441910ea80484119a04c3600908010e0614c013683900125f3e84330cc8c72263007404004a0a7a20980e8521ebb69740e21900cc71800cc2430b70191a238441660d004f8a673661b00c1306c20291088be0dc83f6e0d6ea5eb26a2482940826c156753294440bd0079894bc6014d0898c968294401a76d000c4010249030842e2b003b02991009200186458c64232b0109844a0136411898c084228a40604104ee00538a178e5629a029aa402f8ee2601c428c1f45902504ed24d4131aa04ca8501244cd04bc08c54e842c8a31e416313909602ed6d814282034ba5f04029c182f26dd1a00ac22e83f360ea894e01a66fb18094268a7d99795282ed065ca8cf5100acef8d3bd882e411e0c904920440f11de4b485c132ac08330d04e0bc8162e788b40a29a55c9052c09476f888036302a6080ad4b5cd0c25067b8681400f29551aa0081143b07d8612220881a96c33d494393041202a9b2c8898e1ca412e0311dcc90c6cc570100936047dd8118f00ca03d9170bc25a2a04707267b6448158940c98a6c31196d01104491e1f21002cb67d260fa047408d5b49800d7445c2647b11e9c00589b81a449d2180a32252f886500060691b6ecc30e4004157470269218d01f23c6966288b12631833011171084e846731901d826406b8741678348ab42502580098b022982d8a31441cf4489dc38c83ec5bc137ca953a0325c7c8c9040020d0230c018702f92c6c8a823505db503426e02d335882340b2067ead92380060631dfdfcb05585084a0286ab1053e01046e27844a7a1c63a19c5f88a1ca2c032283a1c26442f0dcd45f02844a3077b0291071199b20498a04317321856904297a84ca108284a2940154951008c0090056e06e492022128050e1a242a054e60891e01a44fcb3c0210340113e39039eb4161545947049b8c8826041693104d0bc282404c8b01247144029434875a021723004141414002e10c42c481845fa8514a304c2c22de30c00a8602015c26ed2c63d61987284002138468c9d24c08a145eae88954d6406b4a83443993f2015f1502192c586ce800310101c0dc0301099c02139149be090caf646f1007308902d15611e10629d813449e073842ea60812c8980e0dd3186919072028a4150a255e50570830ed0587180113448d27c81682c6cdd01037c1036080171260db62c1a0c21ea85e18616c679e98863a400500ebb84d0f4540104ba4410d98f0023f00a002c9218b5ab410480c6152f8c60a81bf3980432642776a088412c18021039980d7702888c0402205814ea4d58c40c34880036862022e3624438e848c01730e9351c31c208490ed94738415db8058c35460187b84a305ba42009f7827b72403c08cb474278420a4338e486608340aee004a010904442951d5354a005de2259a08952021871a4987f5a3b430ec90758004103926b21100ca4324f824cc00e0c879045e02068a31397c95a45c17422158d648132ab92858a7b251813c6f1c27b335b208918e137439080f90f460d881221086e0160125d65a4083498b076596107100164da9f70e880441ed36d0c211c090014910e099240c00461cb190ea93bcc7b09c1c08420742130084a31c96a8160244328218578c404579333131c3304bd3e5112415c9450394b0c814625b23041b0c2e73a0608110f60ae3c4133244c37a741533c08ce40d1f41da3444210649d976848621c21007949443e5202cc002478324138d30a9984118930048214463352916a4a416180184268413031d00cd95650d6186c82a66120075c2a105d88348bb0408835411a01a0902433210cc8b8644e33649431cd0c364e49465baa07698079008428c62c00000e2408c672086882c10e2929e602115223e14b7982048139d98393c29240ae0240724240150048059c2c8767d130520d0086a5104c8223b0244200c0e0c27a03a1a11b3c32226b457ca01582205ca1146030891f991fe743475ba14a056032f8322900036891271eb9421c0a3433808cd2e342d0804980d010613506833061002380e8e648828009125425c860222c15825104c4f286a17f015089f504a2cc66600545103ea903d5a95106cb3172306a6c61b4354ac424ca12656042499486983448e05944ee6008daa44040d6a9c3106a5614d2727b45d854091558884a4627ba6e502ccd06cc6a32341cb2d83749a60953161532099808e16e75a35e4ad0052071434c5584cc02609c167b0921021096c8124ac101b0822128c410a91ab7ece343ad998ca604c130bda35186dc56363501708e6910828c2e897512d01234200c470cba44768613a76109b5616e508e0932249d223457bc5192b49a0003a81e44ed5b2019099c161f1c1f01270810479b466838266065429a10147e3025212ecca5453418048b92ec40933981fc1560064014201426b2d37a00cb86eda70186e906c4862b5d018d0b2250804c1eef908020482317c500ed8681409870b1d2d2882892bdd99ae41553ec91428208a0ed425521840c481ac620994c1d62204510085bbc80302a010885042a04188240018407ed1a00d07ce02112d4740448e210b0ac0d08703380284500da9a112a11040b3314430c5549c4087b13468803462d0a942a243c082757cc05422003c1c58b1045380028fda0e4312c338c8162a622e8c108ece0603097a04a16100b3ce1b09a403b26b8215e3dd62201189f040a31a3c3884fa0ca740353c395ac0254491285257005048a941a4e721f9869984e48397c45515c39656d91106d864e62aea1cb11a6f69d8a98f18626577d0824558b6284046c4d233e3072aa40180a566c83882050829d96a14578a45863045c1d56c0465181880a59a0701001bd307c239010058807c1321201410ae82841931472412c73d5a06697fb8e50d1191507622d50a85c8e1f2ed918478c3308b428bc988264914e10082084046433a946e5b757a30641889652e47081a5e645b38a1e462cd27e21c59aed9a268d40f3114826c8e3e92c0504d33521ed018d796365054f09820c832001e78058c3704b48cfc024b23ae08810446422b8420d4ba49262086c1048a01cc1086bcb23138025c413ce089e4b0d734021a080078d4805600787088c604011f5a5950690425941704988f8421023009862b653a418ba286a4420080c4306800453f2c54b4026ca20823064c428c69a7088d02631c2a6908508498bbc1523f108b08b087a0c01820c002e10131254918c8445821811d0039081822ad80ad0461963502880a27c28290c8ac50403903c5015244d34a9018b44f48818802803c2a4e212cc0bbca407c20cb6c830710820bec29620e09c1698dcb01c5416815018418a3e03924a457343c09749926340d11620380c8090221cccea4a22bd80803d1c3c79f038052c4a405441a605baca02301001f14423951a2416442782214c9283f49b705be210645c0e88b440d08e897126c54100c03b220ba9403d3166492d4dc12b01820a51817741e2a68835441811101bf8908140208b284100c68f528c126a17d10642462f850e225108c39749c2e45388e1ac4901248f9ac40932260ff281489c3a501b89d852105e0d5109627e31e4396884afc028c8284464dcae28d3082a4f6047c1102e41064bd18346c03cb212ba411ac22493740d844888a422c330095f3171081200a220521226cc0c600416a09901483a1226732259929f60493ac584a50da69204d1a083d318b641008c466404a7130dcf30998f28d66ce630090e24469cee557154958c2012087808a92213500594ac0ca27491988c208041eb802bc624e29b4111880408a40029d500022cf21ca48aa2542c191812824eb503089050910430b832009a08861003013e048ec430251544bc000711787c81a034ca11c9cb8cf11023e0be8e4801550300fc0c406695b01903b4e5913392bc0a5927282814c40f3225b165741e45625302f4224230653c090d87923505943e8802560cad0cfca8f1802a4809106e27e4bd118e24a28ce70068620612b32334a744292269382dcc490f48f33cc300026818fc9d30421642371339ac721002c0aa61a409599728110d45d914648b62cebc04cd2f809a62b051242cc26644a15ec0197f493300a859bf002404fa86542e240bc100fad40a2db040817334432b2b412c841f57a93a099a92e203a16c10c268f0a4095878708a7f01e04385ba277909488704292128795145c86a4884135819434081147318602535835c72a6162681f18660e622292427d41434832a6a0f705c132921c0da24d02492b0441c400aa012c8424334b614759112d034101d21546857c88980e0ca8285522829182eb01b43b5c20511221e020c802078b810c51093eae2700aca034b510e189740e6d552aa834511268a6303488222ce80a86b21a05c7326b9d40c41bd45ae3f40da32d3042692a786821c401339cc42a122025291122228b82e216f043a80183886094b4e2a3d0040ace45e5788080058a39001020682006281e07246ad04e08804c13c8a3617820a3019a708aa84888282300c3c41d869740d954c354a5451a843a7085b28687000fe07600c601448945201283a4448a4910106102a90860f16020cdecd118e30d2ec8030866038006c14684e2302257060233c3b10c200c66a8199f444784588030fcc08258580060c9067928812c58885945258102126a403d8a1014c4184ba59b20e86e514711521cba0c2746b2354924035d0044b80048a262f41018ecb361c6410300b8c2d8930808c6287300ca89bb9213504b30c8501197226c1d216a726b2a00542822b6484800108041481d1418842207108cc9226229420eb39466813a018675c866a6401a7adc63c41012388181420344b101b04651461dd238a02e3cec14e027a481d94b8031ed01668093803082660cb65cc4284b1900fe1ce15b91260fb2206b8812c042ac8931803c6158a88236208961d15474992c8d870031dda7149255802c0c991dc3cc55881706f2eca05890cc974c140c20261085801424503202b08dc3280610ae688a38600a23122ce744338054898810a66b130841c0082e8898829765433204100d3449bbd064230485235689061582481111b18c8c460c8010191ba48135e842686d06709211f81490e251237802be64b71881925126601a4683032c02a8070301cc44a49b448e85e840a22b1830aed28e5053595e9060c12052b02484212700961e180689d400201f26469c418003e00a531eeb008982021e8921c60c64a04090d07101f9c01019000dcdc4321db0ddd3421540b10822250d07388e9aa9c892b898a18cb5041a1330fc0c2a41036009024613722e9b214c4634033b865b84c4081b629d12c61130a0999cc2a1a24d199296a40902b6c5a34ea4225a79a923d52b78051440086a124196542ea9238538d40062c6234414b211924650060c0c2fa0e716b24d30c0a529a300e00da78cab8042fcfd0430110f288f089d0c0553382903f87429640e74285bb64cd08a322819595004d2104dbd61448a9e007501cfe316509ba071d26e5121084a1a8d99b640b910c4ab6a892460c8834441c1001bc1f9d314d4ce14e832d69bc34ac15086f104104e4052852343ae6e5e00c7bc4ca403427655106a9330030f430e586476289a9109808910c4500008021016808848b644808414099a6fc3370436790c0a3f140a08380ce0a1121984004100e49801d064120630418a8180038468948829c9208f3129255c006d1f2862a84ac031328500621027038172551ab601240c064c023f3398302c8010e01e8fa28b3ab08b80c44823b61980ec0e1740e118ecc8424426b09c434f4ca1009822008341aa80a8c211cc3001084c4244c03c08b502c5d83003954a8ce04400a3ca64847d1350529800c343018632c801680001c118591c7f6f04e205081991483998010c1052c9d2e830c18900220b3a04d10700244941e03c935aa2d811e2afa0129a832d92c0eb20b6e4a2e7079c7984704b40179880a430032d810c04502f608250581544bc85d649f261a03022cc842e21631e3ca149280a730d148826d0a811065c024018b09cc1011c82ce9108386270101820c75a220541c21c40145183b331001ced07e22822ac450085123b909906c0785994113a000625f52f534199079770c532f80522160c350e476a02d32661c013c2187f88eb81b9356859c46cf34c10a7a8830062494a4400ba4a312280a82c41592cca982587920407430643cea300b9f0c65017406425630e41230334000086c271dc58c724a65a090c99008c560111cf0e0d3e7600b4a5e512e6138c4cd893404064031402437c6589a54826334401760404619488398098c09a760051982cc11801120068c0540239600823060a7344a1c64c00044788100910751c310d10b2183a4161100054c5152f54c4c68067462118a494961832e20d6069e68384ca1050640042233db2604edd62cb2041a245c1908a191067093535440f0469b885ca04a0b0f820f96e40282aa30f3206a149004808b95d3472b20d905260109a2104c44aa65188ce94605a4d0380802c049580709ddb202002b0802788c216030a344c2ea6241396013e141b2808426405fa355310445121294997664960941015b7848644020813c04c62e26040a30886fca39a6672cd0693b0c54c488c48039801045006b4b008280c436900bccc9684a660321995a4012120113f009806d496d6b0842c5090201c31c08d616c1314ac021a110315c04e201b4a65c268040d54c0cd14bec2681c800f8be0660815a5a46206226318b23c0055ec9099e2aa50b65601064f0622e6a12705334c54222c70cca06d800d57540189612225c5f0263628a030aa0cac41048504b010e8034ad284800f490b597388c8e234d413c4193571502b8022826033804a8d2f5089707396235c70b4cd094c815e201f10e19e164fa623186a1508604f0175c190002111284024630852178c8e381a05219908c6008420293a1a006499248610b2690331030035c601636d10c45801c17fd801615b6508089918c3c820531022508c602088058bbc39809067342a2408b32833465884905427be5f11530011d501933cd1c0554110686b3b811d3ebe76444043cc741e11c2181384c52510e693600a93eb31411009f10185b32171091d50392d8a28e685147092010f08a06a0260f5108d50324cf120854fb269b06247815310025842840641c0d301302593380719498d20c300e20ee01ee85e248d0d40c93b2a0b7096908b27305c0c1154224238411a20ec4a29b32a40e84b7a704c8a1ac02d12a2550a9ea9112d8303a9c13dd7314aa53e4b0731099023ea8a1fa8b5ee5803205590d18887082131845046e4071a5241aeda0741305902482f18048e60324653122ae8da60086107c0924dd11c0052f000e6284a103a0082a2170a8c19806c2250b343b88e1574565842944012ce0380d5134252c36103788031511098883b1e310924c09254a560130cc22488ac70e5ca06c84c3017388187210a308020c745014e249481c0a1248890b08a222014148da805295180302f205f9462b079067a9e0c0904425044a1126415041089e8cb94f722c5fc308a105b6073fa02e2c83030eb3c154982b0b3220a8504a50a5656084b1e37a68c0104c08070227ae851e81874148683cc0690e1c92ce1d063501a1948168415300c85a20c0f02c00f89899025622300ac8244c32a2390c6c2eca2cdaf4c4afc2de8330a8c8208a2608d4858e925009bf04da62149181028bc03005f20060c086c15011845fd255d28a992e50a0032946e0508253372040bce605002a9707cc604a92901d889424057521b9080c2a94c1c0a8d012a408f2388e5da2a10a2e009046472920800d52c50c32387088636468030589066c84b8221e60d2196090b0aa088690881e2496a0c2aaa80cd8f20ea4241f15c10463299f55631924040a480c688269328f111092cd23439015c7a023284b6619020512b929c144428e3a0cfec6500b474da82a9506601211d94c2690976cb108d6d1250723b818432293102270c4420027000097c6401371c82cc90e436316843951481126987c813cd724c11206ca3871c4b248282e4534fa5c7f428515a20d200e012200034b00c43254419eca2c5843ace89b21e4799331790c1ac980680bf2c548504cb3ad6286534b0c3cd80de2a0370009d2d941403001b0b8a34cc2401354900e08264ca06dd04246b29688a63dc01a19c82c67c833abba1221c146518bd658a42001732e888247401306d5cc68a45f4096285358353eb0075186b543ac880a109283004188a4c13002550226b4ea4b861200dc208db640e2418744836c1908288210aa18018992c728640711f858f1061141048193a09aa8788183060c8a8ab341088104dd5c08400c23cd40e0ce25747574302422c7022619d1898a5166a13318e1c65a8880e3daaa52bc2a9d2cc70a7c8c80063f656a56870285676e0950670b810ee51c04208e670600a114b0c800c01038b05912c80b68808066ca8a329a90ac809e26754768a1654708272c1dd28f250898d05c95a54a00004f863cf6380184f50544232431001ce10860131d993484aa13c5ca9e8167ecd88038c0e525c312a1288f836b32606b0b60cb197a8c28461360c052f41e835519822c076c068b2426906805582d18d28c8522200305d58e21c42946ce864e80b690562c4122164b21b048045508328094661ca1fe41c9007c16249d44a0c072c3a4a204d9260921428451a4c115b9a513e5f97a0e1124c8f40f1c1864501c01b9538d088256421eb6c0a001971b268b6447020a4220282091410a5321882e431077d413cd0123b535aaadc226507b1296810260169214848c413d6840c48dc6725129b04d3806281a08998008ca2260d328cb3c6418d9fafb8744a7b81add920a00030a3b04886886111b012003c0a028c04903cb07648d27540a7284130c4a580e53b65e5ae21d0e11a0f84d6a63627bd90ee872a8d501e689f75d1ba0b0819b00d38ceba104450a62b1b8ab886f00366d8abc76a81860b100e800c10a31b88c10266542dbd8882003485451e20a5897a446b8eac02c6049b009d6049f30d0cf81e543a608e00c69ac22528d3400c2a40003149f10618660bb2fbc8c1829b2940404c340904a0c5384017b0a80a924c8156211e6c201f563a29010d32c37780fa400841abe1d850e600122219004c12c470cb209bd27409b640b8eb17cc322041849a46684084c011866a849000185164505470402f2111428a39240ca602f04794501a63a3340119a28680678f25ae05f186388081fe4426e1439805ca98206456c6580ba27503adcb1ca780b63b99680688363186d4005b04309b59c604201431319b8264a22480ac548d0374c1115c0a23e019a204e8440a4118e03680e71a200307aa10a784a026a3c22020a2780438c8c137940d12264190a8360489a340621112010285a260264110dda650488528835812519b9d0be212d5ea0c9164684e55f509ac0d1c8438111d0b3e00301c6ec8794a29d0840c9c5983a0f187192010918afaa6e4e01a09461494498382c08a0042b1444415a09921ce021762d9028116a43ba819409b2adf7886e48224919261a0a50114615256a02d39888b045429452da204d809a2b3942614b80c85864fd51f018b00c9b07780a1c5ab39804d14501166df8e12722bcc4bd3ae480042413114d081482007c00c1c8431911213455e734b6a3e82917e63025a01b860c0be0c01bb5042f8314c2c49d55d5232030e80651383250bc25ec132019e761c641389f3ca9868eb20c48c9b028ad2472003eab5c03418a754d01a15da364f8a1d251b869462103c82111961c9a1d0311201491349000002efce585b4440110ce20022d26b8bb935030aa938c12028622501846692b8270bb01e1b034618e3d53150d3e322d29154482070190c0a79f3ba5030800207459cef10af22012c980b0406ab08651046c17c010e09498e24a40445b5c354544360052d4ec0752b2990008a6385d219604040a0b325e900e641814269006c2b10470f390790e212524b48c18303ab01f603c94821ea33658b20c6934cb8a148ca6034d9938456f22308194c11e462c638219129a90240408248830c2271ca0ce20100d2ae5010785128f5ac84461a128458a1232b46d411656528f554019c0c146cc5924a8815cfbc2449bbaa44be646832345226885b068b88264a4001584cad11b42a4a12129d040d0e10c80845ec37e439b11c0c8020cd1c6935242f687b164fac303e68922614b2545f1b20da3ca1a8858e0a0169853033c284c820a91239348026484ba000f22621a859e008f8313725bc21c7061205492318c2c5941b8b098cc2a0b10c1004c651da2d83378209509d06c8acb6f201701661996b274b4186208202a3599da1b86348621409d816bf533886232046c2099d0804c6e8a560014a9c84484d8a0849c53223b493204e6c18f60164023244320b90a8422c41f2789b0c484e9f71bc07c916c65f07c0d1924845f1c119188c531829e15c093ac5603c188624c01149911c428933033a31a60011c1f318d5d428402066f6b346d20500d25c38e2c461903dd938693d110449b46536a670328a2d8d6ce794068c010584f641980447b18950042342916134e58e1982ba75688d962c71360de188c382128a980bfa7a10440829e28637031696990a7425d090110064c326795869e015c2c1b206d385253536119126ef9470ad273248636b90068990d773026a4150a26c03644c98864403985300326e324908280486e6702a1419221a2b1e0d041c402d2c6c13058f41e19363b13380a521229a10241e303095d0cb830705413691903411261a885b405d1444d88b180000212a12cf60640d7e36c405644207663a1538009de65960c4466006212ca8c6881b151993e0468000494149b051644d180d5b0202002fb79c24228a206050d440aa6c7b17c0843c8b0229040040023d4ac1b400d03acc3a32351aa0be126548504586601610707f830423577a06baa21a20ad5025c6716dac5dd2e5a07ad520f48462cb3ae13986ee7448a43f8a6083180c39331e99461007a6124b07c88772589ef605212188dc2c703401f89ee1da01c0983008271610f798e5949ac714a086964d9020d554dcc88f10f8ad1802046b2d18881922ce138412ed740aaa2ac1404091680b60748110060b02ac328584cb1214de90ca66401188747916449880c9f404498220c93e279ac18d00424da5042882adf988898d2f79ca810d79a176d1080dc10c0900e3204d3f08b421484020ce43408384e2691b65106500132a8a440822c7c0017203e409096823507050b34b6045481e094ed1911557808084b52c4b070d8d2666326204802d2c9856b089aed14200b380f2ae4640cbb0685b69234080189bc721e272083390051570900410e25313578b830480a33c0119740c10468a0954204b201e82b980924d1c1fc0b076f3d373354d8f2452002302c182c152b321288d071218185ad8428c0600010886360f2c52a511064c91200ac71943016c00b2f484f30602609cd04dacca6e3b16674490b08b2b742ae20c290f084478c0ac01c01c288926b5cd8088e86565e12c444412209820c92a0a02202200eef000602b800084d01758940c88381417138411e09a0ea00502688a7b241a3a30120b30851640ac23ce39815ce2947c1a2073c4ca02212482210b7ae2011ac80350817a9a90910e0404246c1680c76302f2a188412840c587b143040500b682b8e491a106a1008cd32c20442a6cb4609c278478103e40623a81205a843401198ea4b70a03639e588208c410858504835234151946c000c601767411342910f14c78e4c822429b16098726a8205aee11609818a1ac20cf1c8212008440626c4100110b9427c0bec26c2326f0060d015c92c34b57a26a19500380610601ac61e0224bd0c042843642a05c1a2318950c618368e4e464a103e47f12dd900604ca062018b10b8a63883a9121bbb215e7a47189f10312308ba2db446084222e09a6241306508e55840872c032127802d57280001222f803641c024063d36f086448c1364dc15008de2ec90a21c4070c008301b82c226a827803b44902240300b889d70d9368086184188d40711c021016845f53ec448528030848821044978a08f02ecd00030a1209648642a340278c620c02a1b6b19a040024a65ed9000736c25880d00260388119ce44d95615d708628cc00a113188d08e8eb70898806c8309cd9e65c022360f3b6d92020e9400880b10421874157180ab006182923e82300a0ca092de3a0c120139074a32c7cbaa0884405d58a01142ea693e343c294e08834602830ce5dd42e11710e8264c32009881469d86c841a88252282a1b308890c603e124198c46204840a08549c4a034618000a0f9a349200990a406112002ca8608a35c998865c878821550b815442220843d927d8d5b1b155cc416618130dcac005570c308400208b2b340dad0c222e13c016409c38aa1066056a6bb50582582666ffc07000f8e4834200008990741ce010a08a04a25dd150346480978137270824805a07cb6988acc01a092b632472101ba24c3180b6412045c33541c083001080df6b1266141209b0368800245ee84b01152cbb675412cc033a04ef154db841820ac22b639570da54700673a68c20017b4e88093849951093bd4817c0065ba60b66298a94c191c21c9260629868101467146008c0748832135905756126218bc98568034304f66d4122a2c30a4280278400ac88114663261c98ac9387bbd41b184c6a62ae09661112cc984e098145053b201991e10c20c8e283ac8362c033229b53620212a5159a42208326ed982ec577240cbc068c051c03053d45803282625b349880470b292881002a814329418400608224b4755d216227250258167801f2fb83d608d24099346484564548d67e88290550b4219625e205f0b1314440883c013358caec2b86180289a88160cd01224588120cc102c411740e182365a0b41bc46420540440d4d128ae4010a20ff90409206506ab98d80ac21030b22a4006406e00442ed69239e8b701c2ed762a9a15281409b10011e853618220591057e176c6305cb0940d0400c1d6e9c349304382a4ccaa52040b583e94378b8181440284207038290e2084950c0e0183325be225f81874ac304098019859a075402600065c0d9221d80201782218d28c88973b859a22828a7441e202bc807401a80dc8d80045700cbc38822204058240450061241c508b01d4966d0600d27e11804980ccfcc2b14c1870a8e1b03929988409be1c30a141c2b40424192d9ccb6e33c35e498e6e812c119b301746018892aa0c82371de9188da0c831056ba0d4063624ba347e08ac5d89b8480440025a1b2ea24444652171e06922c20040f8dd27620c3116424eac0a80014b113ecc678eb968a634040806204983c16238400c3025c24abb62c1087217a1c290f0064134108814d869202a1a50c3408a7613084598020a674cf96c4505a241f1ae0966d74118658438a02b6224ac62552000938f8cc0821230b2c5087952009304a028c59d08048aa46832c51910d61181004196cdc3823982f62230ef3c2a511cd568e87118b392583e09ad1010088d4f2bd2a8ab0448e1254918a588880a91da844ce227003b41c926c063a0020a820e292b001149092812c90adecaa4ad2301039c0ce04a080298a4964d5a8130c883e00b524013121e006603f208d80d24c018c0f122c5300218fbc47c6cac2bc294c02d60991c25bca230605758982e214898c49986d9138e095d48166400ddc6b7d505874301075a4ef0f29b22cb00e948b1de2ca000854a91c68b30f7a3003191dc408e7018105db642739012ac0ae4c1fb071ca3de891245809b48c8042e7914a002424798374190ec507a49112014716240b690e84088c210849cc5cd51e1908cc8900301618d602e2ae50a10a4b6964200820c821667f21e0202a0ca381519500ba21471426404905004934158829890237829841c9eba2497488004c5c1b0c50200208b292c010443e802260384da37d2192412a5e05c8f9047d2382699636c24d58476240254510d44e8a2718084c18832433d60de37830931b4af4408c18168808fca43b819001a8a610f08802c04764190020209cea8e362d9a59ce30934cba0c58c2a815b0a98b248617197d89720760c681a7050ab6b5a740171847241523a18c443da12c11984214122301301e006092603483f510f5831203b02208c1221f268e00306d0092e91378460d26e88044d3214c08054068046c1c948303829b4103182060014425210b810f348001c804f3135a82c0123b505214001800753304b110a02c27148cb142c302bd46401c284224268b801241741271e181f087e9c2b81442584c51011107c172e38d23040192981d8d0ac81065d51380105104ac1aa4099145408a2f132614088a188310a820010809aab498805d200441a014d893c80414c08410a4a101893076f035c8b81024192640ab744081238d116889844810f1c540928a92a609940812b024e590801a1c83009f90000611a249c2068441a4d0147268823003a1033292c988af59e34ee22220220021b104a43494801854540a6c069730040622cdbc94c42647438804d5c62000e10acb407881e90c018284e337038404843021785809860705bb49230d044391480c4201c11987239494964a21513cc09c0cc828339830c0a8614b0c420081857b219b13066113248a50490615a7486e0056e804a52400205c007284a06508408a08098a4007b1604f63a4f3249811960880064aa421c98ce09e00c61a01c42c445861b03b043a1438b9505856f0061f38860ea0126099c1c500c131e6138b4489b0499810a4a3a223040293104a4210b304d40e51b307b204e4d50421141044bd6588972959c3ac2300ef4a44710120c8b0b984333219162c5b2fd800057cf9048030a44820070096c8db0ae8c12c3a823609402541368d02db18c23200a236730660c50a471732fea4002e44e2970508c4600001b0cd41a2c423560c49aa88808202022082218053883a0192bc9845321930e310745390511a4e80441304390b9103d2428b40d13a410659ce1dd348ea7872000aa1515913162584482108430225f32204e84db0410d10e041128e9e8246203a4dc29052da4246ad4738220110864ccc0d2b9318c3a2d4d1f0441823060096305886d46a07ea9230f02b83dc8472d583065a0215918c48407828422000003011a28c9b2d716138826a41003165b40a000007100386c69932091e20c81c2c7838cba36018287e89912c0dc00200937da9444611390805c22e41051c3008c01226c4d121900e83164c308cb49a5b209d1084a023800121582124480a406c9a0a4510038d7acb4047a03a009d510473398cd9d2580b354253a32a1329f99445108132e21603d8079518b1880261288916a07c29d610778c500f1f62c6012a18c36613894041486d88371a00a0d9c794a4032438c4704d695688de222c164852828846b149d0b10a8d82b893c0198a285306c036e142d82219040084834002024c501e52b19aa085754712401a311482232099851c84943930b060802cd5097588042488902189b44d0e018c300f9fa78500919f800f448a12414061c6962141b125402b8230402bc2a0033ee8b02ced4656ad18a986869ea2ed376d9230c838010c1a400817c19105d0039051d2018129645ba8c428a7484d0e89a053685a6dcb9140794a77188b085a026c8212108e0c5029462de14798521843223c7916139303c0810b4442641df5440aac4c88bc212340201ce8003006d306406002003a895386918023c0168d1088a20c03440d9b0077091617104804321a1b441a8046402604100d2069342119112468f004030c0cb928080413a4de271834699921c623422041364e8f012015c30c00e002262129c3288018a0000c2c05ae61ba48ac811c2d5ea01d617642108011b50d543e2800cc5bdcc8c68000ffe6c634e01428d43803fd0e40bfc391a11931c8086003330691a024201e6dc87009a0824299828860a0128d38a90d5d41048113e09b37333ca058c8761d209303828e908b628190e96f33411184bc16f4101f188b9a32c111e13f30c48b2e3854454cb467481e2c1e1f425495a0c8c99cb05237399c4473a500ab9d05c71b500901ea54555320b8942cf430668388487a87300230444f66670ee3e81682cc701d90ba00c0733cb4684032e4c6140207730c39511dc984d4e8078aa81176c160d902c0198a0eb120180aa4702261481a014e1060aa0645807524888ab056cc043404900091000201d5840ec4238128028d3307c5169624c0dc832f44f056d28d03d186048682806230406708007670b450f00a097610db4884e226f3203012242688140c002c2411c500604909602c1900a91271801263884a6eb16309ca8c01023708104ce41046be11aec9a648523258c2a0248a56c42843409e061a924244264100012124710a23604508c2e846269d1ac8142003a03008e426953322cae40ae8021488c6e480218837f798b21cb26113c90c08c63649b9550402214b291c58c0c67148704884c001218c2ad00e9a1001f689d21c28a29c80c033c15a21b4e482512469118f280a6409a231a4402413544e8d0c410036c5be18cc8c3a6b8b86dd3260805031c084fd5a54200c520b38820931c08ac64a215b1ea30c091744daa06c0f82801b47cc0242209d44dca40e322e7051a620d81d48177002e015788e047d3472c8590549f7469db2d02818eb056251a0688af20c54604c532f0961b175ea69eda3008630d2b2027703149ac6f2281810949de6d47fc80a443089c25213718d4030431b70acc563e90048c5ca09071007d07b86ac4721400e5c82202cbc890344a08566414141b4f5f0104acee0e4610110c15d2115a180106d00d815881106c845166d86848d2246150a4b0d81ac8356198055261d31a01e280ca0c619111408c40c83700188b50450e201388090000601048bd04c01d819282dc06c2702a402488b9f07873000027b02484284107e203011318820874208970c84782306000098625ec1d0f69b44041034002800c9224228c208b50e611b00d4a5084946a5d232ce0783821b804d8532c14c189095ee4c384322d6f0008047114cc190c2409304091e7a010886f8602dc160ac9c92a158a88c230050c240b38280174f7922c2ac40c8be136e7f42ff50f41ef384859066c33006181784e46445b51d484e0320920cd1a26b0a121cc3b5504b667831c0c34422703ea199220150918c4914041018290660c51122202bcae1661641b14986464b51120296c87c072421b589ed8e4801c410244d6c22308488e0420109955d1970ae61918d506c561c30a8cd8c00074ea814a462752e0b38a3567e4202860c184084f3190340424e2b7191b1e4d8242691820820449e2532a494664fb600806c8ce832b2cb39886a4066193150944612824e404526418e300810c0892208092cd8b3c88118b2818628626a910c24cc844a188104030940a236518140c390458094609e14945565e8aa6ea1807043004190791aa90a20b0120b63790252bae8314b8df5c451030025c389812825d66951222040320711a878536351c324481a08f23534d0034b848aba4990644a18258e130c1b780841cc400659108e49c726842844c6036249a334d7810cbac102b5bc0782688d208e5cce0b02474531a401161888b91683386930013804f2144a40407a2417b45e0cb64b40114922018420661db49e7d2a10c03ea8480c80abb6aa938155b20d090ad0ef242860a10cd826c129070046014001a28b9ec058216b33212541c84416b903c2204a60008c80000482e92000a183342383200c894bc902495190006324889a254569a1d2b4e4f80192701a251c19e9500133045cc895130b51d4816048308818e1b4485821c25a323c10cea5e8a4910220310610c225406c5218060e8af009d1e2316b1ac5b9208a27524908d45106e88750b0488440d224452064449083581300840221a822240d018895204e00058a8405119a8cc02cc1902b288022de6b84311122102400aba04012205a1c900ca54a0e20894946dc00280cba128b13061e2105c885cbf28464113b98442a81d1a71e985651208e4188244311b0b109c0626185d1cafe832432606b060965c5200d502576433220d2ece2d658f02e108b00e83b2583a2461432c8010c684e1831243a4a150089182681f01ec94660e88d643b6080815306114ca0268e10626091a085944a095fc293834581260010dec1f445628562d1047d569b688da714f01309cb360c484a4b10419d05c7081a2d013dd64341708b80d804c30d8c841a08880308160088029302c284a791b3a5f8cc0c6552652381ae860d8d112e08035023ac0142f448e670298c5493a0c2293210ad0059821500d282481a301a18403a24538226ad904448a10c00ce0c99014351004203602ee3c14c8a270400f44054f911141008042c403612650421f117812225c466005a07346b0040aa10d788128f540d48b210208302415ec10794cc2721c6d0904a02c1d285eca022c053a05e90e48d0467960e8c0069996116ecc0dcb13a74911a04c6390c0d27565b54088404698130211ca6813c8a829804ed22885611b29124ce016181789496421651645cc025038004a8d4851851840024d520631a97a000ad794609858c456604871a299e242334475618443910cc328059147013c7286086c590d4678cc8d62a60aa3d058ba800a0441a5a260a258590004615030931880827344d0068541c22c9342184e044992a150874e0c1077991009ab242c06c221990249600f9f8640d032619412098800740924c533700b0291208104423890e2100c201e1243549046cd15e48bb8148026680a26a81e203051f0c29b14000ae0818610b82149ec6f81dd636cb98f5c1b0c3202f845c642156061804e4422a019a098480a30414a401000621a21b82f74da622ca9cc144d3b2e3934c83a0977dc2b00371460cf9b835944fcb356c9009e43a012ebd0298c26a0302643786a36312c089b00406120b693c010423ea9dc3800360b0421c44241246e5b168d86b2e6581100ae42590f2620c6a88c1217d494741e3a6899168f51583d782242868c21811acc4484f103610a01f18e7080fe878e00aa49a8298ec21db734350018d26c46047d459a682a918c4097844b066f5108e1cc2463c9140f702710c87341db20a06841b8bb4ce8a7300366d605486011229d20a173910049a6bc41301a2204a56062c618040007c4db2b482f042c995029d0d04cc03358120c9140503ab641ca5ca93f0ee40a330d2f153bc201b004389a3c04a442054814c4180a4002504a54204c2ee094780cf0200a2a0c18609a319e9923000312ec80741a8b6690505b0f98f7b4d222d001085499289d8bb048a3050ae80882c20492b118280c60001038c15c5387a49f12c00261938f601812cf41e03d6700648316922838c59232c511c40d976c1e04bc9d006c030c4c1f62cc824a110054c19d0910020ac81a4212058c9c00c02b8a1604ca0532268a880c24301e0138129a5b59b71242f9aa2c62201704212c0310308cd51f8d1320aa4960823353453c88526484750285c0254d630a893020c40624209104622000195008a404e6d22a04b8df886400f9a853cfbee00a08c01c275501c1888a8c70663b939046221cc15c82a0aa541334095a0444802208854a460564013912a10a02795c0d02380ad6a28ba8a084705a70098e2e1961910ce090600712050e108511e3478441218326c9b24b840a35298921bc420053a320db422a089145c08e68e14840328c89870aa00e091052685a803809e4b80260403d2ae214340b18e1284c01c12aa8a20a9006195820072c61807f4eaac74e1513a800142cd720530ec80cd864299090857a81b110cdd565532702a254cd89010919e645ae82201e001f827c53b0219d8006878200522aa1c48351b206ca3fd1003f36cb4106242b0580a076d77203635688610e319030b6502f8014f08f20a4236588819b09b36aa19a4a182401d918c81b44c97d004a1e54af16659c4a6005265849488197a083ce2c65b163d302ef90758d00604cddc47c5c054190155500f415092a1809014e2015da1c1146dc6c38818e6dad2282a441468a96ecc1250afa15c0996c09044e78c02711cc071b18c19b8fc66406401021450f0b44a280096c308121710830cc16610870c602422a1a825ad9249b81c89f14206c02a038538daf824dd80220b04048c11a5d116ca1b48072c6442032a01311e9641c01102de5e7dc571434d5a431846dc1008508651610300c6d0ef007201484a536b53aca804042b429133678e2400c0e6285da78092b2120e302921fe1191d08e523626944050c641e15122851080b244aa0e800a806047820d8e675d58524d11e8052602d4dc098d228118814a077397e07481c06c71e51c21ba621812811204040242080210e12eb0fe6864db61e00601715485e5e31002a806f23c41e200040064c9f114014140c4004911d0730e016e80605a3b5e41a009429c5c413449a0888cb8012c5ca2897fd0f803e3060229b065ab00802a3a06412c3da3af28251d488945c8f551d2988a4861011b443142bc052677d430c198504b111a2c4b2a1b2ee4ca4a175c91c29842162c8f001184429728b380936620220970c85f010ed01b0410e740689584121248410e5047442c887a119481445e0c089380ca1c91a2b8d21cb94612318a408823ea31d358588404cb38a608f06ed3632fb146000922519d04802623030b314ca8cea0019e08c644214a89d85cc004a032146b180108c044ba98a8808201338097ba64f91b0d8e824d280725d40c119d13c10a4cc03420806220c649844ad309d2a4dc57b5da03f00172209b20bb70004840b1f3baf16962848904c5300004c31dc1a302e119608622e314235e589da881ec0d1b1c6020d1635b30c4152e3cb58cb80c6c430c4820558e90c40dd2deb441d431266913a3e00a1acd5ca28813a017a0dc8186c070c29e97004570580489443b27afb2465070024105b3845d53898444482cc4164729897821c4310eb830806b40959202284c007155a042a2463666170513c0608ba7602c6260b10d10851800925140111582e58d20c02870090895116808a44201094051c7a8cb0069dc4a62ec72441240a044b24101640314648a20dda0511090660a9040098618019e8484181371033c248c6f1200894e08dfdaa0124c5a16e107b1100842a4287676a06c280e30e3310a044b82807bc01204559128198c3ad8c4378b9964000e645b9078b20081101880c1ea40134218c90e53b7543006818458b2088f0820261aa40852860c5f42a8897007b0291d19805b802caa40605642400462581b4571f9025082a88308804e1821802417242129228c0bf33c21a888c22fa7034308182d92059f984074e366215d0aa5160a41196148064ea2000928c0259320018806661522b8294438652104030047a350026f0009d23c6888b8201145a27139104492a0e01943c84b0e35051cf81c62024022053054126c0d0c84f0130a400200404440a10cf689004b4e61b89200c002c436002208c43c984b03101618b2014d32691732d30b0886444686b324baa5c6f1b0688d58ac0a75821c3284da2c333091002454810061b35c256618c442b489870822c06ec3913281394db6c582d1c3ad5009f80c4436ab24281241b07481d116321269a35828a604100210c3184e931119d27205401218a9487a1820201040ed5228023234404000a7109ba025825804292d00c073a543b120d5a2a096026194452c900b09340cf05222a032748a28491c52b899826c07006d0308e32431021dc9a141a6303c14900e0254898147c10052821865a066dfb23b8e0844e89e0413095041126418d05e220039e006359062253101c41084aa11441d16857582058b10448671de09600ea100c31010a9cc316d12e187194104c822d9919e034c513090130e90800a5910c8ac0000010618008741220933140bc6300b01c4bcc4402c19c441820405887328858100024f18050d40a05c87bc8ebcf28921c503026410a18a0dd0045a5cd1801cc4e4c11011247066c138218c8e0b9c37e169108455979c096a0422803030118094a6e1b3796118085d80a11342d006d10590804d806480a80a283226873611e41c862d2100220c2222079c010cb58c465b2b18d968085c0f0d2203fe606a03350e4e06c1b1020520260011623110a820380883a262036b0c2047cc02469a12189726508e3043841d406e1292210888c1e4a4220008bcc8c20250b81b04328200b40c80e3eb329b808d0508190098ab203b0ab20b2e049226af61a184222e80671e3dc5800a47600391cc9e615e83625828e75b640062845ea2ae11c2c8036c4418148d91220df411ec1eac2122
private def rightMask : ℕ := 0x68246208011008464041400400884a80401c10800400445004004a0188080021105200400810a88040084802202400090020028900c80042e810a0011302010294048b480030420000101100008802409810241045080000160000094400004820800884011850101c140021008609002011042024e8010402002400040642284100a80000a59021406802406400810c086c24009824c9002100020008250060182000900041210200008100200101080e0c0202000810102400830008e20002304300081612118000040666402004c00002004068080034000001001404200a1a8090080002a2218100100200048800000a000000090001016201119a005c086200008044200540802080c00041800060c0030c014848020c0100000208c9062000219428c0480000009003092000881904021cc042c080000208010000844004802c0f020120102041020a980a40081040000042000008008000400a40000001480e004201a205240600100a000003401004100200b8024c410200090000800a10413a0d002ac00c044922001044903281441160441a0008002402222201262080201060360990420084000464024004800000000412208a21082e3020500406d2108500021148060018080b0480010021105048040034080c18404440020400400226110811000c0040b280640012081289030010044c0028000d20604010c14000011044858000411920008009402400420140048804043080384004002000081410820861110001006046090400634410040304018040140008000070822000412820a00012801a02020a00000500c0c2040148688302528021801a4018a20d10400031502001602102425104a0202051160019008284000003300900800b90000810008840072d8020a8002000300088802210b04001403180800158000220000840242480282000400e283400008001e1813080020001481602800c408700020000042200100010bc001006001040a004c000104140c0401000b4070000003200001a008c210804004020040910020000000310018090008004900044882400b00300242220041080104428000010008001041003d00408000221040c18209220c25004001000002c080620200010620882a6000088102008848055024042210001052081800014406908240209400000082004080000884042a02009108800004084000102400440040000600002100008803205000a118221012000800044080804000018021110090880402000207010505802a00010c10000041280108002410000c5100801110410008082000218401280460c80420280140122110822424026401006000000200d405013000100416006040002009144a02008000014880800221280041280110808338024a2080308a024108100400882040100004032106000040309204840a00000000000010224404208800445900000210211200820000000002106188131228110550100008080498020140400220120000301000900e101000241400e100010108020405140943000488800812028000220000000141004221004282004000100840081902240011a00021000408050020420041016802040080a000000001000100040080290300982208000018012408800000060082040118240080240364880000000000a80110484000030000880044042108808002d11100400b0400208010810006000012001420400200a828f004120620010810408200000180004002a484a04011104000014800118400000000200001000808108220322418080c008080858822003004001800040200000000408040080048800044868908830001101000900248882000048800102010008020c20ca0030892048a020000040a4010c00000808860000300004014010410028048083401301201120470310008140406060100002813088a0840fc2100813600013405102402003400130804a9404002010000200a400c30608802801120280020040200011660810222080060903000220850998020380140005004106008020409044008010c00000000000000421916090b8d40018000106800886010004801c800412000010404400390002040700010002481801c810009010040a070808041008100032041800c400881a80000040032b00080104000881040920020200019000480000010ac0000141080200180801108c000004000020800c84918000c000900011a00000413042141011012040140201004060200401000c07620200010520802488100084004b922209000a07010240080008004000090401834a060540c000c0000104880480200020008010000001004084104061601062006c10801204918700a100048004204001018084410c82210280000000c30e340010d0c10500a000180020200020c2002010100014444670200031005000211000440c001000011020011010a00141a0b10201120800020848900880008010028c1080001001c108050602000104480002100200001000005000330004084000010008860024041008000080c15000004b0000010290c084044002508000622044201c062c3104001c000009205808108201024018084028911e0285882200200002a2004804008040000040190003c9e0ac1160188022540230300020080e020004001500010010910900000806490a02c420022429004020014114000004404002d90a004c880623000640200304004008000240820820047002c102002000c0500088042244a8002000808044100000200104041024002a00000484081054441098091b2024911108b0082002000018081004c00081080910010100108040001103028100802100000402b20c301025300000224600390200210110b03e02000002083046208210600800410284000100410028a810040418008023020000404008a00d0141801020000080500000200a088d00002620184a8000001300000020a00000107044020560a92200106643009c204b448029010021768d010151440000670600200801002010000c92204001132413046a00015000410002800070483108000402081400001c430900010809042800204010128104c600401468490080000020002020c00820000409842040108088004e104060a980008701820028800043031800000064115812100400400909110089028302418409206072009004002030041054418002084006218021800002803002002680301914030420008800000808002080c0241000000000488020952120a018402005004a43000028e0019086001101300480010002122511015880100010146514208004000886045182810000430038e110208820020002001003000023000009640000080240001513211200800403280c0140a0001841840108e100054110000040a08a6000040110400a080200c118084900099800080304000108920244400000080440c008023020431181080000c00840041020124c0800422040404d80600200500608020061805805030050183600a002cc081010184810121600141046020108a001044c0000100042620000005840908202208c401310504201000a042850800808021800214326d2402404608410400818e14a1000000800a00002800060080a000880b0800120003d02203500098c0e24222803004220a03848000c1080002100010054818009445000800600a000002480014488000048201000000081020002800009004880824000200a12088000440002284a04001200048831a038200000128602040112982008018001400040a953401800001006120405050000049120100009001621282000700001220000020080430050010608220000844600090420007c0a6401200206004000004c10100000624c095020408490802c0008000304000000510200913200000812000a0154b02021000000800a602098800000000b08000889c16410072800080303400104920a50040100200b020204480180804300813860a008010800210140002a2000400061042002080000610c01b20120900083460000208190201100800402401280f00002a0043029046282400000200021200180040044024103008c04000a1008000940000094000440400000000829c80403086008902818308000024923063894082102244188d1043818081008202f01050800040000018000424000e01102c000c0280880040600a322300000a852208a80808c0ca2086000000a0081990031004020000310801800280190508012610800881020046122000c8840088000082890000c509008830421010025008800a00000001c800800220b020e402102108100804805808820200041420031088c20001000000d20100320b0008830025000040ca0418000080b0602120c01a120a00225a5000519420208d008004090010a6004280240004c8061001400483b204134008150800c0001212000010404002088180080000050230014004000021800000010900104a00320001040140004001090020422082018000c800a0080000c9044020201900920600000800000808004010001800200402000000600008000a20000182940000000002040288400c680450100007160022008205030060022000008003080010900e0020941086040a2000200980010000008008400c0200000a00001610010008006100410101800001002800405081000006600400110008900041408000042c02320493010420086000000000008010100820081400848940000030001401220020860308000804c2202002810a080410008404e0098000c0000c000080002441801841300788040201410008402c004040040948120460810210d040402208100000c100890140080634410880018061208086040020a024001801200104119001e0002001204118474720004a0102120020880840822001900000100083026080250c0000088004400000a311001c026101004040186104000088400040000800400008001210018a300000002402201012800081008830406484cc80050205002884001000104004120001100000c4200010000106806402200000190508200052000880014821104080a5006000001400041c04022000020241901006988132120010000000884100c00030400a8406004012084101360288202009001041a2801064422844200084080e00060990002004081408006100024202882050043002040e744404220000c00041012c0020014024021000000406000c8030020120100000105024c00020081982081810114449200810031004440006001000e1a00000060800205080004120c800000800b42180860000080d04031400032000807007b120000000282801408401240024000190400000811461801c0001208008030000240040a080010202001508210008200c0181000030000020200800915a00140001a3c000020064081000a248010000042420412010800008c8100010020022225011008c4044414080008046002048000e0021142800000000c081090210010162082080000240345102420800c34100008808331040900a001022008000000003600b2000421420a29800000281421412018080021100010082004244a11002440200090048220010018408801001102942b00c3000800004044000002800104200000903000004100100008100100059804040501621108800580000c72985000004028b04a4040200002444002220004045912191010000610140010804088422420008280000a101008100141000024a20d8200153080ec8080485802424f200000100000248012120c033480180202800204003704011009c0008101801840000343a4812088040041012040945102404a28021e1008000208002200001080200040000090000880100100141148040c0200811104140000043900000000d00401a011020700c000a08a023002002c020804480001008018000240000000804092c07100100514068608080044108132400000c40064030024000040000300810501830001900040000080810409500802011004822492120020e0185000192002000800000d04801140120005300106010002400040080022800c202048100011000e50110080200222208811000e0241110104000400508a01840060511345200940011a0a01900a88004731081008a0382084044a0200200002008041800238042008001000c004402720a802084001401060000962220814030020400004881022080002480a2001031a0431484210002000091006900080000000140410418380900601002c0100c2000000840000200008200000806c2004308400400000a41a1c402621000000400040208208081c20080201066400a0000522401801002100093140008a00020a800040c00181840220d000142100130a02800880000112008028e09100c21420400005a0a100280400810c80810400f801001044402011140050010092040101020020010000000000020100042002000120120004000091c0b0000ca20004091040060001008000834011002f204a020802001220800204118100400200040008001004200002208601c0404100400c21000288800020001605013068000004020802c2000848c38e00064802181000a40020010a040088020801002090c832000091184080000180010222071002008080000200e80522881220103404240005c00040210821100104104100024401c500090000002058102040002801000004100101400520200040100000100000008084002001408e001000081440800c0030001811211206492800021203112b11020084022001000808082108204d006000e8904210000040099c3281003000080580004100000a08004000008000010c44000020000040020180000802030002c0488204301a00020000001085a0000118000823841404014104100f00021414100a0000600310085811641001400000410420861004002520003909420200410824804421120010208001010650028c080020800180ca108102104000404002a00010011a0441180090022000840000c4004028810000802350000009c10900408600458020028d510001250027010244c4410000180010344804020c1200342a019000800a020001100a0000000044001008218889a00c804010600054880042400000940294c0300886800420741881360c6403002200010522900a108020402130000041058001020049806008002108000a2444808284400020008000002182002144096600c60101001001903c004004085003543889090204d80128520101000514600000020801040d006000005105802804804150000940000100004183400000000c004a108100009000800044000404200000114001a0010002e000206000402840d180302500208002002a80902010440a2210001c204983008a88100401011200001244000182000000419c15002c01002000104000310002200005062400000980400090828500100040104123001e624041900048020010004000000300240a0819006422006128900401042000085120000082040000a0000008600200140010802d0080344888cc000c08108094a006202534208c00400020011082249108912000c284000c30459414002100900000051204820ec1010000c2801c4012117010000390800201c80003295048902c080c084302a408000000000182814010840002121100000100808e022090206021841006240014800000220002900808078100817a0a4040104000211004208245c800402c00104042a0000000000c04a202009000080b200990084000201828909480c0200238044002945005004080620010011c4300002218002004460200101000006a000180000a2641000001024c800080a000200440180100000210100442c02004204120000804002600600012026090020210020155000888008262048800612000800423240144120022cc0c28800004c01300000009200c12068022001000807000040000a23443048c00084100a100101000084868028020202104000000100480810010c02020032010012054419c408010809a01002888c022100040300102101602020800422904c220cc000803008809a28842d008c0940008208700400800f02410000008301200050238400320100000488210701110c0004028148020002020a201041a100288006825242010380406480460680121484020100005091010c0280080808040820006088d348100010810114628401500640242080280c4009720443001100001400188078a082214042400024212a0108204e9042100029b3800001091400006804000400000000102008404011200c22000000600069848060020a006050c00002018011020c41000802008510023400200240400002080b8009820092000000841900440c40584104220100200004b082804044224040080a40020000184a1280810060000080004881000850004883280640104309028180804022003030728c002002400600802010006220002000008118012c2040100a80ac80586044020180228113180000240200006402800400200cc004460180000112201400180480418110020b0780f0200104002000119c807806006821218a0c03000015502185200019800501040008000a1100800802218005e08000800a240a1150b000010202a8410a03a0459209020000a810001b1081280008500041c1404842000100200042242021040002440002018000404401080825800220020040a024111130a084180440020019000203041582800540014411009006280240594520022102822904086008118280011451008110440013204808050000049008004005361010004001040000080a0308c00400800440005048c00000100401000000020800000000082840124110082004005000800280d0004022004200400010080090001090000c882000000002000200440021020108080100008a221818201802840806420120400725818000140a06002304000000200200b00841208044822408006229002c26802000880084344026128080084082024002220e000000400a00842a00010014080004104000040700490434080240786340000c380000ac80200622204720800400048020280007480032011206c8014104080c4a848000140109100880000480185070094181000c2100020920410a00006d014808001000030490020100c327008002a0a000c804080006b19d000e0a30101120000250f1002080b03844000000b0146212110104120a421101000060f2084496004010402091284c02000302342480001400409c048002022010020580024400300e80a024505000a43480904400108ca122149000004a0a0803088020418918000000000822400040a18200400004884040005220402c0081000c02000202000250ac80e003901408120801004044004200202991450840604608804080600d09100082a1030c0d584030b40002180c801601010000908204300058455602108001005980200618500058004002000806000110200308b04802001104484150c62250018040c0200010a001010410020c300440002084181201400218181000070010800482080000104180040c10000003041102481600024020901120c1a12414208c100820050e0500080428024090142000a0020004c400a0126080188000000010904c0800000408000a00400000041800000001a00001100040007644000042080044810040002014000054100014009021222101000980840101a200488084122301080c004480926004028a40100012004a020011410442804108a0200420c010800820000002090740880028001000900310000400c42809104208802844014283800004600e104420004202b00010823008012000088408e20c0200000160001001881000801020401108d084282000000660000200040221310200810004821038902000260040104a090308810a0800044104210800058e004808001c8c000025040080208470000000c00021204000041c0802480040080000008208004002060000180001028030000800080041c120044102805300126010210208498840110080000104280042501800100000009060100001110342a20a000210200020008311c0041000020994584230600403220c10088020340000090214001020080040a1410002021840002000f0e150400000400820989000000004209090009020482026000108a800000604000011050c82802000080100002000402e00002000022000008640000110318c8402000280a023084e09260024092400100000c00000600102000641601000802001010870006008005106100200c009003210b0080001420080c0846a000c01482ac3320200102400c052015012c20e0800190420a00101010a012582c8335428001802102604e800282428802340a2042021080880024206000a500220009401c01881040a804004048180300089c180200400008180200004020c00440083010905060010109040200280483400084041410201128894a8005803040801200a1800810203000400084509003a8104d402162000a080900101940040800100201010881000401205c01c0203008001041e161e19200008900820003980002402800220102207240102cc200c3007349094802d201000040004a00a010402048e03000409100040014108301084121808480040c2425002aa000700280800008804a381220000000000919108000014341818544004489300649060002020880444000008c3000108a0020000080802605400d01000058310000741b03100a004200208191041070800451091900010020208a00c20c40430414862012800608121c00a0010028004002a01801011406050116004040240000003845710040100600201c000104c00801110880010044120a00110000080408a880622006c800200008621308c411020880800a0008101220418040200803001c4191010b300080002a40009010064080002e01000004602240420000010220001400400c08040a6420000ac010004020860371109000100514104047800280840809a04040000800000050000080064086a00080400180002a00d41030092102085900084000401862810329100602811080422423e202000002002027200602000c02000400826018080000201012034062c012014068822220020a00002400a0102b0422104a01986880080901210450210a00101845140080001006001008400000000008841100c000604212092420a24a100081a290c024400018009605412002c8490000100000900100e10003040c20440020040881091306018060600203401a28008200410000403200020180088004002282020000e0010019290800081802c0006410220050200029400180004801480901030401048144120845049023211801040800080204044060002840a848cc40800c9002000014120010c040288044680400050248000190901148000042416c440012ca0a04080004108004c008400004c4001000442058204a2008000008202840001004001180001100420000020708000050020005408888020000040000060008608100004340090804007602000180008601010a850400041020210080000002808848c002109a0010000008042a084400401041919241101140110826044000403c8041094a10000033002c2018c32078c1000080800008600310002cc1241000110410800a02c09804200000000008c002005120002880441212010000a00014018a08040400810000000705006417008001c0020310884020580024040040881800008c0800102038000104010800081020b003000d04200510000812000144484810019284002610000600708104800401048080020080141c224400003004900812080044901020400040000124101002000000e00e180200000004800c82202c08950010200020002080801001201006e04e000208408000c40010105458040800158854042000099106040082200a100000320815480046008002010409002030403041000440000004008223040080020114100000004408000412b205010008000000000200134208928400124503004000030e0080040089001410900060e400001000822050000080484006080080421008402c00a00087800420120081840011020009843021440000260c200480048041000080000819240000020809024832004010404a010110a2e002c4400c00000010031000000182846484820800000050002858044000000808001800004100048428006100009000410000800c4000c7080002180014b80250402480167018502004004118903000803124004040018010800c01483006000000804000e019080a4880004300080004010a00010a400010208081c20c8100811a00804002000686000041820008c00041020008a216080006007100004403030000046880000920620018020108006826018600080800e00323008102002004059800102440001200100c880200186822c01482000cae402000889015444001015100820842020300048000a16410000423804002084840203148004480840a158890104084910a02808c608060000020a000120000044005000681009202c04801244084820801498b000a0010011120a04000008002111600c20602000440102080818cc241050106508002000000000008ca000000100040020a8310098428200005001024220100240804404000c001810409286130002000810603004000a41680000142802c002130c01200120980080208504080018b00031410240480a00a0000000080063080081200200201ca020000210010648080060115001000052000018000009422000020000040010a190006400130154182540c08381044124108cc10400c0080810080840000200422000040660000080100304001044020220040000980088622109808090501020010090400300410ac062400480c80851052020004005024021100a8800000020c82004040000001084004408210001200000090319260008000488020ea0000001a1201120810028c00060300000c8008d86000089940882844021002084420120480504040006044000500240018100500400105011014801020101040144a6280082080810080a01001c4080030120000580022109a0002830440400002046312500100882002421800008000322004000220000042c0082809050030a4a840011581a48ca408090000500a80042408008d60089c500100844108110048000260027800000000012059220c0018084101200028000204028c100011c18001000008040840840a2504004140004c004012100001900220825880000210510440060c0228f3080232200000108200288618030010a4018808008000201a400024400000040004841082982008422200802506410a00040284110240102043900000002381001201981088000940880040060002440014400000001000010208000020000200980210001205000048c900061045080820424304080050250004011044c029102006808174004610012204c431111020180051124400190220436888a0000060000988060020002084001064201880200042086b0442004a200002020000002012404088111681020010081040004822254428006801500100000000200040401000449240040002001221022200024800002020101004000000020000200804400280400c40209091100809414004400c0c484c020008340c2083030208c02c00803220801c0000800013c0804020300616c002080200a00200042046000000000641891044840607900080100820860010000822200001114e046845040800000c0324e043400020048810200448420b140009046c0000020103360046110008000802001040482002200009981445420a14120448a001412280906020042030705c10044900841400000100858c0002a1400000800c8a011a00400003400e0400000001189004122808100801840004220000094a00c1400900088010085400440044096000a8000608024020520189023908601802048008a804040a02202800100180c0000004400d982100090010e000300508840481001081c0050200401230002040006880020018200103884004100015402000000a400800c20400201900010080420000050005d028800000040101205000022c0023040040011000090280010201c0a024400000004020c0849000001110000e000238a00000040080088001400830801100940009341440081001011a0881742200000124200410020908021ab4221012614800503004004040440314310008000000508011080400240830248048018885448a4605500300c820040020180820014002418884000080000000092140021018d00040042891004004002410800000044028218420001409080a42c0020240c14400100460181009912020088800000d82c210313044121b600010401158408b0404820002581984800512001812020000004050210802405220010842000104110804c0400286b441042800012800080d0030062700201100008000c00440a41300188024800000040414000400002584702000a0080082100400021100020100a00000040100002010100020002644288048000d1040340808340a005014002901320c0122000010000288806402c218c4210000000200ae4c2000000006081200010d08008040091006202400012a800d20000001c0802414010040041043882000030080002b083400c04200c44001102000081802028108002a01040082000200090a00410c280003488c2400010a08040600b010008806429802101418000200380984042684300008b0480100014104200314000100402c2580000005001c082040000c4cab440800100824e001a400811a04102200860046004801044608c024010042d604040004001242000000200000402300a00008060000154400020020010105044080305800220000240004008810029260a4809840020008a02820883111100400010140a5028801841028800824a00120480221010000810080000040018200200480002001a1009060401000000048182100000c912202084080090040c100400140000088001000009000801884251040804640609411116880801009222300131600b012000000a000208900c030041200840943080000583040109074c205e01004000010005800800108200a2000900004100280020410820005001021000880008800000c50824002000200100020d210200c0020258408202108000080a0420098044880090084000008800800018c2c0d40c01062a74804c243103100100a0440c210180008809060511118100000003000400842142028800040020400802a0188048010850014420001000004c044a50c08020f140060610800500001c10400005000099000820003240203100221441900010800000160004060000000008408a020a001000000081810001a80080242008014a10540012000000020710021000a0003140400402091003a080000b10211004c00040380100604201400000080102890081080010048410180082040002000009a31040808004440000024880c002482100b20c0a402000204024040204800801000464201102101210c1000840000200004900c4caa18000820490020803080040000410008000c0040262148402000002080841880000025200400260021001600002000030000432c001481002822b4100098600032102009a2c000004240020412222000314482c8000080130c1c02a00800800a00540a20230000008044400000020004401000080800910984a0014210e80008409c40104084090244000010020042985005410f08012228611080a2801402008780404058502810408088218806001c00c09208c0020010024449402004210330001200240801490008002a200038200804090842043c1080890a041c80212800c80064182101048200818710400040000841906200001491e1220100002600a80180400080032084281001082004c1004c02002011820422085101a0026004a3960400102900010c0002801008410660400001001000c1008400030102200104082021268830028840114001090000800040610020c1024400001120000601048200c08820010058003900003200a80241484004d184000c054000064500410002480854400018400418606201041002808400410200150e401210050000031060280000804002001002006088800181101000120040008610004038001024102808420100081a4490503c010022410a0800340188010c022040c040900451400220209020028040420010c02082002a00482004500020021000262f070506802000828205102008065068800801000010014000062020a040200c0104200c06288010068026012008a12008000020049002180082010080040004a1805420000421ac13804000104904240821004022200304080c28a0002311000048040a200818010b090049020004004309c0402a00824008200005009010640001040802680008400800e48604801003082044001301008880049041111204010001820208600200000882080e001c00150012a20219024200046000800800204001200090000004116002408300129080c338008001246710000000059008820000000069007080a1004000940010200a0804c00000000100080000d0020000106020041800402020020122008080807410100422400221042400400204000202201400000000400159200010100000009106003805401616a0093000a180800402060222019401002400d024060810400000c005140104000012ae10020400021040200d8018080c62c10802000091880201181528030020040048110483110200000d006000040002002412a10410128002080040144020803080180710004808110203101082000044001004c40c82043080060484804260c1228c00300000100020051840000000004500000200e13010008000400404020210110040b0108e005224010011408912020182d3a00130c4924004170800020811000c2b0040040080c40228120404010223001001282406221200040a000000c248008244020000800400004080000000020c708410840522000810982854000020018800f0310150008e02401801801042300102f44002a801028004d02460002100009446080500808901b2120000008024010000204b1608012800084007101008204000c123110d0000ec020008001a0800060048240a03200011940100021104318400600012304200104130e000008200240811c4140080050190080000b0048004430028084e90a0200001340288041460814110224013002803080c044081445041182240804099020410000102004020150210200c0000910000200c0c010000c0000024004001c0018000400020ce2000086100180024084a10000480010210000000600012000014b0880041410498830004180404214001900200a01200401600000420a00010088000000000842004201310200824000000c08820108300298000100c200009400406f22a080a0000029860190ca000000010000d0220080110008320070404140001040340812289200401010440180802048111400040800004c4c0840040290c1c0088020608004a000020c13080062203809004106400c10500988c204420c10c1042220121850408626003000b80020020010000412a02401a0a100080093008808000280040100000010912020010440100020c8101d0000d80410a2512800801044206110800ac182008100000021491801882824090000902000000432002568001408001050c800040020210b0000090008004820002000808100800110800028048843800004081488430008852062020008800026210000000c48000b00024c90020030100000804000003000806c04a10008800040000202001104c4c00004882002252200920c418437018c0104000b05d08200452032d9600080880801242100204008000028011100200000480424241104449a10000012180060000008208204608004000044102002088080012080024000010001600008050000204a05005008020200a008824010208020c020460400209100126a240808180d40000200004000210061084000004001300018080510000128004308080001400300400800882c229200008800181e000020041c3940120048201080100884c040400211c00000084204012000141042c031001026011000800114606240002600402009890081008820105e288580840800004800182018212101250018414a0004210120000002080140010448001000112000062002a10104800000180101c00080000024090018000f11042100840013404400000010030d099240820080028002004310401002c0f1288800560000090000404200008000640c4c08209040890800a6488200040000701900801080842008100000c00850460084144012118402000050260008400092011081040818008060409c4032480000d8448204c0208200200780214400da0588000140102414020200a2000002c000000064210818100082250100840114188024804800c001009b080c808002510a00c082a11700c0021014324008509a4a05480100908a21100003100827260800129c200a0011a000a020220d005c05802002000506000000490100500420000200450030a84508a80a00044910001888010200100000040000441890962e00a20d0084401806008106c08000000020040040120280108224010009000001100140000c8824004080086400404211800c80201e400400040000218830810000412804044010890505909400040200964008006c0021884810004000188000a2700102000008086a4002040003100c180284004003011010080e801000c200c00010c00100048001050100140800880289001004200700200010000000180c89200000000000b100240900000880cc91022500042105a0002240000004010400087400c00020002200022200000010522c018800a042404d100280250141010044600907000204c02520221004200260210010030008a04000142100c28008510510406040060858204042020c10440c4805102000334c20030808000802308ae480c0000006100400074010800142012460320021800c4180084a00000832c0800080206300090e8586ac800002854060004010200e106050042404c0003580080008021a01c02894904148020004100070c2000288b001104b80504000d0004000a8400182000020400230042114c2108101000981416028001029200484000020000004cc800080112d010310000080c28000201040204086090000023152040480000514020401401402820220600110000904432001485a8080000a48030060a0211a206082040014400000e0402404024041301400800042041048084021829409100002212091140000600c000044022020040000840200408100440c14807039002000110241c04c508801228980040010824100a04028002086048002242000900000220010040041020802200404420410800802210440202010410500009100280003040208000042600010108000000101003020d040009c04844401201000c868c02006000818200090600202c2000882150210a000810608810869018a000010408002019202159218623011009542001000100c8842000080198800040200044340250100000201000a2010282000084000ac000042c942480080180304090000090040a0402040024490200900240000100218726809411004800800080120100802021242082244000201804211c14a01010240802080032108000020021000080241880005000802251001830202028026401002c010030400800080d0040700c2040049500d048302419000280490a226000004068400918184044029b4621088100110c400020012081422800000080010402c00500800010a11000000201088a42c00c180870009010180200104c8db05308808601240807414100000202019924005105011000080400000111200008201500182002000205b210004002000c009c8051006008008402224a010a0046002008454600044080061c9000411208900c100041000000880000010150048000030022040400480208020d0062884202016430a100209888e100011611301c6101008a1020800280249090034020160410042401080100240610960020800e260001000802841410205100408258013100000000011310954cc000040210418800c6002049010900900000240002001200010006300019820060046883002008000500a340008002902e1000040d1001841124480200192821b104049888810002000110300006808c028002a000a00400a88400015481250000d510020080100400000006033048166b0080a206200000550a0880009001a0810096048024881102008011091100020200110000880200210007c80098000400200080063011044020300020000821042c0001810038120004a800000017804228420008b08404a000e00302612be81820810409020003400101100010620186080c080f80040382a242045081458841000544a009a008a1e2040080810008004001000060000401022e82010511400010c1808080000810040108040201000900400009a00067087108d1020001400087200001600003c40000020000040210010110080840001140000008201018148040022048852088010000008221800a000028804802200300a00012800010c810800520121010304005200301081186a00401804400841022400008100200000088084000098a0435400004213244400221054080010011840090214c719210a014400015000b0484986400344090c403202000260040006080020802104420006400c1048020110858001001112100808040200040100080134c15400000802020804c00020140388cb200010185a00186000280020000168020000910503514400240220001088bc0080403020000040064022080000101000670122060100005a0a008202408100801004084112001418000080028000c20400003000a00a0000081005006001109a2880002392002088060100000065000801480500184810008010448002004508c0160000090080000020032421004800084280342a0942803081900004200a0000804328004100b008034c1025002504204820082c06062a01082000482f00010020c0812402026000281098400980804a0a10819501c1418000000400000032080004730000840900480104b209000092040130000000a00a304810c0000c104020201c0010190009408521000009004001c8007881880220400a004000000020104200008a0020042807002000106120200800104a91080009b1a452204222003088040082102000048100209840860030040142089090010080401211000400001041000008d00000024940208690b4c180c000600a00100000022120008000a210900011208002001000c420a380a10200b42400010b81cc200001a0201946030420100088060120080800002411018202462448308011400000240000105804202040000008001001400480000203800000000400011040802840614a888782c00620008110000042042060002200010a148c0040410050004080000011862802002000093a4158018084a9000400705002004804001a105a800602c2050091800402646800004801014110000c2206010208000040190a2c05881003400e104204800c03900000008008008310680068008001803008910010021800582a410c200210400404824c0000509002850880d068042406023000a889000000a18000a004081000800d0080114081010062a10600080b0854a4804800065004110120cd031001300005052c312201860845420808c20684204150130051010d000020904a0048201810080428100508402408100024080823040508b00204b000e2011047814005880080000d02600ab080000109280200c82800005001100080800a02c80441004101228088181010c105000005101381000000031000000208c00002120902821802008090520a1021001000090211020026100040010188100a0864004029001252200050068400440006000084e2a20841804c0e649822e040014000010040040400000080105011400141020d25804100404000d000100d084050101200322080028062180000200470048c02023485080000000a4401800500041202101244a001008200c0780080000000020042000006040220109080400411c280200812000040004000000204001000100811040840020600014000000040808202880100c3008083001000003000807800401b01280000000204002004081968800004080003100030820850a2043000120c01a040000814410920b10010008200512001420406802700008000090010420240010108088204002081a008004c00c01000c061002000480200c171001002800800600c040104000b018000080102202181018280000019800204900188014906145000141848a1110000281c043184010005818000a62a2098408021498803200514058100c00024a40020c41000012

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
    ((hi : List ℕ).foldr step seed)[6]?.getD 0).testBit (755367936+i))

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
    ((hi : List ℕ).foldr step seed)[6]?.getD 0).testBit (755367936+i))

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
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
    ((hi : List ℕ).foldr step seed)[6]?.getD 0).testBit (755367936+i))
  have l := left lo hi lowFixed highFixed i inside
  have r := right lo hi lowFixed highFixed i inside
  rw [←intervalCanonical 0 48930558 755499007 3 lo hi (755367936+i)] at l
  rw [←intervalCanonical 48930558 97860926 755499007 3 lo hi (755367936+i)] at r
  rw [cover,Nat.testBit_lor,l,r,←R87SeedPartition.intervalBranchJoin 0 48930558 97860926
      755499007 3 lo hi (755367936+i) (by omega) (by omega) (by omega),
      intervalCanonical]

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
