import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
import Mathlib.Tactic
import Mathlib.Tactic.Eval
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ModEq
namespace FourthQuotientCount
open Finset

def Reach (w : ℕ → ℕ) (P : Finset ℕ) (k q : ℕ) :=
  ∃ s ⊆ P, s.card = k ∧ ∑ i ∈ s, w i = q

theorem sum_scale (P : Finset ℕ) (ok : ∀ p ∈ P, p^4 = 240*(p^4/240)+1) :
    (∑ p ∈ P, p^4) = 240*(∑ p ∈ P, p^4/240)+P.card := by
  calc
    _ = ∑ p ∈ P, (240*(p^4/240)+1) := Finset.sum_congr rfl ok
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp

theorem reflect_sum {P : Finset ℕ} {k q : ℕ} (ok : ∀ p ∈ P, p^4 = 240*(p^4/240)+1) :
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

theorem reach_step {w : ℕ → ℕ} {P : Finset ℕ} {p k q : ℕ} (fresh : p ∉ P) :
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

theorem empty_card {w : ℕ → ℕ} {P : Finset ℕ} {q : ℕ} : Reach w P 0 q ↔ q=0 := by
  constructor
  · rintro ⟨s,_,hk,hw⟩
    have hz : s=∅ := Finset.card_eq_zero.mp hk
    simpa [hz] using hw.symm
  · rintro rfl
    exact ⟨∅, by simp, by simp, by simp⟩

end FourthQuotientCount

namespace FourthQuotientCount
open Finset

def lookup (table : List ℕ) (k : ℕ) := table[k]?.getD 0

def trim (v cap : ℕ) : ℕ := if v.log2 ≤ cap then v else v % (1 <<< (cap+1))

theorem trim_bit (v cap q : ℕ) (le : q ≤ cap) : (trim v cap).testBit q = v.testBit q := by
  unfold trim
  split
  · rfl
  · simp [Nat.one_shiftLeft, Nat.testBit_mod_two_pow, show q < cap+1 by omega]

def newCell (cap d : ℕ) (old : List ℕ) : ℕ → ℕ
  | 0 => lookup old 0
  | k+1 => if d ≤ cap then lookup old (k+1) ||| ((trim (lookup old k) (cap-d)) <<< d)
            else lookup old (k+1)

def advance (C H d : ℕ) (old : List ℕ) : List ℕ :=
  (List.range (C+1)).map (newCell H d old)

def ExactRows (w : ℕ → ℕ) (P : Finset ℕ) (C H : ℕ) (old : List ℕ) : Prop :=
  ∀ k q, k ≤ C → q ≤ H → ((lookup old k).testBit q = true ↔ Reach w P k q)

theorem start_exact (w : ℕ → ℕ) (C H : ℕ) : ExactRows w ∅ C H [1] := by
  intro k q _ _
  cases k with
  | zero => simp [lookup,empty_card,Nat.testBit_one_eq_true_iff_self_eq_zero]
  | succ k =>
    simp only [lookup, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_none,
      Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨s,sub,sz,_⟩
    have eq := Finset.subset_empty.mp sub
    simp [eq] at sz

theorem advance_exact {w : ℕ → ℕ} {P : Finset ℕ} {C H p : ℕ} {old : List ℕ}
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
def strictRows {α : Type} : List ℕ → (List ℕ → α) → α
  | [], done => done []
  | v::tail, done => match v with
    | 0 => strictRows tail (fun rest => done (0::rest))
    | pred+1 => strictRows tail (fun rest => done ((pred+1)::rest))

theorem strictRows_eq {α : Type} (values : List ℕ) (done : List ℕ → α) : strictRows values done = done values := by
  induction values generalizing done with
  | nil => rfl
  | cons v tail ih => cases v <;> simp only [strictRows,ih]

def tables (w : ℕ → ℕ) (C H : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | n+1 => strictRows (tables w C H n) (advance C H (w n))

theorem tables_exact (w : ℕ → ℕ) (C H n : ℕ) : ExactRows w (range n) C H (tables w C H n) := by
  induction n with
  | zero => simpa [tables] using start_exact w C H
  | succ n ih =>
    rw [Finset.range_add_one,tables,strictRows_eq]
    exact advance_exact ih (by simp)

def fullMask (v lo hi : ℕ) : Bool := decide ((v >>> lo) % (1 <<< (hi+1-lo)) = (1 <<< (hi+1-lo))-1)

theorem fullMask_sound {v lo hi : ℕ} (check : fullMask v lo hi = true) :
    ∀ q, lo ≤ q → q ≤ hi → v.testBit q = true := by
  intro q h₁ h₂
  have m := of_decide_eq_true check
  simp only [Nat.one_shiftLeft] at m
  have bit := congrArg (fun x : ℕ => x.testBit (q-lo)) m
  have lt : q-lo < hi+1-lo := by omega
  have eq : lo+(q-lo)=q := by omega
  simpa [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,lt,eq] using bit

end FourthQuotientCount

namespace FourthRep
open Finset
open Finset

abbrev B : ℕ := 340250525752

def primes (n : ℕ) : Finset ℕ := (range n).filter (fun p => 7 ≤ p ∧ p.Prime)
def offsets : Finset ℕ := {0,16,81,97,625,641,706,722}
def weight (p : ℕ) : ℕ := p^4/240

def BRep (m : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime) ∧ m = ∑ p ∈ s, p^4

def Reach (k q : ℕ) : Prop :=
  ∃ s ⊆ primes 764, s.card=k ∧ (∑ p ∈ s, weight p) = q

theorem minimum_sum (A T : Finset ℕ) (w : ℕ → ℕ) (cap : ℕ)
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

def countVal (p : ℕ) := if 7 ≤ p ∧ p.Prime then 1 else 0
def powVal (p : ℕ) := if 7 ≤ p ∧ p.Prime then p^4 else 0


theorem chunk0 : (∑ i ∈ range 16, countVal (0+i))=3 ∧ (∑ i ∈ range 16, powVal (0+i))=45603 := by decide +kernel

theorem front16 : (∑ i ∈ range 16, countVal i)=3 ∧ (∑ i ∈ range 16, powVal i)=45603 := by simpa using chunk0

theorem chunk16 : (∑ i ∈ range 16, countVal (16+i))=5 ∧ (∑ i ∈ range 16, powVal (16+i))=2124485 := by decide +kernel

theorem front32 : (∑ i ∈ range 32, countVal i)=8 ∧ (∑ i ∈ range 32, powVal i)=2170088 := by
  change (∑ i ∈ range (16+16), countVal i)=8 ∧ (∑ i ∈ range (16+16), powVal i)=2170088
  rw [sum_range_add,sum_range_add,front16.1,front16.2,chunk16.1,chunk16.2]
  decide

theorem chunk32 : (∑ i ∈ range 16, countVal (32+i))=4 ∧ (∑ i ∈ range 16, powVal (32+i))=12998404 := by decide +kernel

theorem front48 : (∑ i ∈ range 48, countVal i)=12 ∧ (∑ i ∈ range 48, powVal i)=15168492 := by
  change (∑ i ∈ range (32+16), countVal i)=12 ∧ (∑ i ∈ range (32+16), powVal i)=15168492
  rw [sum_range_add,sum_range_add,front32.1,front32.2,chunk32.1,chunk32.2]
  decide

theorem chunk48 : (∑ i ∈ range 16, countVal (48+i))=3 ∧ (∑ i ∈ range 16, powVal (48+i))=33853683 := by decide +kernel

theorem front64 : (∑ i ∈ range 64, countVal i)=15 ∧ (∑ i ∈ range 64, powVal i)=49022175 := by
  change (∑ i ∈ range (48+16), countVal i)=15 ∧ (∑ i ∈ range (48+16), powVal i)=49022175
  rw [sum_range_add,sum_range_add,front48.1,front48.2,chunk48.1,chunk48.2]
  decide

theorem chunk64 : (∑ i ∈ range 16, countVal (64+i))=4 ∧ (∑ i ∈ range 16, powVal (64+i))=112911124 := by decide +kernel

theorem front80 : (∑ i ∈ range 80, countVal i)=19 ∧ (∑ i ∈ range 80, powVal i)=161933299 := by
  change (∑ i ∈ range (64+16), countVal i)=19 ∧ (∑ i ∈ range (64+16), powVal i)=161933299
  rw [sum_range_add,sum_range_add,front64.1,front64.2,chunk64.1,chunk64.2]
  decide

theorem chunk80 : (∑ i ∈ range 16, countVal (80+i))=2 ∧ (∑ i ∈ range 16, powVal (80+i))=110200562 := by decide +kernel

theorem front96 : (∑ i ∈ range 96, countVal i)=21 ∧ (∑ i ∈ range 96, powVal i)=272133861 := by
  change (∑ i ∈ range (80+16), countVal i)=21 ∧ (∑ i ∈ range (80+16), powVal i)=272133861
  rw [sum_range_add,sum_range_add,front80.1,front80.2,chunk80.1,chunk80.2]
  decide

theorem chunk96 : (∑ i ∈ range 16, countVal (96+i))=5 ∧ (∑ i ∈ range 16, powVal (96+i))=577378325 := by decide +kernel

theorem front112 : (∑ i ∈ range 112, countVal i)=26 ∧ (∑ i ∈ range 112, powVal i)=849512186 := by
  change (∑ i ∈ range (96+16), countVal i)=26 ∧ (∑ i ∈ range (96+16), powVal i)=849512186
  rw [sum_range_add,sum_range_add,front96.1,front96.2,chunk96.1,chunk96.2]
  decide

theorem chunk112 : (∑ i ∈ range 16, countVal (112+i))=2 ∧ (∑ i ∈ range 16, powVal (112+i))=423192002 := by decide +kernel


end FourthRep

namespace FourthRep
open Finset
theorem front128 : (∑ i ∈ range 128, countVal i)=28 ∧ (∑ i ∈ range 128, powVal i)=1272704188 := by
  change (∑ i ∈ range (112+16), countVal i)=28 ∧ (∑ i ∈ range (112+16), powVal i)=1272704188
  rw [sum_range_add,sum_range_add,front112.1,front112.2,chunk112.1,chunk112.2]
  decide

theorem chunk128 : (∑ i ∈ range 16, countVal (128+i))=3 ∧ (∑ i ∈ range 16, powVal (128+i))=1020076323 := by decide +kernel

theorem front144 : (∑ i ∈ range 144, countVal i)=31 ∧ (∑ i ∈ range 144, powVal i)=2292780511 := by
  change (∑ i ∈ range (128+16), countVal i)=31 ∧ (∑ i ∈ range (128+16), powVal i)=2292780511
  rw [sum_range_add,sum_range_add,front128.1,front128.2,chunk128.1,chunk128.2]
  decide

theorem chunk144 : (∑ i ∈ range 16, countVal (144+i))=3 ∧ (∑ i ∈ range 16, powVal (144+i))=1620343203 := by decide +kernel

theorem front160 : (∑ i ∈ range 160, countVal i)=34 ∧ (∑ i ∈ range 160, powVal i)=3913123714 := by
  change (∑ i ∈ range (144+16), countVal i)=34 ∧ (∑ i ∈ range (144+16), powVal i)=3913123714
  rw [sum_range_add,sum_range_add,front144.1,front144.2,chunk144.1,chunk144.2]
  decide

theorem chunk160 : (∑ i ∈ range 16, countVal (160+i))=3 ∧ (∑ i ∈ range 16, powVal (160+i))=2379453123 := by decide +kernel

theorem front176 : (∑ i ∈ range 176, countVal i)=37 ∧ (∑ i ∈ range 176, powVal i)=6292576837 := by
  change (∑ i ∈ range (160+16), countVal i)=37 ∧ (∑ i ∈ range (160+16), powVal i)=6292576837
  rw [sum_range_add,sum_range_add,front160.1,front160.2,chunk160.1,chunk160.2]
  decide

theorem chunk176 : (∑ i ∈ range 16, countVal (176+i))=3 ∧ (∑ i ∈ range 16, powVal (176+i))=3430772163 := by decide +kernel

theorem front192 : (∑ i ∈ range 192, countVal i)=40 ∧ (∑ i ∈ range 192, powVal i)=9723349000 := by
  change (∑ i ∈ range (176+16), countVal i)=40 ∧ (∑ i ∈ range (176+16), powVal i)=9723349000
  rw [sum_range_add,sum_range_add,front176.1,front176.2,chunk176.1,chunk176.2]
  decide

theorem chunk192 : (∑ i ∈ range 16, countVal (192+i))=3 ∧ (∑ i ∈ range 16, powVal (192+i))=4461865683 := by decide +kernel

theorem front208 : (∑ i ∈ range 208, countVal i)=43 ∧ (∑ i ∈ range 208, powVal i)=14185214683 := by
  change (∑ i ∈ range (192+16), countVal i)=43 ∧ (∑ i ∈ range (192+16), powVal i)=14185214683
  rw [sum_range_add,sum_range_add,front192.1,front192.2,chunk192.1,chunk192.2]
  decide

theorem chunk208 : (∑ i ∈ range 16, countVal (208+i))=2 ∧ (∑ i ∈ range 16, powVal (208+i))=4455092882 := by decide +kernel

theorem front224 : (∑ i ∈ range 224, countVal i)=45 ∧ (∑ i ∈ range 224, powVal i)=18640307565 := by
  change (∑ i ∈ range (208+16), countVal i)=45 ∧ (∑ i ∈ range (208+16), powVal i)=18640307565
  rw [sum_range_add,sum_range_add,front208.1,front208.2,chunk208.1,chunk208.2]
  decide

theorem chunk224 : (∑ i ∈ range 16, countVal (224+i))=4 ∧ (∑ i ∈ range 16, powVal (224+i))=11615400484 := by decide +kernel

theorem front240 : (∑ i ∈ range 240, countVal i)=49 ∧ (∑ i ∈ range 240, powVal i)=30255708049 := by
  change (∑ i ∈ range (224+16), countVal i)=49 ∧ (∑ i ∈ range (224+16), powVal i)=30255708049
  rw [sum_range_add,sum_range_add,front224.1,front224.2,chunk224.1,chunk224.2]
  decide

theorem chunk240 : (∑ i ∈ range 16, countVal (240+i))=2 ∧ (∑ i ∈ range 16, powVal (240+i))=7342528562 := by decide +kernel


end FourthRep

namespace FourthRep
open Finset
theorem front256 : (∑ i ∈ range 256, countVal i)=51 ∧ (∑ i ∈ range 256, powVal i)=37598236611 := by
  change (∑ i ∈ range (240+16), countVal i)=51 ∧ (∑ i ∈ range (240+16), powVal i)=37598236611
  rw [sum_range_add,sum_range_add,front240.1,front240.2,chunk240.1,chunk240.2]
  decide

theorem chunk256 : (∑ i ∈ range 16, countVal (256+i))=4 ∧ (∑ i ∈ range 16, powVal (256+i))=19776515764 := by decide +kernel

theorem front272 : (∑ i ∈ range 272, countVal i)=55 ∧ (∑ i ∈ range 272, powVal i)=57374752375 := by
  change (∑ i ∈ range (256+16), countVal i)=55 ∧ (∑ i ∈ range (256+16), powVal i)=57374752375
  rw [sum_range_add,sum_range_add,front256.1,front256.2,chunk256.1,chunk256.2]
  decide

theorem chunk272 : (∑ i ∈ range 16, countVal (272+i))=3 ∧ (∑ i ∈ range 16, powVal (272+i))=18536426883 := by decide +kernel

theorem front288 : (∑ i ∈ range 288, countVal i)=58 ∧ (∑ i ∈ range 288, powVal i)=75911179258 := by
  change (∑ i ∈ range (272+16), countVal i)=58 ∧ (∑ i ∈ range (272+16), powVal i)=75911179258
  rw [sum_range_add,sum_range_add,front272.1,front272.2,chunk272.1,chunk272.2]
  decide

theorem chunk288 : (∑ i ∈ range 16, countVal (288+i))=1 ∧ (∑ i ∈ range 16, powVal (288+i))=7370050801 := by decide +kernel

theorem front304 : (∑ i ∈ range 304, countVal i)=59 ∧ (∑ i ∈ range 304, powVal i)=83281230059 := by
  change (∑ i ∈ range (288+16), countVal i)=59 ∧ (∑ i ∈ range (288+16), powVal i)=83281230059
  rw [sum_range_add,sum_range_add,front288.1,front288.2,chunk288.1,chunk288.2]
  decide

theorem chunk304 : (∑ i ∈ range 16, countVal (304+i))=4 ∧ (∑ i ∈ range 16, powVal (304+i))=37933789924 := by decide +kernel

theorem front320 : (∑ i ∈ range 320, countVal i)=63 ∧ (∑ i ∈ range 320, powVal i)=121215019983 := by
  change (∑ i ∈ range (304+16), countVal i)=63 ∧ (∑ i ∈ range (304+16), powVal i)=121215019983
  rw [sum_range_add,sum_range_add,front304.1,front304.2,chunk304.1,chunk304.2]
  decide

theorem chunk320 : (∑ i ∈ range 16, countVal (320+i))=1 ∧ (∑ i ∈ range 16, powVal (320+i))=12003612721 := by decide +kernel

theorem front336 : (∑ i ∈ range 336, countVal i)=64 ∧ (∑ i ∈ range 336, powVal i)=133218632704 := by
  change (∑ i ∈ range (320+16), countVal i)=64 ∧ (∑ i ∈ range (320+16), powVal i)=133218632704
  rw [sum_range_add,sum_range_add,front320.1,front320.2,chunk320.1,chunk320.2]
  decide

theorem chunk336 : (∑ i ∈ range 16, countVal (336+i))=3 ∧ (∑ i ∈ range 16, powVal (336+i))=42231728643 := by decide +kernel

theorem front352 : (∑ i ∈ range 352, countVal i)=67 ∧ (∑ i ∈ range 352, powVal i)=175450361347 := by
  change (∑ i ∈ range (336+16), countVal i)=67 ∧ (∑ i ∈ range (336+16), powVal i)=175450361347
  rw [sum_range_add,sum_range_add,front336.1,front336.2,chunk336.1,chunk336.2]
  decide

theorem chunk352 : (∑ i ∈ range 16, countVal (352+i))=3 ∧ (∑ i ∈ range 16, powVal (352+i))=50278841763 := by decide +kernel

theorem front368 : (∑ i ∈ range 368, countVal i)=70 ∧ (∑ i ∈ range 368, powVal i)=225729203110 := by
  change (∑ i ∈ range (352+16), countVal i)=70 ∧ (∑ i ∈ range (352+16), powVal i)=225729203110
  rw [sum_range_add,sum_range_add,front352.1,front352.2,chunk352.1,chunk352.2]
  decide

theorem chunk368 : (∑ i ∈ range 16, countVal (368+i))=3 ∧ (∑ i ∈ range 16, powVal (368+i))=61507278243 := by decide +kernel


end FourthRep

namespace FourthRep
open Finset
theorem front384 : (∑ i ∈ range 384, countVal i)=77 ∧ (∑ i ∈ range 384, powVal i)=287236481353 := by
  change (∑ i ∈ range (368+16), countVal i)=77 ∧ (∑ i ∈ range (368+16), powVal i)=287236481353
  rw [sum_range_add,sum_range_add,front368.1,front368.2,chunk368.1,chunk368.2]
  decide

theorem chunk384 : (∑ i ∈ range 16, countVal (384+i))=2 ∧ (∑ i ∈ range 16, powVal (384+i))=47738641922 := by decide +kernel

theorem front400 : (∑ i ∈ range 400, countVal i)=75 ∧ (∑ i ∈ range 400, powVal i)=334975123275 := by
  change (∑ i ∈ range (384+16), countVal i)=75 ∧ (∑ i ∈ range (384+16), powVal i)=334975123275
  rw [sum_range_add,sum_range_add,front384.1,front384.2,chunk384.1,chunk384.2]
  decide

theorem chunk400 : (∑ i ∈ range 2, countVal (400+i))=1 ∧ (∑ i ∈ range 2, powVal (400+i))=25856961601 := by decide +kernel

theorem front402 : (∑ i ∈ range 402, countVal i)=76 ∧ (∑ i ∈ range 402, powVal i)=360832084876 := by
  change (∑ i ∈ range (400+2), countVal i)=76 ∧ (∑ i ∈ range (400+2), powVal i)=360832084876
  rw [sum_range_add,sum_range_add,front400.1,front400.2,chunk400.1,chunk400.2]
  decide


end FourthRep

namespace FourthRep
open Finset
theorem large_weight {p : ℕ} (hp : p.Prime) (big : 7 ≤ p) : p^4=240*weight p+1 := by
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
theorem count_as_sum (n : ℕ) : (primes n).card = ∑ p ∈ range n, countVal p := by
  simp [countVal,primes]

theorem powers_as_sum (n : ℕ) : (∑ p ∈ primes n, p^4) = ∑ p ∈ range n, powVal p := by
  simp [powVal,primes,sum_filter]

theorem prime_weight_at (n p : ℕ) (h : p ∈ primes n) : p^4=240*weight p+1 := by
  have hp : 7 ≤ p ∧ p.Prime := (mem_filter.mp h).2
  exact large_weight hp.2 hp.1

theorem facts : (primes 402).card=76 ∧ (∑ p ∈ primes 402,p^4)=360832084876 ∧
    (∀ p ∈ primes 764, p^4=240*weight p+1) ∧
    (({2,3,5} : Finset ℕ).powerset.image (fun s => ∑ p ∈ s,p^4))=offsets := by
  exact ⟨(count_as_sum 402).trans front402.1,(powers_as_sum 402).trans front402.2,
    prime_weight_at 764,by decide +kernel⟩

end FourthRep

namespace FourthRep
open Finset
theorem bounded_card {s : Finset ℕ} (hp : s ⊆ primes 764) (bound : (∑ p ∈ s,p^4) ≤ B) :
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
theorem sum_weights {s : Finset ℕ} (hp : s ⊆ primes 764) :
    (∑ p ∈ s,p^4) = 240*(∑ p ∈ s,weight p)+s.card := by
  calc
    _ = ∑ p ∈ s, (240*weight p+1) := sum_congr rfl (fun p h => facts.2.2.1 p (hp h))
    _ = _ := by rw [sum_add_distrib,← mul_sum]; simp


end FourthRep

namespace FourthRep
open Finset
theorem rep_iff {m : ℕ} (leB : m ≤ B) : BRep m ↔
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
def primes : Array ℕ := #[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,77,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823]
def atPrime (i : ℕ) := primes[i]?.getD 0
def weight (i : ℕ) := (atPrime i)^4/240
end FourthQuotientCount.DAG.Audit.Data

namespace Index81
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
namespace PrimeImageBlocks
def valid (b len : ℕ) (options : List ℕ) := (List.range len).all (fun x =>
  let p := b+x
  options.any (fun j => decide (j < 132 ∧ atPrime j=p)) || decide (p < 7 ∨ ¬p.Prime))

theorem covers {b len p : ℕ} (options : List ℕ) (checked : valid b len options=true)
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

theorem b0 {p : ℕ} (lo : 0 ≤ p) (hi : p < 32) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=0) (len:=32) [0,1,2,3,4,5,6,7] (by decide +kernel) lo hi large prime

theorem b32 {p : ℕ} (lo : 32 ≤ p) (hi : p < 64) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=32) (len:=32) [8,9,10,11,12,13,14] (by decide +kernel) lo hi large prime

theorem b64 {p : ℕ} (lo : 64 ≤ p) (hi : p < 96) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=64) (len:=32) [15,16,17,18,19,20] (by decide +kernel) lo hi large prime

theorem b96 {p : ℕ} (lo : 96 ≤ p) (hi : p < 128) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=96) (len:=32) [21,22,23,24,25,26,27] (by decide +kernel) lo hi large prime

theorem b128 {p : ℕ} (lo : 128 ≤ p) (hi : p < 160) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=128) (len:=32) [28,29,30,31,32,33] (by decide +kernel) lo hi large prime

theorem b160 {p : ℕ} (lo : 160 ≤ p) (hi : p < 192) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=160) (len:=32) [34,35,36,37,38,39] (by decide +kernel) lo hi large prime

theorem b192 {p : ℕ} (lo : 192 ≤ p) (hi : p < 224) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=192) (len:=32) [40,41,42,43,44] (by decide +kernel) lo hi large prime

theorem b224 {p : ℕ} (lo : 224 ≤ p) (hi : p < 256) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=224) (len:=32) [45,46,47,48,49,50] (by decide +kernel) lo hi large prime

theorem b256 {p : ℕ} (lo : 256 ≤ p) (hi : p < 288) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=256) (len:=32) [51,52,53,54,55,56,57] (by decide +kernel) lo hi large prime

theorem b288 {p : ℕ} (lo : 288 ≤ p) (hi : p < 320) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=288) (len:=32) [58,59,60,61,62] (by decide +kernel) lo hi large prime

theorem b320 {p : ℕ} (lo : 320 ≤ p) (hi : p < 352) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=320) (len:=32) [63,64,65,66] (by decide +kernel) lo hi large prime

theorem b352 {p : ℕ} (lo : 352 ≤ p) (hi : p < 384) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=352) (len:=32) [67,68,69,70,71,72] (by decide +kernel) lo hi large prime

theorem b384 {p : ℕ} (lo : 384 ≤ p) (hi : p < 416) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=384) (len:=32) [77,74,75,76] (by decide +kernel) lo hi large prime

theorem b416 {p : ℕ} (lo : 416 ≤ p) (hi : p < 448) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=416) (len:=32) [77,78,79,80,81,82] (by decide +kernel) lo hi large prime

theorem b448 {p : ℕ} (lo : 448 ≤ p) (hi : p < 480) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=448) (len:=32) [83,84,85,86,87,88] (by decide +kernel) lo hi large prime

theorem b480 {p : ℕ} (lo : 480 ≤ p) (hi : p < 512) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=480) (len:=32) [89,90,91,92,93] (by decide +kernel) lo hi large prime

theorem b512 {p : ℕ} (lo : 512 ≤ p) (hi : p < 544) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=512) (len:=32) [94,95,96] (by decide +kernel) lo hi large prime

theorem b544 {p : ℕ} (lo : 544 ≤ p) (hi : p < 576) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=544) (len:=32) [97,98,99,100,101] (by decide +kernel) lo hi large prime

theorem b576 {p : ℕ} (lo : 576 ≤ p) (hi : p < 608) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=576) (len:=32) [102,103,104,105,106,107] (by decide +kernel) lo hi large prime

theorem b608 {p : ℕ} (lo : 608 ≤ p) (hi : p < 640) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=608) (len:=32) [108,109,110,111] (by decide +kernel) lo hi large prime

theorem b640 {p : ℕ} (lo : 640 ≤ p) (hi : p < 672) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=640) (len:=32) [112,113,114,115,116,117] (by decide +kernel) lo hi large prime

theorem b672 {p : ℕ} (lo : 672 ≤ p) (hi : p < 704) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=672) (len:=32) [118,119,120,121,122] (by decide +kernel) lo hi large prime

theorem b704 {p : ℕ} (lo : 704 ≤ p) (hi : p < 736) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=704) (len:=32) [123,124,125,126] (by decide +kernel) lo hi large prime

theorem b736 {p : ℕ} (lo : 736 ≤ p) (hi : p < 764) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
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
theorem index_iff (k q : ℕ) :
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

end Index81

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
theorem reach_iff_swaps (w : ℕ → ℕ) (v : ℕ) (L H : Finset ℕ) (sep : Disjoint L H)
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

def low (k : ℕ) := range k
def high (k : ℕ) := range 132 \ low k
def pivot (k : ℕ) := weight (k-1)
def down (k i : ℕ) := pivot k-weight i
def up (k i : ℕ) := weight i-pivot k
def initial (k : ℕ) := ∑ i ∈ low k, weight i

/-- The cheapest `c+1` omissions and additions bound the price of any larger exchange. -/
def cheapLow (k c : ℕ) := low k \ range (k-(c+1))
def cheapHigh (k c : ℕ) := range (k+(c+1)) \ low k

def checkBounds (k c cap : ℕ) : Bool :=
  let l := cheapLow k c
  let h := cheapHigh k c
  let lc := down k (k-(c+1))
  let hc := up k (k+c)
  decide (k ≤ 132 ∧ (∀ i ∈ low k, weight i ≤ pivot k) ∧
    (∀ i ∈ high k, pivot k ≤ weight i) ∧ l.card = c+1 ∧ h.card = c+1 ∧
    (∀ i ∈ l, down k i ≤ lc) ∧ (∀ i ∈ low k \ l, lc ≤ down k i) ∧
    (∀ i ∈ h, up k i ≤ hc) ∧ (∀ i ∈ high k \ h, hc ≤ up k i) ∧
    cap < initial k + (∑ i ∈ l, down k i) + (∑ i ∈ h, up k i))

theorem bounded (k c cap q : ℕ) (checked : checkBounds k c cap=true) (bound : q ≤ cap) :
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

theorem row69 : checkBounds 69 10 1400062573=true := by decide +kernel
theorem row70 : checkBounds 70 9 1417710523=true := by decide +kernel
theorem row71 : checkBounds 71 8 1417710523=true := by decide +kernel
theorem row72 : checkBounds 72 7 1417710523=true := by decide +kernel
end FourthExchange.Limits
namespace WitnessLedger
open Finset FourthQuotientCount
open FourthExchange

private structure Row where
  offset : ℕ
  omitted : ℕ
  added : ℕ

private def cut (xs : List ℕ) (mask : ℕ) := xs.filter (fun i => mask.testBit i)

private def lowIds := List.range 65
private def highIds : List ℕ := (List.range 77).filter (fun i => decide (65 ≤ i))

private theorem lowNodup : lowIds.Nodup := List.nodup_range
private theorem highNodup : highIds.Nodup := List.nodup_range.filter _

private theorem low_subset (bits : ℕ) : (cut lowIds bits).toFinset ⊆ Limits.low 65 := by
  intro i hi
  have within := (List.mem_filter.mp (List.mem_toFinset.mp hi)).1
  exact mem_range.mpr (List.mem_range.mp within)

private theorem high_subset (bits : ℕ) : (cut highIds bits).toFinset ⊆ Limits.high 65 := by
  intro i hi
  have within := (List.mem_filter.mp (List.mem_toFinset.mp hi)).1
  have limits := List.mem_filter.mp within
  exact mem_sdiff.mpr ⟨mem_range.mpr ((List.mem_range.mp limits.1).trans_le (by decide)),
      fun h => (Nat.not_lt_of_ge (of_decide_eq_true limits.2)) (mem_range.mp h)⟩

private def valid (r : Row) : Bool :=
  let a := cut lowIds r.omitted
  let b := cut highIds r.added
  decide (905052207+r.offset < 906250625 ∧ a.length=b.length ∧ b.length≤8 ∧
    905052207+r.offset = 608818960+(a.map (Limits.down 65)).sum+(b.map (Limits.up 65)).sum)

private theorem row_sound (r : Row) (check : valid r=true) :
    OMA.S_oeis_a121571.Rep (240*(905052207+r.offset)+81) := by
  let q := 905052207+r.offset
  let a := cut lowIds r.omitted
  let b := cut highIds r.added
  have fields : q < 906250625 ∧ a.length=b.length ∧ b.length≤8 ∧
    q=608818960+(a.map (Limits.down 65)).sum+(b.map (Limits.up 65)).sum :=
    of_decide_eq_true check
  obtain ⟨before,eq,rank,cost⟩ := fields
  have chain : FourthRep.Reach 65 q := by
    apply (Index81.index_iff 65 q).mpr
    have ok : Limits.checkBounds 65 8 906250624 = true := by decide +kernel
    apply (Limits.bounded 65 8 906250624 q ok (by omega)).mpr
    have nA : a.Nodup := lowNodup.filter _
    have nB : b.Nodup := highNodup.filter _
    have origin : Limits.initial 65=608818960 := by decide +kernel
    refine ⟨a.toFinset,low_subset r.omitted,b.toFinset,high_subset r.added,?_,?_,?_⟩
    · simpa only [List.toFinset_card_of_nodup nA,List.toFinset_card_of_nodup nB] using eq
    · simpa only [List.toFinset_card_of_nodup nB] using rank
    · rw [origin,List.sum_toFinset _ nA,List.sum_toFinset _ nB]
      exact cost
  change FourthRep.BRep (240*q+81)
  have within : 240*q+81≤FourthRep.B := by change 240*q+81≤340250525752; omega
  exact (FourthRep.rep_iff within).mpr ⟨16,by decide,65,by decide,q,
    by change q≤1417710523; omega,by omega,chain⟩

private theorem allAppendOK {α : Type} (check : α → Bool) (left right : List α)
    (l : left.all check=true) (r : right.all check=true) :
    (left ++ right).all check=true := by
  simp only [List.all_append,l,r,Bool.and_self]

private def chunk0 : List Row := [⟨1197303,297242248867741696,10440857145719606214656⟩,⟨1194693,9223372312269815809,3800029279184167632896⟩,⟨1193172,18446748815353511936,19738016158869220229120⟩,⟨1190803,18447025565903880192,4353431601395454181376⟩,⟨1173346,2305843284226343424,2029141848108050677760⟩,⟨1169356,2305878193585784880,3209733468825461981184⟩,⟨1169043,9224500135927480320,11141833420520569176064⟩,⟨1161702,18436610974552576,5275768805080931762176⟩,⟨1160629,576742227282296960,3209733468825461981184⟩,⟨1155988,9223373136367485952,3800029279184167632896⟩,⟨1151454,576495953855399936,3209733468825461981184⟩,⟨1142025,4611897124794400768,4242751136953196871680⟩,⟨1136664,9225624936716959776,12211744576795723169792⟩,⟨1133226,18446745173355429896,3947603231773844045824⟩,⟨1127728,1152921779719634944,2029141848108050677760⟩,⟨1126635,2306970146138226688,6382573449503504859136⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk0OK : chunk0.all valid=true := by decide +kernel

private def chunk1 : List Row := [⟨1124669,6843360371277825,6161212520618990239744⟩,⟨1122163,9223443505110582336,6382573449503504859136⟩,⟨1115522,72655728363442177,3209733468825461981184⟩,⟨1115120,6755949331087872,2914585563646109155328⟩,⟨1114857,162129595712143872,2250502776992565297152⟩,⟨1101701,9223374237018883072,3431094397709976600576⟩,⟨1099780,1153202980153982984,2287396265139984400384⟩,⟨1099441,306245874174919680,5718490662849961000960⟩,⟨1097071,2306405959167377411,9998135287950576975872⟩,⟨1094385,9225624111546908672,38627482090347801083904⟩,⟨1088482,2449959313981054976,12211744576795723169792⟩,⟨1085336,297237575409631232,2250502776992565297152⟩,⟨1079432,576742227284396032,3209733468825461981184⟩,⟨1075283,9223407221361344528,19442868253689867403264⟩,⟨1072438,18446744073745465352,5570916710260284588032⟩,⟨1070439,162130136341282820,5570916710260284588032⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk1OK : chunk1.all valid=true := by decide +kernel

private def chunk2 : List Row := [⟨1067617,288240271756369952,2914585563646109155328⟩,⟨1067474,432345581409534464,3947603231773844045824⟩,⟨1065070,2315131683512270848,7784525999105430781952⟩,⟨1063676,74309531290575104,5275768805080931762176⟩,⟨1062911,432351061785707520,7489378093926077956096⟩,⟨1058452,4683743887343354112,7563165070220916162560⟩,⟨1048209,18447311421776723968,6714614842830276788224⟩,⟨1046047,4521746937937920,1733993942928697851904⟩,⟨1043198,2306125583735586820,6161212520618990239744⟩,⟨1035221,9223653512368390146,10440857145719606214656⟩,⟨1032114,4629700416939229188,4058283696216101355520⟩,⟨1032087,216172783187526664,9998135287950576975872⟩,⟨1031244,1188951401205596160,11031152956078311866368⟩,⟨1011497,81064827652931600,3209733468825461981184⟩,⟨1006478,18446744073726329368,9998135287950576975872⟩,⟨1003629,9223372037123211277,3209733468825461981184⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk2OK : chunk2.all valid=true := by decide +kernel

private def chunk3 : List Row := [⟨1002371,4900197869555810372,76553987905894639206400⟩,⟨1001612,9223653546459660304,10514644122014444421120⟩,⟨1000909,1152922604118540312,2914585563646109155328⟩,⟨995055,4611828954939523074,3947603231773844045824⟩,⟨994878,4611686293607809024,5275768805080931762176⟩,⟨992552,37172306291720196,9998135287950576975872⟩,⟨990669,4616189622425223168,7341804141336401543168⟩,⟨989858,9223374304597512208,3467987885857395703808⟩,⟨987132,148620986728583168,2250502776992565297152⟩,⟨986979,577023712994394112,3357307421415138394112⟩,⟨979982,146369191207763984,2250502776992565297152⟩,⟨978870,577621836590751744,4058283696216101355520⟩,⟨978604,36056559687565312,2250502776992565297152⟩,⟨978394,146366987958747152,2029141848108050677760⟩,⟨974334,180143989658288128,2287396265139984400384⟩,⟨970037,576462987833901120,5275768805080931762176⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk3OK : chunk3.all valid=true := by decide +kernel

private def chunk4 : List Row := [⟨968955,2308095358783201288,5829171127292218310656⟩,⟨952112,2305878227945537568,9998135287950576975872⟩,⟨948667,9223934986812407816,6308786473208666652672⟩,⟨947624,38281696344408072,5275768805080931762176⟩,⟨947573,9223380832949903376,3431094397709976600576⟩,⟨945867,18446814442453737496,10440857145719606214656⟩,⟨942258,146366987889542416,2914585563646109155328⟩,⟨940117,181269885002743808,10514644122014444421120⟩,⟨939311,9223372037123220482,3209733468825461981184⟩,⟨937764,1152922054899531785,2029141848108050677760⟩,⟨935714,720575940379281952,4021390208068682252288⟩,⟨926380,13510816062513152,2914585563646109155328⟩,⟨925888,1157429502282825984,10883579003488635453440⟩,⟨922454,306244774795542532,9998135287950576975872⟩,⟨917959,324259176459010048,5718490662849961000960⟩,⟨915739,2306124484458840088,2287396265139984400384⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk4OK : chunk4.all valid=true := by decide +kernel

private def chunk5 : List Row := [⟨911471,306244774661390592,2250502776992565297152⟩,⟨911380,90073092059299841,9998135287950576975872⟩,⟨906763,54043332967415816,3209733468825461981184⟩,⟨901072,22553268408287232,3467987885857395703808⟩,⟨896376,1165482329638912,1143698132569992200192⟩,⟨892459,4611725600854376960,3467987885857395703808⟩,⟨886550,148618856422965256,2176715800697727090688⟩,⟨885591,576601491939263496,3209733468825461981184⟩,⟨883548,289365072153673744,3357307421415138394112⟩,⟨880701,150870587533697024,7341804141336401543168⟩,⟨880117,18446744073843966080,5570916710260284588032⟩,⟨876180,4611688234630531072,3209733468825461981184⟩,⟨876135,9223372449171636241,3431094397709976600576⟩,⟨872365,15762598696321026,6161212520618990239744⟩,⟨862828,9223374253595820032,3947603231773844045824⟩,⟨861825,18446779266671575176,4242751136953196871680⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk5OK : chunk5.all valid=true := by decide +kernel

private def chunk6 : List Row := [⟨860268,18482772875560419328,76406413953304962793472⟩,⟨857626,4755801206637494288,7489378093926077956096⟩,⟨857548,288582219872733184,3357307421415138394112⟩,⟨857337,2306405959169216520,9998135287950576975872⟩,⟨846253,4611686035607257252,2914585563646109155328⟩,⟨845654,1152991873351096320,2176715800697727090688⟩,⟨834200,4611688217452740642,5275768805080931762176⟩,⟨829848,576606446184038400,5829171127292218310656⟩,⟨826335,1152922055436404864,2029141848108050677760⟩,⟨821804,7214766603064311812,11178726908667988279296⟩,⟨821073,4620693217749368836,6308786473208666652672⟩,⟨820097,1152925902670143492,2029141848108050677760⟩,⟨818743,4611756404351435904,3800029279184167632896⟩,⟨817914,288231510023077960,1733993942928697851904⟩,⟨814803,580964354081423360,5718490662849961000960⟩,⟨814021,81069191339442184,9998135287950576975872⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk6OK : chunk6.all valid=true := by decide +kernel

private def chunk7 : List Row := [⟨808265,18331092219068416,2176715800697727090688⟩,⟨808217,4611967493404426752,3357307421415138394112⟩,⟨807368,6755605599485984,2029141848108050677760⟩,⟨804066,2594076683900289536,6935975771714791407616⟩,⟨803107,577305177267126272,4058283696216101355520⟩,⟨802954,2305851805315108866,5275768805080931762176⟩,⟨801594,9223372071382286352,2287396265139984400384⟩,⟨801453,576531138227474434,3209733468825461981184⟩,⟨800948,2308134391445979648,12211744576795723169792⟩,⟨798918,576470098160910336,3209733468825461981184⟩,⟨796460,72622897633427456,2250502776992565297152⟩,⟨795678,45036064995803136,2176715800697727090688⟩,⟨789314,9223935262760370176,4316538113248035078144⟩,⟨785383,720575941453152257,10440857145719606214656⟩,⟨784826,18021270457156096,1733993942928697851904⟩,⟨784475,288265577705766944,2914585563646109155328⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk7OK : chunk7.all valid=true := by decide +kernel

private def chunk8 : List Row := [⟨782657,6755502520270856,2914585563646109155328⟩,⟨771783,40536794695008256,3209733468825461981184⟩,⟨768314,9223372174294003712,9998135287950576975872⟩,⟨758160,576465219606290432,5275768805080931762176⟩,⟨757187,288514050151743490,2176715800697727090688⟩,⟨757009,148627583796256832,2287396265139984400384⟩,⟨756642,612498345416458496,7489378093926077956096⟩,⟨754355,299489924975951874,4501005553985130594304⟩,⟨752913,16140903267814080516,12359318529385399582720⟩,⟨752005,4612249243267104769,3947603231773844045824⟩,⟨745321,90353467557677056,19442868253689867403264⟩,⟨737691,184647589017165824,11104939932373150072832⟩,⟨736127,4611694814522507336,2176715800697727090688⟩,⟨735515,1152922604120571976,2914585563646109155328⟩,⟨732438,2305860670135992328,9998135287950576975872⟩,⟨728379,145249886223206400,2250502776992565297152⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk8OK : chunk8.all valid=true := by decide +kernel

private def chunk9 : List Row := [⟨728178,144187755910397956,2914585563646109155328⟩,⟨725842,297237575951843328,9998135287950576975872⟩,⟨724625,2306968909120552966,3800029279184167632896⟩,⟨723636,288512005747245060,3209733468825461981184⟩,⟨722398,578149602700558400,6419466937650923962368⟩,⟨714129,2314850242832367620,10440857145719606214656⟩,⟨712730,1157425379145680896,4021390208068682252288⟩,⟨712715,18446744073744154690,9998135287950576975872⟩,⟨706530,289919260372762624,6308786473208666652672⟩,⟨696273,2305878193589993600,3209733468825461981184⟩,⟨695305,1153202988173624320,5570916710260284588032⟩,⟨692926,1152923703651074112,2029141848108050677760⟩,⟨691700,73218970374635520,10293283193129929801728⟩,⟨691379,108086494672977920,3431094397709976600576⟩,⟨690690,4611686160162390016,5275768805080931762176⟩,⟨687990,216172787483017216,3800029279184167632896⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk9OK : chunk9.all valid=true := by decide +kernel

private def chunk10 : List Row := [⟨687768,36596213738374144,5275768805080931762176⟩,⟨684624,576466286368784384,9998135287950576975872⟩,⟨683553,289360674641936416,5570916710260284588032⟩,⟨681505,1152991873422328832,3209733468825461981184⟩,⟨681061,145241089057554432,2914585563646109155328⟩,⟨680745,72093330330091520,2914585563646109155328⟩,⟨679636,27672935258377947136,38922629995527153909760⟩,⟨678905,14987980109644955656,4537899042132549697536⟩,⟨676172,9223389629040828426,3467987885857395703808⟩,⟨675495,18446745173221294080,5718490662849961000960⟩,⟨675382,2305886989720748032,3467987885857395703808⟩,⟨673080,1171217412452909056,39217777900706506735616⟩,⟨671771,18446744074314055688,3357307421415138394112⟩,⟨663136,576478345563211780,5275768805080931762176⟩,⟨659712,9223372036921917576,2176715800697727090688⟩,⟨655984,32281802129000104464,8522395762053812846592⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk10OK : chunk10.all valid=true := by decide +kernel

private def chunk11 : List Row := [⟨645017,289497288961687552,4058283696216101355520⟩,⟨640893,9223389697760297536,4021390208068682252288⟩,⟨640746,2305860618583802880,2250502776992565297152⟩,⟨637693,10133100235325520,1733993942928697851904⟩,⟨636847,18446745207580917770,19442868253689867403264⟩,⟨635001,577586652747530240,5570916710260284588032⟩,⟨626110,9223380971460493320,5829171127292218310656⟩,⟨620545,4611686087155257352,2029141848108050677760⟩,⟨616980,72059964860137472,1733993942928697851904⟩,⟨616192,18578465154400258,2914585563646109155328⟩,⟨615546,9223372036991352848,3209733468825461981184⟩,⟨615427,144431847424950272,3209733468825461981184⟩,⟨614503,1224979167366414336,19738016158869220229120⟩,⟨612446,4611688218289504256,3209733468825461981184⟩,⟨612265,2305845208236954752,2029141848108050677760⟩,⟨611195,4611704022930325504,3947603231773844045824⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk11OK : chunk11.all valid=true := by decide +kernel

private def chunk12 : List Row := [⟨602320,1154047954269505540,10293283193129929801728⟩,⟨597889,577305194413424648,4242751136953196871680⟩,⟨597261,18446744073722151168,9998135287950576975872⟩,⟨592127,22520201455075336,2176715800697727090688⟩,⟨589088,577023702290399265,3209733468825461981184⟩,⟨584629,4611686024869847041,2029141848108050677760⟩,⟨584069,306245324551233536,5718490662849961000960⟩,⟨583780,2305913377958396944,3209733468825461981184⟩,⟨580543,27818734898401771521,76701561858484315619328⟩,⟨578724,4611689316995825920,9998135287950576975872⟩,⟨576725,144117490178326536,1733993942928697851904⟩,⟨576100,576601490328715268,2176715800697727090688⟩,⟨568140,297237609767501824,3357307421415138394112⟩,⟨562044,577034697373126656,10440857145719606214656⟩,⟨551446,2305913377958401024,3209733468825461981184⟩,⟨551079,290482175965528069,5275768805080931762176⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk12OK : chunk12.all valid=true := by decide +kernel

private def chunk13 : List Row := [⟨548158,4611688226040578562,2176715800697727090688⟩,⟨540858,18446823238546752513,38627482090347801083904⟩,⟨535085,4611721486269415424,3467987885857395703808⟩,⟨528782,2305843045720922112,2914585563646109155328⟩,⟨528229,72097176657854464,2914585563646109155328⟩,⟨527731,21905513123015557184,20623459874407278706688⟩,⟨520925,2295788868730881,1733993942928697851904⟩,⟨518986,432345564764717056,3431094397709976600576⟩,⟨518544,576475063134453760,3467987885857395703808⟩,⟨515394,1153484456707819520,2287396265139984400384⟩,⟨514385,9223374373350540288,10293283193129929801728⟩,⟨511139,576460760901748992,1733993942928697851904⟩,⟨507897,2305862834849841152,6161212520618990239744⟩,⟨506433,22522396183429128,5275768805080931762176⟩,⟨504107,18446744074783425537,5570916710260284588032⟩,⟨504032,369295169512013824,4574792530279968800768⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk13OK : chunk13.all valid=true := by decide +kernel

private def chunk14 : List Row := [⟨501107,648520545364607490,19738016158869220229120⟩,⟨493469,4611826756049960972,5570916710260284588032⟩,⟨484425,4529988980179968,1733993942928697851904⟩,⟨482566,18447025548688360456,4242751136953196871680⟩,⟨477846,297378862654816256,11031152956078311866368⟩,⟨476895,2305843086523629576,2029141848108050677760⟩,⟨476707,4611721752563679744,3431094397709976600576⟩,⟨474164,289356310426681856,2176715800697727090688⟩,⟨472032,38298189086064640,2250502776992565297152⟩,⟨466297,288267828266532866,3209733468825461981184⟩,⟨465731,2305913932008653824,3431094397709976600576⟩,⟨464702,4611690966296822016,9998135287950576975872⟩,⟨461782,4611758586337427456,3947603231773844045824⟩,⟨459568,18446762215655604256,10551537610161863524352⟩,⟨455679,2305860601466847746,2176715800697727090688⟩,⟨453349,73187891991289864,5275768805080931762176⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk14OK : chunk14.all valid=true := by decide +kernel

private def chunk15 : List Row := [⟨452743,648527279873851392,6714614842830276788224⟩,⟨452115,18858874979221504,3357307421415138394112⟩,⟨446243,648519720730888192,7563165070220916162560⟩,⟨442364,18446814460174663680,10551537610161863524352⟩,⟨439845,18446789153686290433,6825295307272534097920⟩,⟨436129,576882964768489632,5792277639144799207424⟩,⟨431827,40536794692845888,2176715800697727090688⟩,⟨431487,19096529057450295296,8079673904284783607808⟩,⟨431028,4620693217684227088,4021390208068682252288⟩,⟨430042,13616351998378048,4021390208068682252288⟩,⟨427856,297519058973097985,10514644122014444421120⟩,⟨427271,4612811920548831232,3947603231773844045824⟩,⟨426761,9223372036865523720,2176715800697727090688⟩,⟨425867,306245333006942224,10293283193129929801728⟩,⟨421474,72620681564528640,2914585563646109155328⟩,⟨420070,18446744074783293992,2287396265139984400384⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk15OK : chunk15.all valid=true := by decide +kernel

private def chunk16 : List Row := [⟨414895,4611687684874698768,3357307421415138394112⟩,⟨411430,1154047404782198784,3800029279184167632896⟩,⟨411063,2306977705214615552,6308786473208666652672⟩,⟨409896,288265573408710656,2029141848108050677760⟩,⟨409864,24769797950537864,6161212520618990239744⟩,⟨408486,144423059921567744,3947603231773844045824⟩,⟨407500,36135449781075968,2250502776992565297152⟩,⟨407149,20270665089286144,2176715800697727090688⟩,⟨405290,2305878468463689764,5570916710260284588032⟩,⟨402237,1154048522278928384,10440857145719606214656⟩,⟨397635,5188146770798706688,11400087837552502898688⟩,⟨397374,5630736484794400,2029141848108050677760⟩,⟨397090,9223653511898597380,4021390208068682252288⟩,⟨395437,162129587123388416,2176715800697727090688⟩,⟨392438,4612829510528663560,19738016158869220229120⟩,⟨391595,36591822134312960,2029141848108050677760⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk16OK : chunk16.all valid=true := by decide +kernel

private def chunk17 : List Row := [⟨380623,2305860602473481232,3209733468825461981184⟩,⟨380372,2306124518550177792,3800029279184167632896⟩,⟨379447,1152923720830943232,5275768805080931762176⟩,⟨379202,9223409437463543808,11031152956078311866368⟩,⟨378131,1188950302230052864,10440857145719606214656⟩,⟨376312,18612533371994112,5275768805080931762176⟩,⟨373659,9223372225833861120,3467987885857395703808⟩,⟨371858,306245942893346816,5792277639144799207424⟩,⟨371409,9223389629041873920,6161212520618990239744⟩,⟨366717,216172782248263936,2250502776992565297152⟩,⟨363041,324259173170742528,2287396265139984400384⟩,⟨361652,18446814580027162624,4316538113248035078144⟩,⟨357531,3395291910782976,2914585563646109155328⟩,⟨356411,40549988850204672,5570916710260284588032⟩,⟨355759,297237584131653632,3357307421415138394112⟩,⟨352755,297237592586387712,5570916710260284588032⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk17OK : chunk17.all valid=true := by decide +kernel

private def chunk18 : List Row := [⟨348197,9227875706275365376,4464112065837711491072⟩,⟨348101,81099977668952080,3431094397709976600576⟩,⟨344532,9223372174427947296,2287396265139984400384⟩,⟨340197,148636379889270976,3800029279184167632896⟩,⟨335471,162138417038098944,3467987885857395703808⟩,⟨334005,1152921504875282818,1733993942928697851904⟩,⟨327250,18446748540477636672,4021390208068682252288⟩,⟨317570,4611688496623517700,9998135287950576975872⟩,⟨316839,37330619323121664,10440857145719606214656⟩,⟨315162,9223442680476868736,7341804141336401543168⟩,⟨302311,76562297472155648,2250502776992565297152⟩,⟨301755,1152956689000038400,2176715800697727090688⟩,⟨297443,2814766946976776,1143698132569992200192⟩,⟨294287,288793327179530240,2029141848108050677760⟩,⟨292383,18446814459902164992,19738016158869220229120⟩,⟨285885,72479806503059472,3209733468825461981184⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk18OK : chunk18.all valid=true := by decide +kernel

private def chunk19 : List Row := [⟨285311,146366987956649990,2914585563646109155328⟩,⟨285260,288516249175998464,2176715800697727090688⟩,⟨279932,81083485007118336,4021390208068682252288⟩,⟨264139,9223653513980018944,10440857145719606214656⟩,⟨260729,288406298012156424,2250502776992565297152⟩,⟨258536,81205530797932544,6161212520618990239744⟩,⟨258523,288248105777774592,2914585563646109155328⟩,⟨250545,9223380833082019844,3431094397709976600576⟩,⟨248823,585469051086635008,6308786473208666652672⟩,⟨248652,1442277780665401354,39439138829591021355008⟩,⟨246510,9227877837652885512,38775056042937477496832⟩,⟨233220,180146186533994496,3467987885857395703808⟩,⟨232784,1152931402358980640,9998135287950576975872⟩,⟨224467,18590859330773352448,20771033826996955119616⟩,⟨221289,18447307058291146880,4353431601395454181376⟩,⟨220239,39406496760463360,5718490662849961000960⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk19OK : chunk19.all valid=true := by decide +kernel

private def chunk20 : List Row := [⟨219576,2305878211839655936,5570916710260284588032⟩,⟨218898,18446744082299783168,3357307421415138394112⟩,⟨215168,9295429665252442640,12285531553090561376256⟩,⟨214149,162129586585471040,5275768805080931762176⟩,⟨211722,9224515546194640896,6862188795419953201152⟩,⟨211565,19157890602371328,5275768805080931762176⟩,⟨210749,18446761734749290752,10514644122014444421120⟩,⟨207740,577586738109613056,5718490662849961000960⟩,⟨205111,577023702256984080,2176715800697727090688⟩,⟨203728,1161999073679507457,38627482090347801083904⟩,⟨203637,18446744623734851584,6161212520618990239744⟩,⟨202582,18296010925146184,1733993942928697851904⟩,⟨201110,9223376503755112448,10293283193129929801728⟩,⟨200837,2305860635793031170,2250502776992565297152⟩,⟨200582,1297054284870844424,12211744576795723169792⟩,⟨196950,1153484455642406912,9998135287950576975872⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk20OK : chunk20.all valid=true := by decide +kernel

private def chunk21 : List Row := [⟨193364,2305913377991427088,3209733468825461981184⟩,⟨190173,9223372073366192132,5570916710260284588032⟩,⟨184694,4611686293305819153,2029141848108050677760⟩,⟨180761,9223372037930746112,3209733468825461981184⟩,⟨177950,18446744074263199750,5570916710260284588032⟩,⟨177014,2305854004346765312,9998135287950576975872⟩,⟨176062,9223373411244310562,5718490662849961000960⟩,⟨175895,290483825232855040,5718490662849961000960⟩,⟨175558,153685337300795648,5792277639144799207424⟩,⟨169303,576751031963222016,10293283193129929801728⟩,⟨169161,7353533766565896,19442868253689867403264⟩,⟨168028,290482727868760064,3357307421415138394112⟩,⟨166481,9223372586610589769,2287396265139984400384⟩,⟨165482,2305878743358373892,3800029279184167632896⟩,⟨165370,576602039548182528,9998135287950576975872⟩,⟨164712,1153062242095203460,2176715800697727090688⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk21OK : chunk21.all valid=true := by decide +kernel

private def chunk22 : List Row := [⟨159103,578783058300239904,4316538113248035078144⟩,⟨149497,36239904862109696,2176715800697727090688⟩,⟨148217,297237577570717696,9998135287950576975872⟩,⟨140872,306842908986736640,38775056042937477496832⟩,⟨140549,2307004093501014017,4242751136953196871680⟩,⟨137597,18446744349392764936,3467987885857395703808⟩,⟨135762,576466249861595392,5275768805080931762176⟩,⟨132457,576742227285377280,2176715800697727090688⟩,⟨129849,18102368029642752,2029141848108050677760⟩,⟨123022,18446744074045358088,5570916710260284588032⟩,⟨115508,9511743150494843200,20992394755881469739008⟩,⟨115117,18087516032729090,2914585563646109155328⟩,⟨110374,47287796087407616,4021390208068682252288⟩,⟨109592,288275456128451072,5570916710260284588032⟩,⟨101273,144396800625770496,2914585563646109155328⟩,⟨97176,576602039549689920,9998135287950576975872⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk22OK : chunk22.all valid=true := by decide +kernel

private def chunk23 : List Row := [⟨94435,594475168010600448,5792277639144799207424⟩,⟨91984,2305851805332406272,5275768805080931762176⟩,⟨87295,9227875636551352321,4316538113248035078144⟩,⟨86057,9223380833216241792,3431094397709976600576⟩,⟨84462,578712552117112841,9998135287950576975872⟩,⟨82875,9223372105576417280,2250502776992565297152⟩,⟨82800,432486301715922978,6419466937650923962368⟩,⟨81695,2270083489464320,1733993942928697851904⟩,⟨77775,1153071038222827520,5718490662849961000960⟩,⟨72787,18446744074250617864,2287396265139984400384⟩,⟨72244,576470098169037056,2176715800697727090688⟩,⟨72124,4613937835957813249,5829171127292218310656⟩,⟨68306,18858825587097604,3209733468825461981184⟩,⟨66481,45037095785340936,3209733468825461981184⟩,⟨60921,720584736472301856,12064170624206046756864⟩,⟨57307,2305843009217905154,1733993942928697851904⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk23OK : chunk23.all valid=true := by decide +kernel

private def chunk24 : List Row := [⟨56971,9223389629040837121,5718490662849961000960⟩,⟨53709,162147178771415048,3431094397709976600576⟩,⟨51714,4611686087146864920,2914585563646109155328⟩,⟨48909,288530542826094848,5718490662849961000960⟩,⟨48195,9223407221243642376,10293283193129929801728⟩,⟨47752,292751567965134864,3467987885857395703808⟩,⟨46663,1161929253885839360,38332334185168448258048⟩,⟨46637,23058430163003900032,39992541151802307903488⟩,⟨46634,18058688212238336,5275768805080931762176⟩,⟨41434,180143985129160704,3209733468825461981184⟩,⟨36465,13651537444274176,2287396265139984400384⟩,⟨36418,324259173170678080,9998135287950576975872⟩,⟨34622,2305843095113568256,2029141848108050677760⟩,⟨34260,36609339161575424,5275768805080931762176⟩,⟨32281,148619337459040514,3209733468825461981184⟩,⟨32044,74379762595823618,2287396265139984400384⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk24OK : chunk24.all valid=true := by decide +kernel

private def chunk25 : List Row := [⟨29461,144134987875090464,2914585563646109155328⟩,⟨26247,297237579734974472,9998135287950576975872⟩,⟨23107,9223372174293729584,2250502776992565297152⟩,⟨21247,432346663739277312,19442868253689867403264⟩,⟨19424,4616611830519828480,76996709763663668445184⟩,⟨12744,40532400404430848,5275768805080931762176⟩,⟨10220,4611826755983900674,9998135287950576975872⟩,⟨4971,2324420357676605504,12211744576795723169792⟩,⟨3848,18446744074785407040,2287396265139984400384⟩,⟨1761,72141156921639936,3209733468825461981184⟩,⟨0,2449958197289552416,10883579003488635453440⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk25OK : chunk25.all valid=true := by decide +kernel

private def suffix25 : List Row := chunk25
private theorem suffix25OK : suffix25.all valid=true := chunk25OK

private def suffix24 : List Row := chunk24 ++ suffix25
private theorem suffix24OK : suffix24.all valid=true :=
  allAppendOK valid chunk24 suffix25 chunk24OK suffix25OK

private def suffix23 : List Row := chunk23 ++ suffix24
private theorem suffix23OK : suffix23.all valid=true :=
  allAppendOK valid chunk23 suffix24 chunk23OK suffix24OK

private def suffix22 : List Row := chunk22 ++ suffix23
private theorem suffix22OK : suffix22.all valid=true :=
  allAppendOK valid chunk22 suffix23 chunk22OK suffix23OK

private def suffix21 : List Row := chunk21 ++ suffix22
private theorem suffix21OK : suffix21.all valid=true :=
  allAppendOK valid chunk21 suffix22 chunk21OK suffix22OK

private def suffix20 : List Row := chunk20 ++ suffix21
private theorem suffix20OK : suffix20.all valid=true :=
  allAppendOK valid chunk20 suffix21 chunk20OK suffix21OK

private def suffix19 : List Row := chunk19 ++ suffix20
private theorem suffix19OK : suffix19.all valid=true :=
  allAppendOK valid chunk19 suffix20 chunk19OK suffix20OK

private def suffix18 : List Row := chunk18 ++ suffix19
private theorem suffix18OK : suffix18.all valid=true :=
  allAppendOK valid chunk18 suffix19 chunk18OK suffix19OK

private def suffix17 : List Row := chunk17 ++ suffix18
private theorem suffix17OK : suffix17.all valid=true :=
  allAppendOK valid chunk17 suffix18 chunk17OK suffix18OK

private def suffix16 : List Row := chunk16 ++ suffix17
private theorem suffix16OK : suffix16.all valid=true :=
  allAppendOK valid chunk16 suffix17 chunk16OK suffix17OK

private def suffix15 : List Row := chunk15 ++ suffix16
private theorem suffix15OK : suffix15.all valid=true :=
  allAppendOK valid chunk15 suffix16 chunk15OK suffix16OK

private def suffix14 : List Row := chunk14 ++ suffix15
private theorem suffix14OK : suffix14.all valid=true :=
  allAppendOK valid chunk14 suffix15 chunk14OK suffix15OK

private def suffix13 : List Row := chunk13 ++ suffix14
private theorem suffix13OK : suffix13.all valid=true :=
  allAppendOK valid chunk13 suffix14 chunk13OK suffix14OK

private def suffix12 : List Row := chunk12 ++ suffix13
private theorem suffix12OK : suffix12.all valid=true :=
  allAppendOK valid chunk12 suffix13 chunk12OK suffix13OK

private def suffix11 : List Row := chunk11 ++ suffix12
private theorem suffix11OK : suffix11.all valid=true :=
  allAppendOK valid chunk11 suffix12 chunk11OK suffix12OK

private def suffix10 : List Row := chunk10 ++ suffix11
private theorem suffix10OK : suffix10.all valid=true :=
  allAppendOK valid chunk10 suffix11 chunk10OK suffix11OK

private def suffix9 : List Row := chunk9 ++ suffix10
private theorem suffix9OK : suffix9.all valid=true :=
  allAppendOK valid chunk9 suffix10 chunk9OK suffix10OK

private def suffix8 : List Row := chunk8 ++ suffix9
private theorem suffix8OK : suffix8.all valid=true :=
  allAppendOK valid chunk8 suffix9 chunk8OK suffix9OK

private def suffix7 : List Row := chunk7 ++ suffix8
private theorem suffix7OK : suffix7.all valid=true :=
  allAppendOK valid chunk7 suffix8 chunk7OK suffix8OK

private def suffix6 : List Row := chunk6 ++ suffix7
private theorem suffix6OK : suffix6.all valid=true :=
  allAppendOK valid chunk6 suffix7 chunk6OK suffix7OK

private def suffix5 : List Row := chunk5 ++ suffix6
private theorem suffix5OK : suffix5.all valid=true :=
  allAppendOK valid chunk5 suffix6 chunk5OK suffix6OK

private def suffix4 : List Row := chunk4 ++ suffix5
private theorem suffix4OK : suffix4.all valid=true :=
  allAppendOK valid chunk4 suffix5 chunk4OK suffix5OK

private def suffix3 : List Row := chunk3 ++ suffix4
private theorem suffix3OK : suffix3.all valid=true :=
  allAppendOK valid chunk3 suffix4 chunk3OK suffix4OK

private def suffix2 : List Row := chunk2 ++ suffix3
private theorem suffix2OK : suffix2.all valid=true :=
  allAppendOK valid chunk2 suffix3 chunk2OK suffix3OK

private def suffix1 : List Row := chunk1 ++ suffix2
private theorem suffix1OK : suffix1.all valid=true :=
  allAppendOK valid chunk1 suffix2 chunk1OK suffix2OK

private def suffix0 : List Row := chunk0 ++ suffix1
private theorem suffix0OK : suffix0.all valid=true :=
  allAppendOK valid chunk0 suffix1 chunk0OK suffix1OK

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem exactKeys : suffix0.map Row.offset = (((List.range 411).foldl (fun (z : ℕ × List ℕ) i => let v := z.1+((0x28c82f8894188623e5809c9cad086248848db24d529e235b8abd04450f5c2728cf88192020ecd903c08153128429f8b878c4a2e2040d458e87cf160c023c4b2057205fa45ad401887216427ca4611801b0697348c9cd8b2109d40bdc15f96de016224583ad832b154c0264daa8458021403487ee10c90875072c6ba841300661aa870c885d064c182c401247603d835a88c788ac2158016c904963b24b03d34b8a83bf0ff62c7c1240f61005a3ae92a083eb0c2a294802700d35698095d65f11001b7246cc16d83d00a940cf4613830e2cf800c01a88ce6077e02642a8008d03f21fb84cd030e31b83d6c116815f0e34a9e86c6a7aa079a02c80b788ef0b440e30d0e1dce0c3809906028fdb0192248026083dd09ac81342bb800f3052a0441e4094b099405041588a8c01bc31202178800037804f022a82db155a0a9403888fe0a3a86ec6b00e9055ae40700498bed069c1cd915d95bd1bda0c5014300770738202405a842e4556453c13a140e17be45ac1180121194a1c6c3e782713e305f414b3016f16d27210b46989f045207c8d4b0793037431381f88cae195416e048b004b16da77591aa074324e00edc05e09ef10a8599c11b040516d02298798891a04bc09d0b780f2713ae3a10867015403960f68445024903fc0df8894857c286e36240b7848f004015881ed015f0e862fb48fd0105023819d45db834b55b803ec1ce80f5085e1c6c52e87090382495072e056d203211801460bbc239c01806f890ef24ec16e8d31a5d005b61a35919822c21b031503b81962047c00cca683db11aa422440069f2a0d7402ac42f33ea036881f4635041a052e0a9874903fb12f602741980bc1148a159c02d841f0b80044407f8e301c0431dcab38f5d15f60ea01dc00a702a261bc047046d0c160f9c03802922bd296182801cb102862e203958ce914606aacead0187250e0c3903f9001156a264c92884d60c7618cc02584511ea04df010f80781dd41c84adc0e1e02a032f83e58af5059406ec220801a000651409b4802f0e0805a83dd80ed142e323862207440e3e68604ee148108c6209c3708000 >>> (15*i)) &&& 32767); (v,v::z.2)) (0,[])).2) := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro j listed
  rw [← exactKeys] at listed
  obtain ⟨row,mem,eq⟩ := List.mem_map.mp listed
  rw [← eq]
  exact row_sound row (List.all_eq_true.mp suffix0OK row mem)

end WitnessLedger

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := WitnessLedger.answer
