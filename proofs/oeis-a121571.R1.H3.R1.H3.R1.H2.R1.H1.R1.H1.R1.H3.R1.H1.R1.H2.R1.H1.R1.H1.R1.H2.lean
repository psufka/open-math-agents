import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
theorem front384 : (∑ i ∈ range 384, countVal i)=73 ∧ (∑ i ∈ range 384, powVal i)=287236481353 := by
  change (∑ i ∈ range (368+16), countVal i)=73 ∧ (∑ i ∈ range (368+16), powVal i)=287236481353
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
def primes : Array ℕ := #[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823]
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
  covers (b:=384) (len:=32) [73,74,75,76] (by decide +kernel) lo hi large prime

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
private def highIds : List ℕ := (List.range 132).filter (fun i => decide (65 ≤ i))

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
  exact mem_sdiff.mpr ⟨mem_range.mpr (List.mem_range.mp limits.1),
      fun h => (Nat.not_lt_of_ge (of_decide_eq_true limits.2)) (mem_range.mp h)⟩

private def valid (r : Row) : Bool :=
  let a := cut lowIds r.omitted
  let b := cut highIds r.added
  decide (906614544+r.offset < 906630928 ∧ a.length=b.length ∧ b.length≤8 ∧
    906614544+r.offset = 608818960+(a.map (Limits.down 65)).sum+(b.map (Limits.up 65)).sum)

private theorem row_sound (r : Row) (check : valid r=true) :
    OMA.S_oeis_a121571.Rep (240*(906614544+r.offset)+81) := by
  let q := 906614544+r.offset
  let a := cut lowIds r.omitted
  let b := cut highIds r.added
  have fields : q < 906630928 ∧ a.length=b.length ∧ b.length≤8 ∧
    q=608818960+(a.map (Limits.down 65)).sum+(b.map (Limits.up 65)).sum :=
    of_decide_eq_true check
  obtain ⟨before,eq,rank,cost⟩ := fields
  have chain : FourthRep.Reach 65 q := by
    apply (Index81.index_iff 65 q).mpr
    have ok : Limits.checkBounds 65 8 906630927 = true := by decide +kernel
    apply (Limits.bounded 65 8 906630927 q ok (by omega)).mpr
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

private def batch0 : List Row := [⟨16375,864691678210949125,20328311969227925880832⟩,⟨16374,18451247742058561536,12285531553090561376256⟩,⟨16351,5764748260524949504,15126330140441832325120⟩,⟨16310,2305860618583818240,9998135287950576975872⟩,⟨16299,11529285414881853440,25013784963950151991296⟩,⟨16232,18448010985982656768,20844820803291793326080⟩,⟨16205,1224981297802379264,38627482090347801083904⟩,⟨16177,594475700568768512,10883579003488635453440⟩,⟨16106,4614008188058992642,20328311969227925880832⟩,⟨16103,23058430163003901952,13650590614545068195840⟩,⟨16077,1170971087488426016,11104939932373150072832⟩,⟨15996,9295447223082950656,24017660783969836204032⟩,⟨15958,18449558823494483968,24017660783969836204032⟩,⟨15954,6917537823750881281,77144283716253344858112⟩,⟨15824,18446902403520266240,20475885921817602293760⟩,⟨15818,3458765064654290944,42759552762858740645888⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch0OK : batch0.all valid=true := by decide +kernel

private def batch1 : List Row := [⟨15790,293015450757890560,10440857145719606214656⟩,⟨15739,2449958214469420544,11031152956078311866368⟩,⟨15698,2630102182384370690,13355442709365715369984⟩,⟨15694,18446814451052052496,19738016158869220229120⟩,⟨15682,612524733694541856,19885590111458896642048⟩,⟨15673,18455751547850850304,20549672898112440500224⟩,⟨15653,18447447762229264384,20586566386259859603456⟩,⟨15568,4755818799763030048,20549672898112440500224⟩,⟨15564,18446744348864806912,10293283193129929801728⟩,⟨15563,612489567039193088,38332334185168448258048⟩,⟨15557,9295429639482654721,21508903589945337184256⟩,⟨15541,9529616811517050880,26083696120225305985024⟩,⟨15478,324260272688594944,19442868253689867403264⟩,⟨15453,2344123606046474256,40398369521423918039040⟩,⟨15451,648553530713571456,14425353865640869363712⟩,⟨15359,585485543748534272,11031152956078311866368⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch1OK : batch1.all valid=true := by decide +kernel

private def batch2 : List Row := [⟨15331,1441152980807057920,38775056042937477496832⟩,⟨15303,9799832823786389504,20992394755881469739008⟩,⟨15297,5188181955639787520,78177301384381079748608⟩,⟨15282,9223374304597540880,10293283193129929801728⟩,⟨15269,4620693252043964432,10514644122014444421120⟩,⟨15268,2882304861028749328,40398369521423918039040⟩,⟨15219,864691678210949156,20328311969227925880832⟩,⟨15191,4901042294485946372,14978756187852155912192⟩,⟨15167,10376293558926704640,40841091379192947277824⟩,⟨15161,2326109207536863240,20549672898112440500224⟩,⟨15154,4629700434116739616,10514644122014444421120⟩,⟨15150,18451247707696693264,19996270575901153951744⟩,⟨15127,9367487500009865216,14683608282672803086336⟩,⟨15125,10376294641006804996,80538484625815902355456⟩,⟨15100,2306480726226239488,20328311969227925880832⟩,⟨15048,18451265265657184320,14868075723409898602496⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch2OK : batch2.all valid=true := by decide +kernel

private def batch3 : List Row := [⟨15026,19023222418215798784,13650590614545068195840⟩,⟨14985,657525546141351936,151669129774039933386752⟩,⟨14975,18446749571267690532,38332334185168448258048⟩,⟨14974,612771026480136192,20475885921817602293760⟩,⟨14972,4755801223716732928,38627482090347801083904⟩,⟨14957,9263904433568219152,77254964180695602167808⟩,⟨14945,45326267343437828,19738016158869220229120⟩,⟨14932,6341068275473973248,82825880890955886755840⟩,⟨14906,1225119836134178880,39217777900706506735616⟩,⟨14849,4611723401889842176,10293283193129929801728⟩,⟨14828,450359964884598784,20586566386259859603456⟩,⟨14787,9799832789426704384,39660499758475535974400⟩,⟨14776,4612812056311103488,10440857145719606214656⟩,⟨14736,576496486431391808,9998135287950576975872⟩,⟨14725,18446766065020043264,11104939932373150072832⟩,⟨14719,18446779262645043328,19738016158869220229120⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch3OK : batch3.all valid=true := by decide +kernel

private def batch4 : List Row := [⟨14702,11529216145580097548,39881860687360050593792⟩,⟨14667,864972604505653248,14683608282672803086336⟩,⟨14663,18487276470355888129,24903104499507894681600⟩,⟨14645,37295434416259584,9998135287950576975872⟩,⟨14616,11529216145580097553,39881860687360050593792⟩,⟨14606,19023204894732460160,22541921258073072074752⟩,⟨14593,2630102182384370720,13355442709365715369984⟩,⟨14533,306262366981464064,10440857145719606214656⟩,⟨14487,18447315819755995408,11326300861257664692224⟩,⟨14463,9223512843599479040,10514644122014444421120⟩,⟨14424,9368613124871028744,15126330140441832325120⟩,⟨14423,2452209997103235152,39439138829591021355008⟩,⟨14391,9233505136150579200,21951625447714366423040⟩,⟨14385,293296925734666240,10883579003488635453440⟩,⟨14384,9225624936180088852,11141833420520569176064⟩,⟨14266,1153502046881054720,10440857145719606214656⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch4OK : batch4.all valid=true := by decide +kernel

private def batch5 : List Row := [⟨14260,2306968945627758596,19442868253689867403264⟩,⟨14238,396316767208604416,38885736507379734806528⟩,⟨14231,18735255925978824704,43276061596922608091136⟩,⟨14192,1163054603768569856,39217777900706506735616⟩,⟨14169,648518896099262592,10551537610161863524352⟩,⟨14152,18482773010316001280,11584555278289598414848⟩,⟨14147,18451265265657184384,14868075723409898602496⟩,⟨14135,900719925474624512,15089436652294413221888⟩,⟨14117,1229482698809016352,76996709763663668445184⟩,⟨14096,18482777268776075272,14868075723409898602496⟩,⟨14032,4900057132067455108,14868075723409898602496⟩,⟨13931,6917529165080297474,42759552762858740645888⟩,⟨13916,18446744095452827648,10293283193129929801728⟩,⟨13880,81346268273573892,19442868253689867403264⟩,⟨13865,20754838884884676608,57443161045531543732224⟩,⟨13858,18446814512246947904,12064170624206046756864⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch5OK : batch5.all valid=true := by decide +kernel

private def batch6 : List Row := [⟨13828,145258680169005058,9998135287950576975872⟩,⟨13813,18590999999298928640,22062305912156623732736⟩,⟨13811,9295447223212965952,21767158006977270906880⟩,⟨13801,13835066851912056833,15790412927095376183296⟩,⟨13749,19599665582623948800,39881860687360050593792⟩,⟨13747,4629981891930357768,14572927818230545776640⟩,⟨13736,1297036709863620640,10551537610161863524352⟩,⟨13735,3458764522413096960,20586566386259859603456⟩,⟨13682,9228016374238937152,11547661790142179311616⟩,⟨13671,2306414757408669696,10440857145719606214656⟩,⟨13664,18446744627762430016,19442868253689867403264⟩,⟨13653,9223374253125533696,10293283193129929801728⟩,⟨13607,19032212026341457921,57443161045531543732224⟩,⟨13566,648518350636319872,10883579003488635453440⟩,⟨13513,9224497941056684032,10551537610161863524352⟩,⟨13488,9259401108752695808,12322425041237980479488⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch6OK : batch6.all valid=true := by decide +kernel

private def batch7 : List Row := [⟨13420,18447307573691416576,12211744576795723169792⟩,⟨13398,1188950370346336288,10514644122014444421120⟩,⟨13372,1801439850964975632,25013784963950151991296⟩,⟨13371,9223376469262090240,10293283193129929801728⟩,⟨13324,9223477589971046404,11104939932373150072832⟩,⟨13291,2449958747047493632,19885590111458896642048⟩,⟨13277,2310628084354647040,12211744576795723169792⟩,⟨13266,2882374131335561216,40619730450308432658432⟩,⟨13255,2306194852934713856,10883579003488635453440⟩,⟨13250,9224075724313395200,19996270575901153951744⟩,⟨13237,2306973309314547712,10883579003488635453440⟩,⟨13178,2598576985533841408,28740027266839481417728⟩,⟨13177,9511602413041090568,14646714794525383983104⟩,⟨13171,9295430730405384192,20586566386259859603456⟩,⟨13099,585749426534876161,38627482090347801083904⟩,⟨13083,18446889209244419074,11104939932373150072832⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch7OK : batch7.all valid=true := by decide +kernel

private def batch8 : List Row := [⟨13031,4613955412574666752,19885590111458896642048⟩,⟨13030,2449958201584518656,10551537610161863524352⟩,⟨13019,18448996423547486210,14572927818230545776640⟩,⟨13008,2306971109218582528,10440857145719606214656⟩,⟨12996,360358338933833736,19738016158869220229120⟩,⟨12995,2594073522804360704,12211744576795723169792⟩,⟨12957,18446814512246947968,12064170624206046756864⟩,⟨12922,18447324618264936448,12506892481975075995648⟩,⟨12890,9223653649271095296,19738016158869220229120⟩,⟨12877,9403516024633950208,43423635549512284504064⟩,⟨12821,297378312896905232,10883579003488635453440⟩,⟨12805,10376293575825556480,39771180222917793284096⟩,⟨12762,4611756664196964352,10293283193129929801728⟩,⟨12741,18519927567671101440,28850707731281738727424⟩,⟨12719,4656722014702141696,76627774882189477412864⟩,⟨12718,11529215063248339472,21029288244028888842240⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch8OK : batch8.all valid=true := by decide +kernel

private def batch9 : List Row := [⟨12713,23058430161930158336,24976891475802732888064⟩,⟨12712,4614078555796553728,20328311969227925880832⟩,⟨12632,4620694317193757698,11031152956078311866368⟩,⟨12606,1188959097725124608,11104939932373150072832⟩,⟨12553,1225260573621618688,14572927818230545776640⟩,⟨12552,1159676904115012096,20475885921817602293760⟩,⟨12527,1161930902889037825,10514644122014444421120⟩,⟨12526,9223373688538136576,10440857145719606214656⟩,⟨12485,1730508156817113345,28740027266839481417728⟩,⟨12475,1161999072630931456,20328311969227925880832⟩,⟨12441,18446761734617186304,19738016158869220229120⟩,⟨12379,9223653786709524608,19738016158869220229120⟩,⟨12268,2323857545229271040,10514644122014444421120⟩,⟨12244,1172061803027628032,21508903589945337184256⟩,⟨12201,4683884349953673218,11436981325699922001920⟩,⟨12151,5764607594974937088,39660499758475535974400⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch9OK : batch9.all valid=true := by decide +kernel

private def batch10 : List Row := [⟨12148,2314920577212612676,20328311969227925880832⟩,⟨12054,2449993383809122305,38848843019232315703296⟩,⟨12045,20752727820411602946,47998428079792253304832⟩,⟨11995,19599735947068964896,77660792550317212303360⟩,⟨11968,18518801942642425856,39439138829591021355008⟩,⟨11890,23058430160889970690,77513218597727535890432⟩,⟨11887,2882321354240032832,12728253410859590615040⟩,⟨11852,2314850484422180864,19738016158869220229120⟩,⟨11788,2306159668570898432,10883579003488635453440⟩,⟨11750,578853289605468288,10514644122014444421120⟩,⟨11709,220676381749805056,20328311969227925880832⟩,⟨11651,13835058124003737616,78324875336970756161536⟩,⟨11618,9516106012633858114,303670300941406638702592⟩,⟨11550,18518801667781039104,11436981325699922001920⟩,⟨11533,2900318194390532096,47924641103497415098368⟩,⟨11511,1154047679391727744,10293283193129929801728⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch10OK : batch10.all valid=true := by decide +kernel

private def batch11 : List Row := [⟨11509,18518801944773001216,76996709763663668445184⟩,⟨11503,18446744365800914944,19442868253689867403264⟩,⟨11499,23130487686174937088,305883910230251784896512⟩,⟨11465,6989586621679010176,303891661870291153321984⟩,⟨11380,9367487225601720324,12322425041237980479488⟩,⟨11336,2342434756188176512,11400087837552502898688⟩,⟨11322,22553182509989889,9998135287950576975872⟩,⟨11319,4899916463306967040,19996270575901153951744⟩,⟨11315,9225624111546376256,19885590111458896642048⟩,⟨11279,19599665586906857536,16638963154486015557632⟩,⟨11264,18590876854038626304,20992394755881469739008⟩,⟨11240,468374361271697408,14683608282672803086336⟩,⟨11228,20406935817814016,9998135287950576975872⟩,⟨11226,9223385230996406273,10883579003488635453440⟩,⟨11213,22553182509989892,9998135287950576975872⟩,⟨11206,153192756074840192,10293283193129929801728⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch11OK : batch11.all valid=true := by decide +kernel

private def batch12 : List Row := [⟨11071,4615063718148177924,38775056042937477496832⟩,⟨11058,18608873660294897672,303301366059932447670272⟩,⟨11019,1441152018197512712,11141833420520569176064⟩,⟨10927,18446884845826080896,12064170624206046756864⟩,⟨10876,2522015791335866376,24312808689149189029888⟩,⟨10871,1155173321600402440,10293283193129929801728⟩,⟨10863,362539770003374080,12211744576795723169792⟩,⟨10810,396316767250546688,23870086831380159791104⟩,⟨10745,3458834882598289408,24128341248412093513728⟩,⟨10741,9295438426985726992,12580679458269914202112⟩,⟨10734,162129861463253504,9998135287950576975872⟩,⟨10731,1442277781202288640,11658342254584436621312⟩,⟨10615,18448996973034897416,20475885921817602293760⟩,⟨10598,1441151950015037440,12211744576795723169792⟩,⟨10594,18455751279406759936,38848843019232315703296⟩,⟨10564,577621836582355264,10440857145719606214656⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch12OK : batch12.all valid=true := by decide +kernel

private def batch13 : List Row := [⟨10550,18446761734749298688,10551537610161863524352⟩,⟨10537,18591140737030555648,43017807179890674368512⟩,⟨10501,2594075584391020544,39217777900706506735616⟩,⟨10458,616993149218324480,40398369521423918039040⟩,⟨10457,9367489423953899520,21656477542535013597184⟩,⟨10381,2882303762054025216,21508903589945337184256⟩,⟨10345,9224498486519595008,11104939932373150072832⟩,⟨10333,9331458427911671936,24534169618033703649280⟩,⟨10304,18447869974186885120,38627482090347801083904⟩,⟨10292,432347763787694082,10883579003488635453440⟩,⟨10224,4620728402054225921,12211744576795723169792⟩,⟨10152,18464758480809492736,11400087837552502898688⟩,⟨10123,1297045488775726082,11141833420520569176064⟩,⟨10119,9259400836826529792,12322425041237980479488⟩,⟨10094,18446744146732384384,10293283193129929801728⟩,⟨10091,9223952579011018756,76111266048125609967616⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch13OK : batch13.all valid=true := by decide +kernel

private def batch14 : List Row := [⟨9970,585472349671786496,38332334185168448258048⟩,⟨9903,9367557593675333640,39660499758475535974400⟩,⟨9851,1175439502743797760,14646714794525383983104⟩,⟨9796,9655717601082671104,29293429589050767966208⟩,⟨9771,306279959034462208,10440857145719606214656⟩,⟨9759,2341872081647439872,12064170624206046756864⟩,⟨9744,81064931805429760,9998135287950576975872⟩,⟨9704,1189513252117151744,12322425041237980479488⟩,⟨9698,18554830464767492104,13724377590839906402304⟩,⟨9693,1170971087488434184,11104939932373150072832⟩,⟨9633,18734974725813960704,13207868756776038957056⟩,⟨9561,2452209997103235344,39439138829591021355008⟩,⟨9560,9227946005796749312,11547661790142179311616⟩,⟨9537,2323857416313374720,10883579003488635453440⟩,⟨9512,9367489423953920008,21656477542535013597184⟩,⟨9503,9295429699616899072,11436981325699922001920⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch14OK : batch14.all valid=true := by decide +kernel

private def batch15 : List Row := [⟨9472,4683743647094013952,19885590111458896642048⟩,⟨9428,725079540275085376,39439138829591021355008⟩,⟨9395,23058434490183712800,41099345796224881000448⟩,⟨9381,18554830464766443652,16897217571517949280256⟩,⟨9367,289358475082080256,9998135287950576975872⟩,⟨9319,4647714886313320448,38627482090347801083904⟩,⟨9312,6917669765129961488,22541921258073072074752⟩,⟨9291,10378545341292085280,29293429589050767966208⟩,⟨9251,288379911884767232,9998135287950576975872⟩,⟨9221,2594073389731676160,11141833420520569176064⟩,⟨9121,2306970010780696576,10440857145719606214656⟩,⟨9115,18446753007509962880,10514644122014444421120⟩,⟨9057,2377935788697452560,21508903589945337184256⟩,⟨9048,18447869984353828864,76111266048125609967616⟩,⟨8859,18446779326803214592,10551537610161863524352⟩,⟨8843,1158551005214801936,19996270575901153951744⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch15OK : batch15.all valid=true := by decide +kernel

private def batch16 : List Row := [⟨8796,18521053471856394240,13613697126397649092608⟩,⟨8792,579838454439870464,12211744576795723169792⟩,⟨8781,1224979107503669248,10551537610161863524352⟩,⟨8767,290526156430508034,19738016158869220229120⟩,⟨8681,2882303765812216064,12322425041237980479488⟩,⟨8651,23058438889303703616,85408425061275223982080⟩,⟨8650,108086399652069376,9998135287950576975872⟩,⟨8626,6935543428298309632,43903250895428732846080⟩,⟨8615,2310434569804840960,23870086831380159791104⟩,⟨8592,11529215595824288768,303080005131047933050880⟩,⟨8523,9223389767016644610,38332334185168448258048⟩,⟨8517,2449962595336062208,20328311969227925880832⟩,⟨8490,1441292618272079872,14683608282672803086336⟩,⟨8458,20752587101176856704,24903104499507894681600⟩,⟨8436,5206161169242390529,152222532096251219935232⟩,⟨8406,9547631210026631168,85408425061275223982080⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch16OK : batch16.all valid=true := by decide +kernel

private def batch17 : List Row := [⟨8390,18446749571267690754,38332334185168448258048⟩,⟨8251,2308376284071198736,38627482090347801083904⟩,⟨8207,18447870008513005568,12211744576795723169792⟩,⟨8190,19599666129147002880,39992541151802307903488⟩,⟨8133,9799833888670875650,12838933875301847924736⟩,⟨8027,9223512843599479808,10514644122014444421120⟩,⟨8016,9223374304597541120,10293283193129929801728⟩,⟨8003,4620693252043964672,10514644122014444421120⟩,⟨7951,20752727820411863072,41652748118436167548928⟩,⟨7950,4611791572080525316,38332334185168448258048⟩,⟨7925,19599665586939887872,21103075220323727048704⟩,⟨7887,9259400868233478147,20475885921817602293760⟩,⟨7803,18451282858782753792,39476032317738440458240⟩,⟨7769,9232381435166326785,14572927818230545776640⟩,⟨7664,49539596169510928,10514644122014444421120⟩,⟨7640,9511743150494974208,151964277679219286212608⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch17OK : batch17.all valid=true := by decide +kernel

private def batch18 : List Row := [⟨7612,6917529033010315264,21730264518829851803648⟩,⟨7586,1225260573623586816,11400087837552502898688⟩,⟨7508,2377900620431491204,10551537610161863524352⟩,⟨7495,18446757267851182592,10551537610161863524352⟩,⟨7429,5188147870242439234,11584555278289598414848⟩,⟨7392,19599665612676157440,24386595665444027236352⟩,⟨7391,2452209997237453056,21730264518829851803648⟩,⟨7374,1153488852623556609,10293283193129929801728⟩,⟨7367,594475185713709056,10440857145719606214656⟩,⟨7364,18446752878392541696,10440857145719606214656⟩,⟨7341,11529215054658404484,28740027266839481417728⟩,⟨7313,18448995907887170048,19959377087753734848512⟩,⟨7282,649644246382428160,20549672898112440500224⟩,⟨7274,18482843239615299584,39734286734770374180864⟩,⟨7265,1153488852623556612,10293283193129929801728⟩,⟨7245,153192756074840320,10293283193129929801728⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch18OK : batch18.all valid=true := by decide +kernel

private def batch19 : List Row := [⟨7205,24211351596743819328,90093898055997450092544⟩,⟨7167,9225623854922076160,19885590111458896642048⟩,⟨7133,9225628234850238464,11326300861257664692224⟩,⟨7120,56294995342131210,10883579003488635453440⟩,⟨7119,1733885856537708544,24386595665444027236352⟩,⟨7110,4611968592916905984,19442868253689867403264⟩,⟨7093,1297036709863620864,10551537610161863524352⟩,⟨7059,18735537400083120640,16749643618928272867328⟩,⟨7006,9367487500882296832,40398369521423918039040⟩,⟨6999,9225624111546384386,19885590111458896642048⟩,⟨6997,10376293561325846528,16638963154486015557632⟩,⟨6922,19599674374409553920,24976891475802732888064⟩,⟨6888,20770601481433907200,45231416468735820562432⟩,⟨6872,1162069441350467616,20328311969227925880832⟩,⟨6847,2377901702830359552,38627482090347801083904⟩,⟨6769,18449277348500209672,12617572946417333305344⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch19OK : batch19.all valid=true := by decide +kernel

private def batch20 : List Row := [⟨6740,9259400851590479880,11400087837552502898688⟩,⟨6658,594492743015989248,12064170624206046756864⟩,⟨6623,3459327463791263744,22062305912156623732736⟩,⟨6613,9232381435166326816,14572927818230545776640⟩,⟨6468,18451247948231606336,14572927818230545776640⟩,⟨6450,13835058056356036610,77218070692548183064576⟩,⟨6444,9259400868233478184,20475885921817602293760⟩,⟨6429,9259400870380961794,38848843019232315703296⟩,⟨6399,441352763515863048,38848843019232315703296⟩,⟨6365,19023205376314048512,24903104499507894681600⟩,⟨6343,720575940514283520,10883579003488635453440⟩,⟨6311,738590341040439296,76627774882189477412864⟩,⟨6310,18446746308168384512,10883579003488635453440⟩,⟨6297,9367487293650632705,20549672898112440500224⟩,⟨6291,9295429905771135232,20549672898112440500224⟩,⟨6273,27742173704669364352,83268602748724915994624⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch20OK : batch20.all valid=true := by decide +kernel

private def batch21 : List Row := [⟨6259,2449966993382576160,12211744576795723169792⟩,⟨6256,2324138882699887136,11326300861257664692224⟩,⟨6208,18485024670676418688,15679732462653118873600⟩,⟨6183,2594073393955344896,20328311969227925880832⟩,⟨6157,18464759022058733568,14683608282672803086336⟩,⟨6127,2594073522804363265,12211744576795723169792⟩,⟨6014,9799832798285004804,42907126715448417058816⟩,⟨5976,594615888368369680,38627482090347801083904⟩,⟨5936,2449993381800050688,12322425041237980479488⟩,⟨5921,9511606811053039616,21767158006977270906880⟩,⟨5918,4683743749904564224,11104939932373150072832⟩,⟨5899,1170940301163036672,19738016158869220229120⟩,⟨5869,1441222249506930720,14646714794525383983104⟩,⟨5832,47287796087425024,10440857145719606214656⟩,⟨5771,1729383356698722304,11547661790142179311616⟩,⟨5706,9367522409323692032,12728253410859590615040⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch21OK : batch21.all valid=true := by decide +kernel

private def batch22 : List Row := [⟨5690,18518802767259254784,12617572946417333305344⟩,⟨5686,1157425653990293760,10440857145719606214656⟩,⟨5636,2306265221679284288,38332334185168448258048⟩,⟨5624,9223654061591560192,11031152956078311866368⟩,⟨5556,4638707616193724416,24017660783969836204032⟩,⟨5522,9367557593675350016,20881714291439212429312⟩,⟨5511,18518801668284358912,38885736507379734806528⟩,⟨5505,18446762215651444736,11031152956078311866368⟩,⟨5502,18447869977911361548,38627482090347801083904⟩,⟨5494,9297681430840606736,13355442709365715369984⟩,⟨5443,580965451983486976,10440857145719606214656⟩,⟨5424,18734974467041132592,21767158006977270906880⟩,⟨5273,9511637597647142912,151964277679219286212608⟩,⟨5216,18448010711106863104,14683608282672803086336⟩,⟨5158,19599665612944573440,39918754175507469697024⟩,⟨5151,4917930793088598032,43017807179890674368512⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch22OK : batch22.all valid=true := by decide +kernel

private def batch23 : List Row := [⟨5078,2308235546515742724,12064170624206046756864⟩,⟨5060,865817028361978882,12580679458269914202112⟩,⟨5052,19703248403333120,9998135287950576975872⟩,⟨5039,18518837126997475332,13355442709365715369984⟩,⟨5014,580981944117886992,10514644122014444421120⟩,⟨4989,19608672777579544576,81239460900616865316864⟩,⟨4963,612507141541986816,38627482090347801083904⟩,⟨4960,4755818799763030528,20549672898112440500224⟩,⟨4939,577591050256781328,10293283193129929801728⟩,⟨4884,4620694317193757952,11031152956078311866368⟩,⟨4865,1224996690831900672,19959377087753734848512⟩,⟨4842,18448995907887170560,19959377087753734848512⟩,⟨4792,90072062340628482,9998135287950576975872⟩,⟨4791,19599666677832220928,15716625950800537976832⟩,⟨4779,578149877043691520,38627482090347801083904⟩,⟨4770,1155173579298963712,19442868253689867403264⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch23OK : batch23.all valid=true := by decide +kernel

private def batch24 : List Row := [⟨4767,2308095908606115872,10440857145719606214656⟩,⟨4740,9232396828564062208,11547661790142179311616⟩,⟨4728,1161930902889038080,10514644122014444421120⟩,⟨4689,11529215080445018112,15126330140441832325120⟩,⟨4679,324540648684781568,12064170624206046756864⟩,⟨4674,1225014283016869888,11326300861257664692224⟩,⟨4655,4611756387172090120,9998135287950576975872⟩,⟨4595,18464828840963244034,11658342254584436621312⟩,⟨4569,9225626035693289472,76111266048125609967616⟩,⟨4560,18446745450246572032,38332334185168448258048⟩,⟨4547,4935945191598194696,22615708234367910281216⟩,⟨4529,578714751142461448,19442868253689867403264⟩,⟨4520,648799821320175616,19996270575901153951744⟩,⟨4507,4656722014701096968,20881714291439212429312⟩,⟨4441,324261372194996224,19442868253689867403264⟩,⟨4437,1153488852623556672,10293283193129929801728⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch24OK : batch24.all valid=true := by decide +kernel

private def batch25 : List Row := [⟨4416,9802084588976078856,85408425061275223982080⟩,⟨4376,2377918195706102272,39217777900706506735616⟩,⟨4365,9367487259357479424,20549672898112440500224⟩,⟨4308,2310355407082618880,12064170624206046756864⟩,⟨4298,2612087783891664900,40841091379192947277824⟩,⟨4270,1163054604036870144,21508903589945337184256⟩,⟨4246,585538322449891328,38627482090347801083904⟩,⟨4207,612490648834113536,10514644122014444421120⟩,⟨4151,585469051069794305,10440857145719606214656⟩,⟨4145,4688247212159799296,76627774882189477412864⟩,⟨4100,578712689572904960,10293283193129929801728⟩,⟨4098,6917529578470653952,302784857225868580225024⟩,⟨4087,1297045488775727105,11141833420520569176064⟩,⟨3987,19023767778113880128,78730703706592366297088⟩,⟨3964,18446749021512409088,38332334185168448258048⟩,⟨3958,324540648147419152,10551537610161863524352⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch25OK : batch25.all valid=true := by decide +kernel

private def batch26 : List Row := [⟨3934,594756625790140424,20328311969227925880832⟩,⟨3920,2305844660630716416,9998135287950576975872⟩,⟨3909,4620693286435160065,19738016158869220229120⟩,⟨3899,27670116385442267648,23058430092136939520000⟩,⟨3869,4620728470773694976,14572927818230545776640⟩,⟨3856,378302370848702464,14646714794525383983104⟩,⟨3851,9232379273153609728,21508903589945337184256⟩,⟨3838,18590859399224623136,39439138829591021355008⟩,⟨3805,18447871074335981568,14572927818230545776640⟩,⟨3774,11529215081504047104,77254964180695602167808⟩,⟨3760,27670116144924070144,25161358916539828404224⟩,⟨3660,290482450845402112,9998135287950576975872⟩,⟨3652,1224979133004513856,19738016158869220229120⟩,⟨3620,56294995342131330,10883579003488635453440⟩,⟨3574,2306406508931334144,10293283193129929801728⟩,⟨3570,18446762215651475464,11031152956078311866368⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch26OK : batch26.all valid=true := by decide +kernel

private def batch27 : List Row := [⟨3519,18446814459633615872,19738016158869220229120⟩,⟨3513,1155208488859731968,10551537610161863524352⟩,⟨3492,1162069441350107136,20328311969227925880832⟩,⟨3451,5188151168777338884,12617572946417333305344⟩,⟨3448,9223937186921971712,38627482090347801083904⟩,⟨3391,2377900620465569792,11031152956078311866368⟩,⟨3389,9225624936180089216,11141833420520569176064⟩,⟨3374,18464776064406127616,24017660783969836204032⟩,⟨3369,6917599396385792000,22062305912156623732736⟩,⟨3363,9241667910345162756,42759552762858740645888⟩,⟨3346,18482773420618547456,39439138829591021355008⟩,⟨3345,27958346486783148034,86921058075319407214592⟩,⟨3285,18482772879352004609,12506892481975075995648⟩,⟨3263,2344123607120087040,12580679458269914202112⟩,⟨3243,9241386985220734976,12322425041237980479488⟩,⟨3240,9259400851590480000,11400087837552502898688⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch27OK : batch27.all valid=true := by decide +kernel

private def batch28 : List Row := [⟨3180,5188146787910688772,20586566386259859603456⟩,⟨3151,75435293892689920,19442868253689867403264⟩,⟨3141,1190076202874830848,40398369521423918039040⟩,⟨3129,504403158265511938,11547661790142179311616⟩,⟨3101,9296555530799547400,28740027266839481417728⟩,⟨3086,18446744279868014593,19442868253689867403264⟩,⟨3063,11529223842228600833,15716625950800537976832⟩,⟨2985,18446761803351334912,10551537610161863524352⟩,⟨2957,2341871943671677952,10551537610161863524352⟩,⟨2945,18590860361313812481,24017660783969836204032⟩,⟨2941,18458003072777980416,77218070692548183064576⟩,⟨2917,15762599031341056,19442868253689867403264⟩,⟨2907,2884555561331195904,16638963154486015557632⟩,⟨2892,1765411056076718208,78620023242150108987392⟩,⟨2864,18446746290986549248,10440857145719606214656⟩,⟨2859,315251973915935296,12211744576795723169792⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch28OK : batch28.all valid=true := by decide +kernel

private def batch29 : List Row := [⟨2846,18483054345772335108,28740027266839481417728⟩,⟨2775,18518942405237932033,22025412424009204629504⟩,⟨2768,23076444492802293760,25677867750603695849472⟩,⟨2767,2882303898956072448,76406413953304962793472⟩,⟨2723,20824644678037012480,59140261500312822480896⟩,⟨2683,1224983496726937600,38627482090347801083904⟩,⟨2673,2886807361152876576,43202274620627769884672⟩,⟨2638,2594082181458427916,11400087837552502898688⟩,⟨2605,2306968945627759104,19442868253689867403264⟩,⟨2570,10376328725842100352,152185638608103800832000⟩,⟨2541,1729945207132128256,39734286734770374180864⟩,⟨2530,324267969314029568,10440857145719606214656⟩,⟨2503,2594354860618940416,21730264518829851803648⟩,⟨2440,4612952656896327682,38627482090347801083904⟩,⟨2411,19671723172893294592,44419759729492600291328⟩,⟨2370,18455751273100607552,19996270575901153951744⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch29OK : batch29.all valid=true := by decide +kernel

private def batch30 : List Row := [⟨2349,4683884349972545536,38885736507379734806528⟩,⟨2295,18590859279502147585,11584555278289598414848⟩,⟨2276,1441154080318717952,39217777900706506735616⟩,⟨2274,2314920577212613152,20328311969227925880832⟩,⟨2228,4901042294485943040,13170975268628619853824⟩,⟨2201,9224515528947697664,38775056042937477496832⟩,⟨2101,9228016373970507776,23870086831380159791104⟩,⟨2098,5766859322852114440,47703280174612900478976⟩,⟨2088,18447026648198152200,20328311969227925880832⟩,⟨2087,4612829510520275016,10551537610161863524352⟩,⟨2037,5189272671176622080,24423489153591446339584⟩,⟨2014,5764748260526784520,77218070692548183064576⟩,⟨1985,18482913609290874880,47481919245728385859584⟩,⟨1880,198158383872753664,12211744576795723169792⟩,⟨1827,11529285414813171968,41505174165846491136000⟩,⟨1771,9259400870917832704,76406413953304962793472⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch30OK : batch30.all valid=true := by decide +kernel

private def batch31 : List Row := [⟨1765,18518801942625419272,12580679458269914202112⟩,⟨1764,19023204860909584388,16638963154486015557632⟩,⟨1608,184788322210545680,11547661790142179311616⟩,⟨1569,18446779275269898241,19738016158869220229120⟩,⟨1550,18446748609731895296,38332334185168448258048⟩,⟨1527,4616189626644726016,10440857145719606214656⟩,⟨1517,5197153969985814656,47740173662760319582208⟩,⟨1482,10376294091754315776,24386595665444027236352⟩,⟨1455,1171006271862603808,20328311969227925880832⟩,⟨1446,73218678317121552,9998135287950576975872⟩,⟨1426,9224497941077557248,11031152956078311866368⟩,⟨1424,18482772939984863248,11547661790142179311616⟩,⟨1408,612559918620213248,12211744576795723169792⟩,⟨1350,433471464134411266,11141833420520569176064⟩,⟨1333,19608672779718623236,45231416468735820562432⟩,⟨1203,1224979648400588812,12064170624206046756864⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch31OK : batch31.all valid=true := by decide +kernel

private def batch32 : List Row := [⟨1187,4756364158604148744,39439138829591021355008⟩,⟨1101,9223373274006683648,19442868253689867403264⟩,⟨1098,4648277765399773760,20549672898112440500224⟩,⟨1078,2306128882236915736,10293283193129929801728⟩,⟨1074,9241404027550826504,14683608282672803086336⟩,⟨1064,9223442439967080576,10883579003488635453440⟩,⟨1006,308496574609096960,38627482090347801083904⟩,⟨925,27670116145192501312,48514936913856120750080⟩,⟨891,154248287237505032,10883579003488635453440⟩,⟨843,580999536303407360,19738016158869220229120⟩,⟨840,900719925625094144,15126330140441832325120⟩,⟨825,1170935971835805762,10883579003488635453440⟩,⟨818,9799832797748265024,24091447760264674410496⟩,⟨817,4611967630843314688,10293283193129929801728⟩,⟨813,11529250230440558626,47740173662760319582208⟩,⟨801,2308657759182127104,11141833420520569176064⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch32OK : batch32.all valid=true := by decide +kernel

private def batch33 : List Row := [⟨766,18446814447822438408,10551537610161863524352⟩,⟨710,3459890413744160896,24386595665444027236352⟩,⟨667,720575957569634304,10514644122014444421120⟩,⟨645,2882303898956073216,76406413953304962793472⟩,⟨575,1297056483892002824,23870086831380159791104⟩,⟨561,4899933986899361808,20771033826996955119616⟩,⟨537,612559918066958336,20328311969227925880832⟩,⟨477,576566305453244417,10293283193129929801728⟩,⟨423,108649341010330112,10440857145719606214656⟩,⟨376,648659083847532544,11326300861257664692224⟩,⟨319,306279959035381760,10440857145719606214656⟩,⟨302,27670116144926195712,48035321567939672408064⟩,⟨293,4612266562718531584,10551537610161863524352⟩,⟨258,9225624936180089872,11141833420520569176064⟩,⟨251,23058438888498659328,78693810218444947193856⟩,⟨204,18518803866771914752,76996709763663668445184⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch33OK : batch33.all valid=true := by decide +kernel

private def batch34 : List Row := [⟨164,145258680168890368,9998135287950576975872⟩,⟨140,184647584990629888,38627482090347801083904⟩,⟨137,9224498486520578048,19885590111458896642048⟩,⟨82,18482777268775092226,39439138829591021355008⟩,⟨59,23058430367082217472,85260851108685547569152⟩,⟨48,2323857412018143364,10440857145719606214656⟩,⟨45,27674619710191699456,58181030808479925796864⟩,⟨21,2310346643737673729,10440857145719606214656⟩,⟨3,18449558823543832576,151669129774039933386752⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem batch34OK : batch34.all valid=true := by decide +kernel

private theorem allAppendOK {α : Type} (check : α → Bool) (left right : List α)
    (l : left.all check=true) (r : right.all check=true) :
    (left ++ right).all check=true := by
  simp only [List.all_append,l,r,Bool.and_self]

private def suffix34 : List Row := batch34
private theorem suffix34OK : suffix34.all valid=true := batch34OK

private def suffix33 : List Row := batch33 ++ suffix34
private theorem suffix33OK : suffix33.all valid=true :=
  allAppendOK valid batch33 suffix34 batch33OK suffix34OK

private def suffix32 : List Row := batch32 ++ suffix33
private theorem suffix32OK : suffix32.all valid=true :=
  allAppendOK valid batch32 suffix33 batch32OK suffix33OK

private def suffix31 : List Row := batch31 ++ suffix32
private theorem suffix31OK : suffix31.all valid=true :=
  allAppendOK valid batch31 suffix32 batch31OK suffix32OK

private def suffix30 : List Row := batch30 ++ suffix31
private theorem suffix30OK : suffix30.all valid=true :=
  allAppendOK valid batch30 suffix31 batch30OK suffix31OK

private def suffix29 : List Row := batch29 ++ suffix30
private theorem suffix29OK : suffix29.all valid=true :=
  allAppendOK valid batch29 suffix30 batch29OK suffix30OK

private def suffix28 : List Row := batch28 ++ suffix29
private theorem suffix28OK : suffix28.all valid=true :=
  allAppendOK valid batch28 suffix29 batch28OK suffix29OK

private def suffix27 : List Row := batch27 ++ suffix28
private theorem suffix27OK : suffix27.all valid=true :=
  allAppendOK valid batch27 suffix28 batch27OK suffix28OK

private def suffix26 : List Row := batch26 ++ suffix27
private theorem suffix26OK : suffix26.all valid=true :=
  allAppendOK valid batch26 suffix27 batch26OK suffix27OK

private def suffix25 : List Row := batch25 ++ suffix26
private theorem suffix25OK : suffix25.all valid=true :=
  allAppendOK valid batch25 suffix26 batch25OK suffix26OK

private def suffix24 : List Row := batch24 ++ suffix25
private theorem suffix24OK : suffix24.all valid=true :=
  allAppendOK valid batch24 suffix25 batch24OK suffix25OK

private def suffix23 : List Row := batch23 ++ suffix24
private theorem suffix23OK : suffix23.all valid=true :=
  allAppendOK valid batch23 suffix24 batch23OK suffix24OK

private def suffix22 : List Row := batch22 ++ suffix23
private theorem suffix22OK : suffix22.all valid=true :=
  allAppendOK valid batch22 suffix23 batch22OK suffix23OK

private def suffix21 : List Row := batch21 ++ suffix22
private theorem suffix21OK : suffix21.all valid=true :=
  allAppendOK valid batch21 suffix22 batch21OK suffix22OK

private def suffix20 : List Row := batch20 ++ suffix21
private theorem suffix20OK : suffix20.all valid=true :=
  allAppendOK valid batch20 suffix21 batch20OK suffix21OK

private def suffix19 : List Row := batch19 ++ suffix20
private theorem suffix19OK : suffix19.all valid=true :=
  allAppendOK valid batch19 suffix20 batch19OK suffix20OK

private def suffix18 : List Row := batch18 ++ suffix19
private theorem suffix18OK : suffix18.all valid=true :=
  allAppendOK valid batch18 suffix19 batch18OK suffix19OK

private def suffix17 : List Row := batch17 ++ suffix18
private theorem suffix17OK : suffix17.all valid=true :=
  allAppendOK valid batch17 suffix18 batch17OK suffix18OK

private def suffix16 : List Row := batch16 ++ suffix17
private theorem suffix16OK : suffix16.all valid=true :=
  allAppendOK valid batch16 suffix17 batch16OK suffix17OK

private def suffix15 : List Row := batch15 ++ suffix16
private theorem suffix15OK : suffix15.all valid=true :=
  allAppendOK valid batch15 suffix16 batch15OK suffix16OK

private def suffix14 : List Row := batch14 ++ suffix15
private theorem suffix14OK : suffix14.all valid=true :=
  allAppendOK valid batch14 suffix15 batch14OK suffix15OK

private def suffix13 : List Row := batch13 ++ suffix14
private theorem suffix13OK : suffix13.all valid=true :=
  allAppendOK valid batch13 suffix14 batch13OK suffix14OK

private def suffix12 : List Row := batch12 ++ suffix13
private theorem suffix12OK : suffix12.all valid=true :=
  allAppendOK valid batch12 suffix13 batch12OK suffix13OK

private def suffix11 : List Row := batch11 ++ suffix12
private theorem suffix11OK : suffix11.all valid=true :=
  allAppendOK valid batch11 suffix12 batch11OK suffix12OK

private def suffix10 : List Row := batch10 ++ suffix11
private theorem suffix10OK : suffix10.all valid=true :=
  allAppendOK valid batch10 suffix11 batch10OK suffix11OK

private def suffix9 : List Row := batch9 ++ suffix10
private theorem suffix9OK : suffix9.all valid=true :=
  allAppendOK valid batch9 suffix10 batch9OK suffix10OK

private def suffix8 : List Row := batch8 ++ suffix9
private theorem suffix8OK : suffix8.all valid=true :=
  allAppendOK valid batch8 suffix9 batch8OK suffix9OK

private def suffix7 : List Row := batch7 ++ suffix8
private theorem suffix7OK : suffix7.all valid=true :=
  allAppendOK valid batch7 suffix8 batch7OK suffix8OK

private def suffix6 : List Row := batch6 ++ suffix7
private theorem suffix6OK : suffix6.all valid=true :=
  allAppendOK valid batch6 suffix7 batch6OK suffix7OK

private def suffix5 : List Row := batch5 ++ suffix6
private theorem suffix5OK : suffix5.all valid=true :=
  allAppendOK valid batch5 suffix6 batch5OK suffix6OK

private def suffix4 : List Row := batch4 ++ suffix5
private theorem suffix4OK : suffix4.all valid=true :=
  allAppendOK valid batch4 suffix5 batch4OK suffix5OK

private def suffix3 : List Row := batch3 ++ suffix4
private theorem suffix3OK : suffix3.all valid=true :=
  allAppendOK valid batch3 suffix4 batch3OK suffix4OK

private def suffix2 : List Row := batch2 ++ suffix3
private theorem suffix2OK : suffix2.all valid=true :=
  allAppendOK valid batch2 suffix3 batch2OK suffix3OK

private def suffix1 : List Row := batch1 ++ suffix2
private theorem suffix1OK : suffix1.all valid=true :=
  allAppendOK valid batch1 suffix2 batch1OK suffix2OK

private def suffix0 : List Row := batch0 ++ suffix1
private theorem suffix0OK : suffix0.all valid=true :=
  allAppendOK valid batch0 suffix1 batch0OK suffix1OK

private def rows : List Row := suffix0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem exactKeys : rows.map Row.offset = (((List.range 553).foldl (fun (z : ℕ × List ℕ) i => let v := z.1 + ((0x117290b431b1c47031a51260482061c3329040c091455040106103f19025c1c1c060f0d01311c180607041702193416290a01020f0c0d1a3915290b280b06112304121d0a0d3c2e18270120060176061607271711050c121540650f240f071e0f020a34020b01350b070b2e29351944161a012f210e0b0b050d3b0106481034010b0b0c012623200d38102b1516010501501a35011901290a223e6f182b32035e09321b4e03234026293a2144111602060422552c0e0304240f180c020d07870d275c33050835410407037411041e0e0d242b014c240c1d0c44481d04190379433437190c0f2806053c48011719091f2c210e0e300715281e64063a09bd102f040b0e561e01180b1745061b20161e108b2c11396a0b0d34011926542269181c1a4e0d422501110703171c1f0809142826220d010911223507024b2210194e1d52230a9112060f1e221620010d06120e0330191a1e7126280f03131e253d411004320c44220b060308331397393a074912080d19191a031537131732010c09031b0c270a05133c1a090d12090d420415280b390a1c182738062d020b641706180e0b0a1e0d050d211f0e6408202e04330615290339020f050611013c1614033c1d0a0c1c0f174e1c0c04180a0f1c050d4707012c280a2321231d0b1b3f1d29153613022e1b64030a0132171d69353806019c2713170a231b091402103a118210560314040a3a512230030f0701040c23382b16460e183c362f39110923072f28180337170b03181203 >>> (8*i)) &&& 255); (v,v::z.2)) (0,[])).2) := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem allOK : rows.all valid=true := suffix0OK

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro j listed
  rw [← exactKeys] at listed
  obtain ⟨r,seen,eq⟩ := List.mem_map.mp listed
  rw [← eq]
  exact row_sound r (List.all_eq_true.mp allOK r seen)

end WitnessLedger
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := WitnessLedger.answer
