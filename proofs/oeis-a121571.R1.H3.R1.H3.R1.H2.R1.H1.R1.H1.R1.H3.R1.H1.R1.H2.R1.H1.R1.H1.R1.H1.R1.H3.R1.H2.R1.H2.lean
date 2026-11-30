import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def highIds : List ℕ := (List.range 73).filter (fun i => decide (65 ≤ i))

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

private theorem allAppendOK {α : Type} (check : α → Bool) (left right : List α)
    (l : left.all check=true) (r : right.all check=true) :
    (left ++ right).all check=true := by
  simp only [List.all_append,l,r,Bool.and_self]

private def mark : List ℕ → ℕ
  | [] => 0
  | x :: xs => (1 <<< x) ||| mark xs

private theorem mark_mem (xs : List ℕ) (i : ℕ) :
    (mark xs).testBit i = true ↔ i∈xs := by
  induction xs with
  | nil => simp [mark]
  | cons x xs ih =>
    simp only [mark,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero,ih,List.mem_cons]
    exact or_congr (by omega) Iff.rfl

private def holes : List ℕ := (((List.range 553).foldl (fun (z : ℕ × List ℕ) i => let v := z.1 + ((0x117290b431b1c47031a51260482061c3329040c091455040106103f19025c1c1c060f0d01311c180607041702193416290a01020f0c0d1a3915290b280b06112304121d0a0d3c2e18270120060176061607271711050c121540650f240f071e0f020a34020b01350b070b2e29351944161a012f210e0b0b050d3b0106481034010b0b0c012623200d38102b1516010501501a35011901290a223e6f182b32035e09321b4e03234026293a2144111602060422552c0e0304240f180c020d07870d275c33050835410407037411041e0e0d242b014c240c1d0c44481d04190379433437190c0f2806053c48011719091f2c210e0e300715281e64063a09bd102f040b0e561e01180b1745061b20161e108b2c11396a0b0d34011926542269181c1a4e0d422501110703171c1f0809142826220d010911223507024b2210194e1d52230a9112060f1e221620010d06120e0330191a1e7126280f03131e253d411004320c44220b060308331397393a074912080d19191a031537131732010c09031b0c270a05133c1a090d12090d420415280b390a1c182738062d020b641706180e0b0a1e0d050d211f0e6408202e04330615290339020f050611013c1614033c1d0a0c1c0f174e1c0c04180a0f1c050d4707012c280a2321231d0b1b3f1d29153613022e1b64030a0132171d69353806019c2713170a231b091402103a118210560314040a3a512230030f0701040c23382b16460e183c362f39110923072f28180337170b03181203 >>> (8*i)) &&& 255); (v,v::z.2)) (0,[])).2)

private def chunk0 : List Row := [⟨9728,9225623836668464136,6419466937650923962368⟩,⟨9729,18446752869936799752,4021390208068682252288⟩,⟨9730,4755801206505373728,7489378093926077956096⟩,⟨9731,144766236398452736,6382573449503504859136⟩,⟨9732,288239172244734481,1733993942928697851904⟩,⟨9733,9223380832964583488,5718490662849961000960⟩,⟨9734,4612249251848650760,4021390208068682252288⟩,⟨9735,576812596158530048,5829171127292218310656⟩,⟨9736,1152921504606846999,1733993942928697851904⟩,⟨9737,9223372586610852928,3800029279184167632896⟩,⟨9738,4616189620269350914,7341804141336401543168⟩,⟨9739,1161929253625790976,6382573449503504859136⟩,⟨9740,324259178002513928,5718490662849961000960⟩,⟨9741,1153765929536978956,4242751136953196871680⟩,⟨9742,9227875636483260424,6603934378388019478528⟩,⟨9743,36029415494320130,1143698132569992200192⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk0OK : chunk0.all valid=true := by decide +kernel

private def chunk1 : List Row := [⟨9745,144150372582227976,1733993942928697851904⟩,⟨9746,2341872905744286724,6603934378388019478528⟩,⟨9747,4629701516482052104,4353431601395454181376⟩,⟨9748,4620693217716731936,7341804141336401543168⟩,⟨9749,594479686298372096,6603934378388019478528⟩,⟨9750,81064795440154640,2176715800697727090688⟩,⟨9751,1152991875499556880,2250502776992565297152⟩,⟨9752,146367005069543424,5275768805080931762176⟩,⟨9753,54060792009457665,3467987885857395703808⟩,⟨9754,27021597764223144,2914585563646109155328⟩,⟨9755,4611967493404115460,3800029279184167632896⟩,⟨9756,90089584733520384,5718490662849961000960⟩,⟨9757,5188147870242570248,8485502273906393743360⟩,⟨9758,18518801736467087872,8448608785758974640128⟩,⟨9760,94575600764715009,4353431601395454181376⟩,⟨9761,9511602447374614532,8042780416137364504576⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk1OK : chunk1.all valid=true := by decide +kernel

private def chunk2 : List Row := [⟨9762,612595102440751104,8042780416137364504576⟩,⟨9763,1155173854180540420,4021390208068682252288⟩,⟨9764,581034789394448400,7563165070220916162560⟩,⟨9765,4611686156403474434,5275768805080931762176⟩,⟨9766,54183933016899584,3467987885857395703808⟩,⟨9767,2322305996816408,1143698132569992200192⟩,⟨9768,2322237294116866,1143698132569992200192⟩,⟨9769,182677259885215746,8005886927989945401344⟩,⟨9770,4611686156017336322,5275768805080931762176⟩,⟨9772,1152956688983654408,3209733468825461981184⟩,⟨9773,18482772870795886720,6862188795419953201152⟩,⟨9774,6917529303592730632,8596182738348651053056⟩,⟨9775,576531258486554784,2250502776992565297152⟩,⟨9776,9223934986841784321,7341804141336401543168⟩,⟨9777,4611687117939083272,5275768805080931762176⟩,⟨9778,1155174403932684289,4021390208068682252288⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk2OK : chunk2.all valid=true := by decide +kernel

private def chunk3 : List Row := [⟨9779,648518346409509120,6308786473208666652672⟩,⟨9780,81099977664758786,5718490662849961000960⟩,⟨9781,37154834364760578,2029141848108050677760⟩,⟨9782,4647714815446354056,4242751136953196871680⟩,⟨9783,9241386452544126994,4501005553985130594304⟩,⟨9784,9259400834007957636,7784525999105430781952⟩,⟨9785,1441151881026994256,4353431601395454181376⟩,⟨9786,18446744348621030400,5718490662849961000960⟩,⟨9787,581316195651682305,6935975771714791407616⟩,⟨9788,2305913584116302848,3467987885857395703808⟩,⟨9789,4616189620269350913,7341804141336401543168⟩,⟨9790,290482201735200832,5570916710260284588032⟩,⟨9791,9223372071348733984,5570916710260284588032⟩,⟨9792,9223407221797289992,4021390208068682252288⟩,⟨9793,4611688767207505936,2287396265139984400384⟩,⟨9794,36029415494320129,1143698132569992200192⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk3OK : chunk3.all valid=true := by decide +kernel

private def chunk4 : List Row := [⟨9795,146367056877453568,2176715800697727090688⟩,⟨9797,20829698032402448,3947603231773844045824⟩,⟨9798,9225641428854507524,7858312975400268988416⟩,⟨9799,1153765929536978954,4242751136953196871680⟩,⟨9800,72340168526266440,2029141848108050677760⟩,⟨9801,1152939680908443652,3431094397709976600576⟩,⟨9802,38421334321528848,3357307421415138394112⟩,⟨9803,4616189618130255936,5829171127292218310656⟩,⟨9804,4755801206507440129,7489378093926077956096⟩,⟨9805,720575940379803720,6308786473208666652672⟩,⟨9806,342273571680157702,6825295307272534097920⟩,⟨9807,18446748472292934176,5792277639144799207424⟩,⟨9808,4755818798689288712,6862188795419953201152⟩,⟨9809,1153062516973109520,3800029279184167632896⟩,⟨9810,360287978780114944,3467987885857395703808⟩,⟨9811,4611686022722363521,2914585563646109155328⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk4OK : chunk4.all valid=true := by decide +kernel

private def chunk5 : List Row := [⟨9812,23058430092136955976,8928224131675422982144⟩,⟨9813,4611967493404115458,3800029279184167632896⟩,⟨9814,2310346677560934400,6308786473208666652672⟩,⟨9815,369295169444381200,7858312975400268988416⟩,⟨9816,4611686156403474433,5275768805080931762176⟩,⟨9817,432345839373910048,4021390208068682252288⟩,⟨9818,288239172244734476,1733993942928697851904⟩,⟨9819,2322237294116865,1143698132569992200192⟩,⟨9820,182677259885215745,8005886927989945401344⟩,⟨9821,4611686156017336321,5275768805080931762176⟩,⟨9822,9223372054168928768,2287396265139984400384⟩,⟨9823,63050394787381264,7489378093926077956096⟩,⟨9824,18455751277292814344,4574792530279968800768⟩,⟨9825,1161928708157079584,5829171127292218310656⟩,⟨9826,19599683170502975488,9149585060559937601536⟩,⟨9827,2306125583702097936,3467987885857395703808⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk5OK : chunk5.all valid=true := by decide +kernel

private def chunk6 : List Row := [⟨9828,13835093239654383632,9149585060559937601536⟩,⟨9829,1170935903116918800,5792277639144799207424⟩,⟨9830,92323792361095208,4242751136953196871680⟩,⟨9831,81099977664758785,5718490662849961000960⟩,⟨9832,37154834364760577,2029141848108050677760⟩,⟨9833,1729382325630271496,7895206463547688091648⟩,⟨9834,9241386452544126993,4501005553985130594304⟩,⟨9835,18049582883668240,1143698132569992200192⟩,⟨9836,126100789566900224,6677721354682857684992⟩,⟨9837,18446752878392508676,4058283696216101355520⟩,⟨9838,2307110746120520704,6714614842830276788224⟩,⟨9839,18446744073726339136,5570916710260284588032⟩,⟨9840,1188950439601635332,7489378093926077956096⟩,⟨9841,2310355407148679168,4353431601395454181376⟩,⟨9842,9259400834007957634,7784525999105430781952⟩,⟨9843,4611703610615529632,2250502776992565297152⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk6OK : chunk6.all valid=true := by decide +kernel

private def chunk7 : List Row := [⟨9844,4612813022141874176,6382573449503504859136⟩,⟨9845,4613940017265381376,6382573449503504859136⟩,⟨9846,1152956688987586568,3209733468825461981184⟩,⟨9847,576478344498380804,5275768805080931762176⟩,⟨9848,2341871806233184320,7341804141336401543168⟩,⟨9849,9295429643777605888,8374821809464136433664⟩,⟨9850,1153765929536978953,4242751136953196871680⟩,⟨9852,2413938196363608096,9002011107970261188608⟩,⟨9853,864691266028437504,6677721354682857684992⟩,⟨9854,18482772870728519952,4574792530279968800768⟩,⟨9855,2341872905744286721,6603934378388019478528⟩,⟨9856,9225641428854507522,7858312975400268988416⟩,⟨9857,342273571680157701,6825295307272534097920⟩,⟨9858,2305913446677348484,3357307421415138394112⟩,⟨9859,1152939680908443650,3431094397709976600576⟩,⟨9860,1152921779820298256,2029141848108050677760⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk7OK : chunk7.all valid=true := by decide +kernel

private def chunk8 : List Row := [⟨9861,20752587084030541856,8928224131675422982144⟩,⟨9862,9223372036888340481,3209733468825461981184⟩,⟨9863,49539595905335296,6382573449503504859136⟩,⟨9864,4611967493404115457,3800029279184167632896⟩,⟨9865,4647714815446354016,4242751136953196871680⟩,⟨9866,148620986995441664,5570916710260284588032⟩,⟨9867,145524761982664708,4021390208068682252288⟩,⟨9868,4611721204963737632,3800029279184167632896⟩,⟨9869,2306968926300405832,3467987885857395703808⟩,⟨9870,9511602447374614529,8042780416137364504576⟩,⟨9871,5764888998279381024,8928224131675422982144⟩,⟨9872,1155173854180540417,4021390208068682252288⟩,⟨9873,9012147057067072,1143698132569992200192⟩,⟨9874,576461860404989960,2029141848108050677760⟩,⟨9875,9223372192547373056,5718490662849961000960⟩,⟨9876,288239172244734474,1733993942928697851904⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk8OK : chunk8.all valid=true := by decide +kernel

private def chunk9 : List Row := [⟨9877,144406558657216516,5570916710260284588032⟩,⟨9878,2305913515396825608,3800029279184167632896⟩,⟨9879,2310628083951992834,6714614842830276788224⟩,⟨9880,18446744108203507780,3431094397709976600576⟩,⟨9881,594476251398275076,6382573449503504859136⟩,⟨9882,1153486653583605760,3467987885857395703808⟩,⟨9883,4611708008676721664,3467987885857395703808⟩,⟨9884,9367489423953887748,8005886927989945401344⟩,⟨9885,2594073385365932033,4353431601395454181376⟩,⟨9886,586453113976651776,9002011107970261188608⟩,⟨9887,11263946937860096,2250502776992565297152⟩,⟨9888,288301311831574528,3209733468825461981184⟩,⟨9889,577586927088178176,3431094397709976600576⟩,⟨9890,3461016314707984384,9002011107970261188608⟩,⟨9891,4616191817346449424,4316538113248035078144⟩,⟨9892,90089593331777536,5792277639144799207424⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk9OK : chunk9.all valid=true := by decide +kernel

private def chunk10 : List Row := [⟨9893,9259400834007957633,7784525999105430781952⟩,⟨9894,865007787803934784,8706863202790908362752⟩,⟨9895,18446752878392508674,4058283696216101355520⟩,⟨9896,576460906922255360,2914585563646109155328⟩,⟨9897,13510807472046600,2914585563646109155328⟩,⟨9898,1188950439601635330,7489378093926077956096⟩,⟨9899,18446744074254827648,3800029279184167632896⟩,⟨9900,1226105000699105280,8448608785758974640128⟩,⟨9901,4683778796837404677,6862188795419953201152⟩,⟨9902,73324231435225088,3357307421415138394112⟩,⟨9904,189151184357949444,7600058558368335265792⟩,⟨9905,576478344498380802,5275768805080931762176⟩,⟨9906,27022697309406208,3209733468825461981184⟩,⟨9907,9225641428854507521,7858312975400268988416⟩,⟨9908,6917537825881587776,8706863202790908362752⟩,⟨9909,582090251837653000,7600058558368335265792⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk10OK : chunk10.all valid=true := by decide +kernel

private def chunk11 : List Row := [⟨9910,1152939680908443649,3431094397709976600576⟩,⟨9911,1297037794341814336,7600058558368335265792⟩,⟨9912,4620693355255300128,7489378093926077956096⟩,⟨9913,2306405959334889472,3800029279184167632896⟩,⟨9914,9223935021186809856,6419466937650923962368⟩,⟨9915,342273571680157699,6825295307272534097920⟩,⟨9916,2305913446677348482,3357307421415138394112⟩,⟨9917,1297036692816924676,6382573449503504859136⟩,⟨9918,2305843146786865312,2029141848108050677760⟩,⟨9919,360287972337255424,5718490662849961000960⟩,⟨9920,9241386452544126988,4501005553985130594304⟩,⟨9921,9227875640911331336,6677721354682857684992⟩,⟨9922,882705664403570720,8891330643528003878912⟩,⟨9923,1154048538385055760,4058283696216101355520⟩,⟨9924,2323892592095265344,7600058558368335265792⟩,⟨9925,145524761982664706,4021390208068682252288⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk11OK : chunk11.all valid=true := by decide +kernel

private def chunk12 : List Row := [⟨9926,9223372036863262724,3209733468825461981184⟩,⟨9927,288239172244734473,1733993942928697851904⟩,⟨9928,18446823238546784260,7600058558368335265792⟩,⟨9929,1152921779552124992,2914585563646109155328⟩,⟨9930,2310628083951992833,6714614842830276788224⟩,⟨9931,1152921504606846991,1733993942928697851904⟩,⟨9932,4900479344540909824,8116567392432202711040⟩,⟨9933,4611835552025542672,5829171127292218310656⟩,⟨9934,9295429631966707744,6825295307272534097920⟩,⟨9935,144406558657216514,5570916710260284588032⟩,⟨9936,2342434756190339072,6862188795419953201152⟩,⟨9937,159978941841472,1143698132569992200192⟩,⟨9938,18446744108203507778,3431094397709976600576⟩,⟨9939,594476251398275074,6382573449503504859136⟩,⟨9940,18448996973034865184,6825295307272534097920⟩,⟨9941,4647714952885308416,4353431601395454181376⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk12OK : chunk12.all valid=true := by decide +kernel

private def chunk13 : List Row := [⟨9942,9367489423953887746,8005886927989945401344⟩,⟨9943,4611690966229712964,2287396265139984400384⟩,⟨9944,648518346341426176,5829171127292218310656⟩,⟨9945,81064795440154632,2176715800697727090688⟩,⟨9946,18446752878392508673,4058283696216101355520⟩,⟨9947,78848727606886400,8374821809464136433664⟩,⟨9948,578712964433969160,6308786473208666652672⟩,⟨9949,1188950439601635329,7489378093926077956096⟩,⟨9950,2594073419725176848,4464112065837711491072⟩,⟨9951,3659178992730112,3209733468825461981184⟩,⟨9952,1224979098812547088,4242751136953196871680⟩,⟨9953,18446746547610722308,4058283696216101355520⟩,⟨9954,578716950163623940,5792277639144799207424⟩,⟨9955,4611690416742338576,2176715800697727090688⟩,⟨9956,576478344498380801,5275768805080931762176⟩,⟨9957,9225623836668464132,6419466937650923962368⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk13OK : chunk13.all valid=true := by decide +kernel

private def chunk14 : List Row := [⟨9958,18446752869936799748,4021390208068682252288⟩,⟨9959,4683778796837404675,6862188795419953201152⟩,⟨9960,9223380832964581376,5718490662849961000960⟩,⟨9961,18446745310660202496,6308786473208666652672⟩,⟨9962,189151184357949442,7600058558368335265792⟩,⟨9963,4612249251848650756,4021390208068682252288⟩,⟨9964,578721348344348928,4058283696216101355520⟩,⟨9965,2330964785102880,1733993942928697851904⟩,⟨9966,153124586354966528,3357307421415138394112⟩,⟨9967,2305913446677348481,3357307421415138394112⟩,⟨9968,18446761665962706048,7341804141336401543168⟩,⟨9969,324259178002513924,5718490662849961000960⟩,⟨9971,9227875636483260420,6603934378388019478528⟩,⟨9972,18590894463337365512,8891330643528003878912⟩,⟨9973,10133374576361488,2914585563646109155328⟩,⟨9974,144150372582227972,1733993942928697851904⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk14OK : chunk14.all valid=true := by decide +kernel

private def chunk15 : List Row := [⟨9975,1297036692816924674,6382573449503504859136⟩,⟨9976,145524761982664705,4021390208068682252288⟩,⟨9977,4616189618126062080,4021390208068682252288⟩,⟨9978,9241386452544126986,4501005553985130594304⟩,⟨9979,18446884811231986688,6382573449503504859136⟩,⟨9980,1441151881026994248,4353431601395454181376⟩,⟨9981,648535938527928320,7600058558368335265792⟩,⟨9982,1153202979583705152,2250502776992565297152⟩,⟨9983,27021597764223140,2914585563646109155328⟩,⟨9984,9223372036863262722,3209733468825461981184⟩,⟨9985,9992361673228544,5792277639144799207424⟩,⟨9986,144406558657216513,5570916710260284588032⟩,⟨9987,288872490942349312,4058283696216101355520⟩,⟨9988,4611688767207505928,2287396265139984400384⟩,⟨9989,18446744108203507777,3431094397709976600576⟩,⟨9990,594476251398275073,6382573449503504859136⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk15OK : chunk15.all valid=true := by decide +kernel

private def chunk16 : List Row := [⟨9991,54078379900534832,3431094397709976600576⟩,⟨9992,20829698032402440,3947603231773844045824⟩,⟨9993,9367489423953887745,8005886927989945401344⟩,⟨9994,576469548396478532,2029141848108050677760⟩,⟨9995,153123486842228864,5570916710260284588032⟩,⟨9996,2322305996816404,1143698132569992200192⟩,⟨9997,38421334321528840,3357307421415138394112⟩,⟨9998,18735119585396130048,9149585060559937601536⟩,⟨9999,648799829907996676,6862188795419953201152⟩,⟨10000,2341871806232659016,4058283696216101355520⟩,⟨10001,4611690966229712962,2287396265139984400384⟩,⟨10002,18446744348855898128,3467987885857395703808⟩,⟨10003,6917529303592730628,8596182738348651053056⟩,⟨10004,1153062516973109512,3800029279184167632896⟩,⟨10005,18447869973616398496,6603934378388019478528⟩,⟨10006,4611687117939083268,5275768805080931762176⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk16OK : chunk16.all valid=true := by decide +kernel

private def chunk17 : List Row := [⟨10007,3459890413729480706,8928224131675422982144⟩,⟨10008,653021948116205824,8485502273906393743360⟩,⟨10009,4611703644973301792,3800029279184167632896⟩,⟨10010,369295169444381192,7858312975400268988416⟩,⟨10011,18446746547610722306,4058283696216101355520⟩,⟨10012,578716950163623938,5792277639144799207424⟩,⟨10013,189151184357949441,7600058558368335265792⟩,⟨10014,9223372311799792384,3357307421415138394112⟩,⟨10015,9225623836668464130,6419466937650923962368⟩,⟨10016,18446752869936799746,4021390208068682252288⟩,⟨10017,18446884828394553472,4316538113248035078144⟩,⟨10018,4899916394847536132,4464112065837711491072⟩,⟨10019,4504871004798976,1143698132569992200192⟩,⟨10020,225179981368537088,6714614842830276788224⟩,⟨10021,4612249251848650754,4021390208068682252288⟩,⟨10022,2306125583702097928,3467987885857395703808⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk17OK : chunk17.all valid=true := by decide +kernel

private def chunk18 : List Row := [⟨10023,13835093239654383624,9149585060559937601536⟩,⟨10024,1170935903116918792,5792277639144799207424⟩,⟨10025,13835058089658679298,8928224131675422982144⟩,⟨10026,1297036692816924673,6382573449503504859136⟩,⟨10027,324259178002513922,5718490662849961000960⟩,⟨10028,1153765929536978950,4242751136953196871680⟩,⟨10029,9241386452544126985,4501005553985130594304⟩,⟨10030,18049582883668232,1143698132569992200192⟩,⟨10031,145254282122232320,3431094397709976600576⟩,⟨10032,144150372582227970,1733993942928697851904⟩,⟨10033,9223372043297358080,5570916710260284588032⟩,⟨10034,4629701516482052098,4353431601395454181376⟩,⟨10035,9223372036863262721,3209733468825461981184⟩,⟨10036,9241386711315906576,7858312975400268988416⟩,⟨10037,18446823238546784257,7600058558368335265792⟩,⟨10038,37717646879244416,3357307421415138394112⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk18OK : chunk18.all valid=true := by decide +kernel

private def chunk19 : List Row := [⟨10039,4611706084514595072,4021390208068682252288⟩,⟨10040,2849936286679296,2029141848108050677760⟩,⟨10041,27021597764223138,2914585563646109155328⟩,⟨10042,73253862689212416,2287396265139984400384⟩,⟨10043,4611756387205124160,2287396265139984400384⟩,⟨10044,5188147870242570242,8485502273906393743360⟩,⟨10045,76701931220762628,5718490662849961000960⟩,⟨10046,47287796087916544,7341804141336401543168⟩,⟨10047,2449958197289584644,6382573449503504859136⟩,⟨10048,74309393985961986,2029141848108050677760⟩,⟨10049,18482772870728519944,4574792530279968800768⟩,⟨10050,4612811918334410752,5718490662849961000960⟩,⟨10051,1170935903116640256,5792277639144799207424⟩,⟨10052,4611690966229712961,2287396265139984400384⟩,⟨10053,18455751277292814340,4574792530279968800768⟩,⟨10054,2322305996816402,1143698132569992200192⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk19OK : chunk19.all valid=true := by decide +kernel

private def chunk20 : List Row := [⟨10055,1152921779820298248,2029141848108050677760⟩,⟨10056,2377900607546609664,6419466937650923962368⟩,⟨10057,648799829907996674,6862188795419953201152⟩,⟨10058,3459890413729480705,8928224131675422982144⟩,⟨10059,1152956688983654402,3209733468825461981184⟩,⟨10060,2310628083817777184,7600058558368335265792⟩,⟨10061,6917529303592730626,8596182738348651053056⟩,⟨10062,18446746547610722305,4058283696216101355520⟩,⟨10063,578716950163623937,5792277639144799207424⟩,⟨10064,4611687117939083266,5275768805080931762176⟩,⟨10065,1297318167692972032,7895206463547688091648⟩,⟨10066,9225623836668464129,6419466937650923962368⟩,⟨10067,18446752869936799745,4021390208068682252288⟩,⟨10068,31525197395820544,7341804141336401543168⟩,⟨10069,4647714815446354050,4242751136953196871680⟩,⟨10070,47287796087390784,4058283696216101355520⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk20OK : chunk20.all valid=true := by decide +kernel

private def chunk21 : List Row := [⟨10071,9225623975181156354,4464112065837711491072⟩,⟨10072,4612249251848650753,4021390208068682252288⟩,⟨10073,18518806100153729152,8633076226496070156288⟩,⟨10074,576548713250488320,6161212520618990239744⟩,⟨10075,1152956688987586564,3209733468825461981184⟩,⟨10076,13835058089658679297,8928224131675422982144⟩,⟨10077,36596694774710528,3209733468825461981184⟩,⟨10078,324259178002513921,5718490662849961000960⟩,⟨10079,1153765929536978949,4242751136953196871680⟩,⟨10080,9227875636483260417,6603934378388019478528⟩,⟨10081,18518801667748003920,7895206463547688091648⟩,⟨10082,722827740192997408,6935975771714791407616⟩,⟨10083,144150372582227969,1733993942928697851904⟩,⟨10084,162130136345346304,3357307421415138394112⟩,⟨10085,4629701516482052097,4353431601395454181376⟩,⟨10086,4616191817346449416,4316538113248035078144⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk21OK : chunk21.all valid=true := by decide +kernel

private def chunk22 : List Row := [⟨10087,72340168526266434,2029141848108050677760⟩,⟨10088,4611686019518038024,2914585563646109155328⟩,⟨10089,2314850209550630912,6308786473208666652672⟩,⟨10090,1261007895663739200,8633076226496070156288⟩,⟨10092,27021597764223137,2914585563646109155328⟩,⟨10093,9511606811053015056,8116567392432202711040⟩,⟨10095,5188147870242570241,8485502273906393743360⟩,⟨10096,4612530443391074368,6603934378388019478528⟩,⟨10097,2341871808380149888,4242751136953196871680⟩,⟨10098,2306968926300405828,3467987885857395703808⟩,⟨10099,74309393985961985,2029141848108050677760⟩,⟨10100,18446744073711653896,2287396265139984400384⟩,⟨10101,6917530127153004544,8596182738348651053056⟩,⟨10102,2310346677694758920,7341804141336401543168⟩,⟨10103,576469548396478529,2029141848108050677760⟩,⟨10104,9223653511850361856,4058283696216101355520⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk22OK : chunk22.all valid=true := by decide +kernel

private def chunk23 : List Row := [⟨10105,2322305996816401,1143698132569992200192⟩,⟨10106,4622953815736320000,8706863202790908362752⟩,⟨10107,2305913515396825604,3800029279184167632896⟩,⟨10108,648799829907996673,6862188795419953201152⟩,⟨10109,18451247673337581568,4464112065837711491072⟩,⟨10110,1152956688983654401,3209733468825461981184⟩,⟨10111,18455751277292814338,4574792530279968800768⟩,⟨10112,6917529303592730625,8596182738348651053056⟩,⟨10113,162129586594250880,2176715800697727090688⟩,⟨10114,9511743151031713808,8891330643528003878912⟩,⟨10115,4611687117939083265,5275768805080931762176⟩,⟨10116,35185043177476,4427218577690292387840⟩,⟨10117,92323792361095202,4242751136953196871680⟩,⟨10118,1154048538385055752,4058283696216101355520⟩,⟨10120,4647714815446354049,4242751136953196871680⟩,⟨10121,1729522994667061256,8633076226496070156288⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk23OK : chunk23.all valid=true := by decide +kernel

private def chunk24 : List Row := [⟨10122,9225623975181156353,4464112065837711491072⟩,⟨10124,1548129551777856,2029141848108050677760⟩,⟨10125,585485543745388544,4316538113248035078144⟩,⟨10126,13510807472046596,2914585563646109155328⟩,⟨10127,4899916394847536129,4464112065837711491072⟩,⟨10128,4611835552025542664,5829171127292218310656⟩,⟨10129,216172782113788960,2250502776992565297152⟩,⟨10130,9223407221797289985,4021390208068682252288⟩,⟨10131,1188959097720930320,7563165070220916162560⟩,⟨10132,22518015316721936,2029141848108050677760⟩,⟨10133,1152956688987586562,3209733468825461981184⟩,⟨10134,2308235546524123138,4353431601395454181376⟩,⟨10135,18447025686662217728,6677721354682857684992⟩,⟨10136,1154047413103626241,3431094397709976600576⟩,⟨10137,1153765929536978947,4242751136953196871680⟩,⟨10138,72340168526266433,2029141848108050677760⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk24OK : chunk24.all valid=true := by decide +kernel

private def chunk25 : List Row := [⟨10139,9223372055376822288,3800029279184167632896⟩,⟨10140,4611826824702394368,5718490662849961000960⟩,⟨10141,18446744084463747080,5718490662849961000960⟩,⟨10142,9223512980501561856,6603934378388019478528⟩,⟨10143,720575940379803713,6308786473208666652672⟩,⟨10144,2341889398435495936,4501005553985130594304⟩,⟨10145,4899918593602371586,6862188795419953201152⟩,⟨10146,4755818798689288705,6862188795419953201152⟩,⟨10147,1224979098812547080,4242751136953196871680⟩,⟨10148,1224979098917405184,4242751136953196871680⟩,⟨10149,148619337475817488,2250502776992565297152⟩,⟨10150,23058430092136955969,8928224131675422982144⟩,⟨10151,4683745811489620992,6714614842830276788224⟩,⟨10153,4620693217715699744,4058283696216101355520⟩,⟨10154,76701931220762625,5718490662849961000960⟩,⟨10155,5084141766836244,2914585563646109155328⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk25OK : chunk25.all valid=true := by decide +kernel

private def chunk26 : List Row := [⟨10156,288239172244734469,1733993942928697851904⟩,⟨10157,2306969115278966786,4058283696216101355520⟩,⟨10158,40602782570381568,5718490662849961000960⟩,⟨10159,594475150880047168,3947603231773844045824⟩,⟨10160,18448995873657978884,6677721354682857684992⟩,⟨10161,576461860404989954,2029141848108050677760⟩,⟨10162,18455751277292814337,4574792530279968800768⟩,⟨10163,1153202980121493504,5570916710260284588032⟩,⟨10164,1154047405184778244,3431094397709976600576⟩,⟨10165,2305913515396825602,3800029279184167632896⟩,⟨10166,18451247674411188240,4501005553985130594304⟩,⟨10167,306244783251129856,3800029279184167632896⟩,⟨10168,92323792361095201,4242751136953196871680⟩,⟨10169,37154731354750976,2029141848108050677760⟩,⟨10170,1298162592656719872,8005886927989945401344⟩,⟨10171,1729382325630271489,7895206463547688091648⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk26OK : chunk26.all valid=true := by decide +kernel

private def chunk27 : List Row := [⟨10172,9223376435438166048,3431094397709976600576⟩,⟨10173,4611826755915743400,5570916710260284588032⟩,⟨10174,81064795440154628,2176715800697727090688⟩,⟨10175,1152991875499556868,2250502776992565297152⟩,⟨10176,4644337653125120,1143698132569992200192⟩,⟨10177,578712964433969156,6308786473208666652672⟩,⟨10178,9223407770983202820,6382573449503504859136⟩,⟨10179,2305848508919316488,5570916710260284588032⟩,⟨10180,76561262384971776,2176715800697727090688⟩,⟨10181,4611723401822732816,6161212520618990239744⟩,⟨10182,180143993686851600,2287396265139984400384⟩,⟨10183,2305843146652648968,2914585563646109155328⟩,⟨10184,1152956688987586561,3209733468825461981184⟩,⟨10185,2308235546524123137,4353431601395454181376⟩,⟨10186,54078379900534824,3431094397709976600576⟩,⟨10187,4616471093031471360,7784525999105430781952⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk27OK : chunk27.all valid=true := by decide +kernel

private def chunk28 : List Row := [⟨10188,1153519647522291713,4242751136953196871680⟩,⟨10189,4611686020843307056,2029141848108050677760⟩,⟨10190,5764608622554251776,8116567392432202711040⟩,⟨10191,2322305996816396,1143698132569992200192⟩,⟨10192,74310493430366208,3209733468825461981184⟩,⟨10193,9224497945351815424,7489378093926077956096⟩,⟨10194,4611687117939147009,5275768805080931762176⟩,⟨10195,4629700421231902752,6382573449503504859136⟩,⟨10196,4899918593602371585,6862188795419953201152⟩,⟨10197,18446744348855898120,3467987885857395703808⟩,⟨10198,47287796087391240,4058283696216101355520⟩,⟨10199,2305948562363518976,4021390208068682252288⟩,⟨10200,2305843015656177668,2914585563646109155328⟩,⟨10201,18590894463337365508,8891330643528003878912⟩,⟨10202,4855443350355976,2029141848108050677760⟩,⟨10203,9223372045444874368,2250502776992565297152⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk28OK : chunk28.all valid=true := by decide +kernel

private def chunk29 : List Row := [⟨10204,720646309127651392,7784525999105430781952⟩,⟨10205,36031013222350976,1143698132569992200192⟩,⟨10206,9223512774353616928,4021390208068682252288⟩,⟨10207,2306968926300405825,3467987885857395703808⟩,⟨10208,2306969115278966785,4058283696216101355520⟩,⟨10209,1441151881026994244,4353431601395454181376⟩,⟨10210,9024791592042496,1143698132569992200192⟩,⟨10211,9223381382703743008,6308786473208666652672⟩,⟨10212,576461860404989953,2029141848108050677760⟩,⟨10213,5084141766836242,2914585563646109155328⟩,⟨10214,288239172244734467,1733993942928697851904⟩,⟨10215,2306124484192665600,2287396265139984400384⟩,⟨10216,2305913515396825601,3800029279184167632896⟩,⟨10217,4611688767207505924,2287396265139984400384⟩,⟨10218,18448995873657978882,6677721354682857684992⟩,⟨10219,1154047408942940160,5718490662849961000960⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk29OK : chunk29.all valid=true := by decide +kernel

private def chunk30 : List Row := [⟨10220,76569990832062976,3800029279184167632896⟩,⟨10221,20829698032402436,3947603231773844045824⟩,⟨10222,1154047405184778242,3431094397709976600576⟩,⟨10223,9225633182517297280,6935975771714791407616⟩,⟨10225,18446744095184390272,5718490662849961000960⟩,⟨10226,38421334321528836,3357307421415138394112⟩,⟨10227,576461303133243392,2914585563646109155328⟩,⟨10228,576742227280150816,3209733468825461981184⟩,⟨10229,2341871806232659012,4058283696216101355520⟩,⟨10230,2882303761534156808,6825295307272534097920⟩,⟨10231,9241386711315906568,7858312975400268988416⟩,⟨10232,81064795440154626,2176715800697727090688⟩,⟨10233,1152991875499556866,2250502776992565297152⟩,⟨10234,297237575406724096,2250502776992565297152⟩,⟨10235,13510807472046593,2914585563646109155328⟩,⟨10236,9223407770983202818,6382573449503504859136⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk30OK : chunk30.all valid=true := by decide +kernel

private def chunk31 : List Row := [⟨10237,594475185176838176,5829171127292218310656⟩,⟨10238,18447869973893480448,7563165070220916162560⟩,⟨10239,369295169444381188,7858312975400268988416⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk31OK : chunk31.all valid=true := by decide +kernel

private def suffix31 : List Row := chunk31
private theorem suffix31OK : suffix31.all valid=true := chunk31OK

private def suffix30 : List Row := chunk30 ++ suffix31
private theorem suffix30OK : suffix30.all valid=true :=
  allAppendOK valid chunk30 suffix31 chunk30OK suffix31OK

private def suffix29 : List Row := chunk29 ++ suffix30
private theorem suffix29OK : suffix29.all valid=true :=
  allAppendOK valid chunk29 suffix30 chunk29OK suffix30OK

private def suffix28 : List Row := chunk28 ++ suffix29
private theorem suffix28OK : suffix28.all valid=true :=
  allAppendOK valid chunk28 suffix29 chunk28OK suffix29OK

private def suffix27 : List Row := chunk27 ++ suffix28
private theorem suffix27OK : suffix27.all valid=true :=
  allAppendOK valid chunk27 suffix28 chunk27OK suffix28OK

private def suffix26 : List Row := chunk26 ++ suffix27
private theorem suffix26OK : suffix26.all valid=true :=
  allAppendOK valid chunk26 suffix27 chunk26OK suffix27OK

private def suffix25 : List Row := chunk25 ++ suffix26
private theorem suffix25OK : suffix25.all valid=true :=
  allAppendOK valid chunk25 suffix26 chunk25OK suffix26OK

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

private def rows : List Row := suffix0

private def cover (ls hs : List ℕ) : ℕ :=
  ((mark ls ||| mark hs) >>> 9728) % 2^512

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checked : cover (rows.map Row.offset) holes = 2^512-1 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem hereHit (entries missing : List ℕ)
    (same : cover entries missing = 2^512-1) (i : ℕ) (inside : i<512) :
    9728+i ∈ entries ∨ 9728+i ∈ missing := by
  have test := congrArg (fun x : ℕ => x.testBit i) same
  rw [cover,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
    decide_eq_true inside] at test
  change (mark entries ||| mark missing).testBit (9728+i)=true at test
  rwa [Nat.testBit_or,Bool.or_eq_true,mark_mem,mark_mem] at test

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro q lo hi outside
  let i := q-906624272
  have within : i<512 := by dsimp [i]; omega
  have rel : 9728+i=q-906614544 := by dsimp [i]; omega
  have hit := hereHit (rows.map Row.offset) holes checked i within
  rw [rel] at hit
  have listed := hit.resolve_right outside
  obtain ⟨row,mem,offset⟩ := List.mem_map.mp listed
  have proof := row_sound row (List.all_eq_true.mp suffix0OK row mem)
  have point : 906614544+row.offset=q := by omega
  rw [point] at proof
  exact proof

end WitnessLedger
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := WitnessLedger.answer
