import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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

private def chunk0 : List Row := [⟨11265,432346115057123392,4058283696216101355520⟩,⟨11266,9224498005489745920,4353431601395454181376⟩,⟨11267,1556908464930824,3209733468825461981184⟩,⟨11268,9259400833873756172,6714614842830276788224⟩,⟨11269,23058430109316808738,9002011107970261188608⟩,⟨11270,18446884811265146912,6382573449503504859136⟩,⟨11271,2305860601401835792,3209733468825461981184⟩,⟨11272,5188164362916921360,8633076226496070156288⟩,⟨11273,92323792361095171,4242751136953196871680⟩,⟨11274,9223376439196327936,5718490662849961000960⟩,⟨11275,576742227280150788,3209733468825461981184⟩,⟨11276,74309393851746308,2914585563646109155328⟩,⟨11277,9223376435438166018,3431094397709976600576⟩,⟨11278,4611826755915743370,5570916710260284588032⟩,⟨11280,18446744074787488004,3800029279184167632896⟩,⟨11281,1224983505281220624,4464112065837711491072⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk0OK : chunk0.all valid=true := by decide +kernel

private def chunk1 : List Row := [⟨11282,9578945301446660,2914585563646109155328⟩,⟨11283,612489566502264960,4058283696216101355520⟩,⟨11284,74309393851682817,2914585563646109155328⟩,⟨11285,216172782113788929,2250502776992565297152⟩,⟨11286,36310272030277696,1733993942928697851904⟩,⟨11287,45106365018931201,3431094397709976600576⟩,⟨11288,20277193439444996,3357307421415138394112⟩,⟨11289,23644997555323904,7341804141336401543168⟩,⟨11290,4611756387205123072,2287396265139984400384⟩,⟨11291,54078379900534794,3431094397709976600576⟩,⟨11292,6755450980663304,2914585563646109155328⟩,⟨11293,288239172244734273,1733993942928697851904⟩,⟨11294,649085694341283841,8448608785758974640128⟩,⟨11295,585467951591719176,6161212520618990239744⟩,⟨11296,27022147520040964,2176715800697727090688⟩,⟨11297,18446889209781288961,4464112065837711491072⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk1OK : chunk1.all valid=true := by decide +kernel

private def chunk2 : List Row := [⟨11298,4616207210509238280,7600058558368335265792⟩,⟨11299,576531258486554704,2250502776992565297152⟩,⟨11300,4629700421231902722,6382573449503504859136⟩,⟨11301,108086459776499716,5570916710260284588032⟩,⟨11302,5188147045608720416,8448608785758974640128⟩,⟨11303,4611826755915743332,5570916710260284588032⟩,⟨11304,9223389637764972608,6308786473208666652672⟩,⟨11305,288230393332629538,1143698132569992200192⟩,⟨11306,54060804894359584,3947603231773844045824⟩,⟨11307,108086391057154082,3209733468825461981184⟩,⟨11308,45036030767661060,3209733468825461981184⟩,⟨11309,4620693217715699713,4058283696216101355520⟩,⟨11310,1152956688995745793,3209733468825461981184⟩,⟨11311,9223512774353616898,4021390208068682252288⟩,⟨11312,2449958201586614304,7489378093926077956096⟩,⟨11313,595038100766326793,7600058558368335265792⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk2OK : chunk2.all valid=true := by decide +kernel

private def chunk3 : List Row := [⟨11314,288793326138687620,2029141848108050677760⟩,⟨11316,9223381382703742978,6308786473208666652672⟩,⟨11317,9367487294186995712,6935975771714791407616⟩,⟨11318,2308103605120925824,4242751136953196871680⟩,⟨11320,23058430109316808737,9002011107970261188608⟩,⟨11321,18446744623465435138,6161212520618990239744⟩,⟨11323,18446744073726346248,5570916710260284588032⟩,⟨11324,4611694831834497040,5570916710260284588032⟩,⟨11325,9223391828064079904,4242751136953196871680⟩,⟨11326,9259400833873756170,6714614842830276788224⟩,⟨11327,144255995357429762,2914585563646109155328⟩,⟨11328,9223376435438166017,3431094397709976600576⟩,⟨11329,4611826755915743369,5570916710260284588032⟩,⟨11330,2450010973847683328,8596182738348651053056⟩,⟨11331,144119586139209730,1143698132569992200192⟩,⟨11332,434597364041254916,7784525999105430781952⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk3OK : chunk3.all valid=true := by decide +kernel

private def chunk4 : List Row := [⟨11333,576742227280150786,3209733468825461981184⟩,⟨11334,74309393851746306,2914585563646109155328⟩,⟨11335,4616198414147785728,6603934378388019478528⟩,⟨11337,18464759571730661444,6935975771714791407616⟩,⟨11338,18446744074787488002,3800029279184167632896⟩,⟨11339,576531125342572608,3209733468825461981184⟩,⟨11340,9578945301446658,2914585563646109155328⟩,⟨11341,2594073385365676160,4353431601395454181376⟩,⟨11342,54078379900534793,3431094397709976600576⟩,⟨11343,288793343286051840,5275768805080931762176⟩,⟨11344,18577503098503168,2914585563646109155328⟩,⟨11345,4611686020843307025,2029141848108050677760⟩,⟨11346,20277193439444994,3357307421415138394112⟩,⟨11347,1152922604152029448,2029141848108050677760⟩,⟨11348,360287971531817024,3467987885857395703808⟩,⟨11349,9082515801243680,2029141848108050677760⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk4OK : chunk4.all valid=true := by decide +kernel

private def chunk5 : List Row := [⟨11350,4685995412413218824,8116567392432202711040⟩,⟨11351,4629700421231902721,6382573449503504859136⟩,⟨11352,9225624936180097028,4464112065837711491072⟩,⟨11353,9326057626796040,2250502776992565297152⟩,⟨11354,27022147520040962,2176715800697727090688⟩,⟨11355,2323857407728418818,5829171127292218310656⟩,⟨11356,288230393332629537,1143698132569992200192⟩,⟨11357,70368744505348,7526271582073497059328⟩,⟨11358,108086391057154081,3209733468825461981184⟩,⟨11359,108086459776499714,5570916710260284588032⟩,⟨11360,36345456434872324,2176715800697727090688⟩,⟨11361,4611826755915743330,5570916710260284588032⟩,⟨11362,9223512774353616897,4021390208068682252288⟩,⟨11363,4611686020575133762,2914585563646109155328⟩,⟨11364,18446744623465498628,6161212520618990239744⟩,⟨11365,1157425104236412928,3467987885857395703808⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk5OK : chunk5.all valid=true := by decide +kernel

private def chunk6 : List Row := [⟨11366,45036030767661058,3209733468825461981184⟩,⟨11367,9223381382703742977,6308786473208666652672⟩,⟨11368,168884986026393728,8116567392432202711040⟩,⟨11369,298363475313393664,7489378093926077956096⟩,⟨11370,288287550757404672,5718490662849961000960⟩,⟨11371,432345564244377664,3431094397709976600576⟩,⟨11372,18446744623465435137,6161212520618990239744⟩,⟨11373,4647714849814478856,6603934378388019478528⟩,⟨11374,9224497936929390596,6419466937650923962368⟩,⟨11375,36169538802286616,1733993942928697851904⟩,⟨11376,369295169444380992,7858312975400268988416⟩,⟨11377,9259400833873756169,6714614842830276788224⟩,⟨11378,144255995357429761,2914585563646109155328⟩,⟨11379,9295429633041236032,4574792530279968800768⟩,⟨11381,4616190717570580496,6419466937650923962368⟩,⟨11382,144119586139209729,1143698132569992200192⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk6OK : chunk6.all valid=true := by decide +kernel

private def chunk7 : List Row := [⟨11383,3412987171831808,2250502776992565297152⟩,⟨11384,576742227280150785,3209733468825461981184⟩,⟨11385,74309393851746305,2914585563646109155328⟩,⟨11386,585467951562620936,6161212520618990239744⟩,⟨11387,2306125583702048770,6161212520618990239744⟩,⟨11388,325389471124029444,4574792530279968800768⟩,⟨11389,18446744074787488001,3800029279184167632896⟩,⟨11390,434597364041254914,7784525999105430781952⟩,⟨11391,9578945301446657,2914585563646109155328⟩,⟨11392,18102359439720464,2914585563646109155328⟩,⟨11393,594475185176838145,5829171127292218310656⟩,⟨11394,11821949021913104,2287396265139984400384⟩,⟨11395,18464759571730661442,6935975771714791407616⟩,⟨11396,157626536713781264,4464112065837711491072⟩,⟨11397,20277193439444993,3357307421415138394112⟩,⟨11398,9227878110383308804,8374821809464136433664⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk7OK : chunk7.all valid=true := by decide +kernel

private def chunk8 : List Row := [⟨11399,18451247948215091232,4574792530279968800768⟩,⟨11400,18446744080152068112,3431094397709976600576⟩,⟨11401,18447307573419311136,7600058558368335265792⟩,⟨11402,1297043289752469505,7858312975400268988416⟩,⟨11403,2306055214957854724,4316538113248035078144⟩,⟨11404,9574564434542848,2029141848108050677760⟩,⟨11405,27022147520040961,2176715800697727090688⟩,⟨11406,2323857407728418817,5829171127292218310656⟩,⟨11407,4616189653488239616,6382573449503504859136⟩,⟨11408,9223372075510136832,3800029279184167632896⟩,⟨11409,18448995907891363968,7784525999105430781952⟩,⟨11410,108086459776499713,5570916710260284588032⟩,⟨11411,36592296728461316,2914585563646109155328⟩,⟨11412,4611826755915743329,5570916710260284588032⟩,⟨11413,450359962737050116,7895206463547688091648⟩,⟨11414,4611686020575133761,2914585563646109155328⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk8OK : chunk8.all valid=true := by decide +kernel

private def chunk9 : List Row := [⟨11415,324259241894348800,6161212520618990239744⟩,⟨11416,1154064996717559808,4242751136953196871680⟩,⟨11417,45036030767661057,3209733468825461981184⟩,⟨11418,9225623836668465161,6419466937650923962368⟩,⟨11419,76561195812783106,5275768805080931762176⟩,⟨11420,9227875670841884936,6677721354682857684992⟩,⟨11421,576742295999612930,5570916710260284588032⟩,⟨11422,18446744623465498626,6161212520618990239744⟩,⟨11423,288793326138687617,2029141848108050677760⟩,⟨11424,9223442405599346704,5792277639144799207424⟩,⟨11425,18447025548753895936,6419466937650923962368⟩,⟨11426,9114951394279424,3209733468825461981184⟩,⟨11427,108367866037796872,4058283696216101355520⟩,⟨11428,18446744216517215232,5792277639144799207424⟩,⟨11429,297237575943585808,2287396265139984400384⟩,⟨11430,578712552133886018,3800029279184167632896⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk9OK : chunk9.all valid=true := by decide +kernel

private def chunk10 : List Row := [⟨11431,4611686020843307020,2029141848108050677760⟩,⟨11432,9224497936929390594,6419466937650923962368⟩,⟨11433,9223372105607809152,5570916710260284588032⟩,⟨11434,297237575557447696,2287396265139984400384⟩,⟨11435,2305917776541255680,3467987885857395703808⟩,⟨11436,9227875640777115652,7563165070220916162560⟩,⟨11437,1153554823304450560,4058283696216101355520⟩,⟨11438,2306125583702048769,6161212520618990239744⟩,⟨11439,18448995873791680576,6677721354682857684992⟩,⟨11440,1157988603943452673,7858312975400268988416⟩,⟨11441,434597364041254913,7784525999105430781952⟩,⟨11442,288301844407521282,5275768805080931762176⟩,⟨11443,2308129993533685762,6603934378388019478528⟩,⟨11444,703859240484864,1143698132569992200192⟩,⟨11445,18446955179942612992,6825295307272534097920⟩,⟨11446,18464759571730661441,6935975771714791407616⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk10OK : chunk10.all valid=true := by decide +kernel

private def chunk11 : List Row := [⟨11447,1152939097061588994,3209733468825461981184⟩,⟨11448,54051994842693632,5718490662849961000960⟩,⟨11449,162129724091400194,2287396265139984400384⟩,⟨11450,576465150367236224,2914585563646109155328⟩,⟨11451,578994027102208016,7489378093926077956096⟩,⟨11452,45036133712663552,3209733468825461981184⟩,⟨11453,4649966623849971728,8116567392432202711040⟩,⟨11454,2308095908572561416,4058283696216101355520⟩,⟨11455,2306968926300405808,3467987885857395703808⟩,⟨11456,9227878110383308802,8374821809464136433664⟩,⟨11457,1297107061443657760,6825295307272534097920⟩,⟨11458,146366987891671056,2029141848108050677760⟩,⟨11459,4612811931487567872,4058283696216101355520⟩,⟨11460,5764607591754235936,8485502273906393743360⟩,⟨11461,9225624936180097025,4464112065837711491072⟩,⟨11462,288371113908520960,2914585563646109155328⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk11OK : chunk11.all valid=true := by decide +kernel

private def chunk12 : List Row := [⟨11463,18464793656591126656,8116567392432202711040⟩,⟨11464,18446761674485538848,4242751136953196871680⟩,⟨11466,2305860601401835784,3209733468825461981184⟩,⟨11467,5188164362916921352,8633076226496070156288⟩,⟨11468,4612249002740555840,6161212520618990239744⟩,⟨11469,36345456434872321,2176715800697727090688⟩,⟨11470,76561195812783105,5275768805080931762176⟩,⟨11471,450359962737050114,7895206463547688091648⟩,⟨11472,576742295999612929,5570916710260284588032⟩,⟨11473,18446744623465498625,6161212520618990239744⟩,⟨11474,9223372036857202688,3209733468825461981184⟩,⟨11475,576460838236325888,2914585563646109155328⟩,⟨11476,1224983505281220616,4464112065837711491072⟩,⟨11477,4613938093118981184,7341804141336401543168⟩,⟨11478,2305983746710438208,2250502776992565297152⟩,⟨11479,2305984846213678088,3431094397709976600576⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk12OK : chunk12.all valid=true := by decide +kernel

private def chunk13 : List Row := [⟨11480,18446762224241345536,7563165070220916162560⟩,⟨11481,578712552133886017,3800029279184167632896⟩,⟨11482,38280597369651208,2914585563646109155328⟩,⟨11483,9224497936929390593,6419466937650923962368⟩,⟨11484,193514047537216,1143698132569992200192⟩,⟨11485,18447940350950768640,8042780416137364504576⟩,⟨11486,1729665930910237696,8928224131675422982144⟩,⟨11487,576603688815296768,3800029279184167632896⟩,⟨11488,2341874005256044560,4353431601395454181376⟩,⟨11489,4611686020843307018,2029141848108050677760⟩,⟨11490,576478353079404560,2176715800697727090688⟩,⟨11491,595038100766326790,7600058558368335265792⟩,⟨11492,4899916396760137792,4501005553985130594304⟩,⟨11493,288301844407521281,5275768805080931762176⟩,⟨11494,2308129993533685761,6603934378388019478528⟩,⟨11495,4611690966229712936,2287396265139984400384⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk13OK : chunk13.all valid=true := by decide +kernel

private def chunk14 : List Row := [⟨11496,1556908464930820,3209733468825461981184⟩,⟨11497,325389471124029441,4574792530279968800768⟩,⟨11498,1152939097061588993,3209733468825461981184⟩,⟨11500,162129724091400193,2287396265139984400384⟩,⟨11501,613052499275812880,7784525999105430781952⟩,⟨11502,18446744073712181280,5570916710260284588032⟩,⟨11504,18448995873523763202,7563165070220916162560⟩,⟨11505,9223372036859495936,3209733468825461981184⟩,⟨11506,54043195564099584,5275768805080931762176⟩,⟨11507,9227878110383308801,8374821809464136433664⟩,⟨11508,27023796787544080,3209733468825461981184⟩,⟨11510,19142497439597056,2029141848108050677760⟩,⟨11512,2306055214957854721,4316538113248035078144⟩,⟨11513,9241404028624076800,8042780416137364504576⟩,⟨11514,9223380832964583456,5718490662849961000960⟩,⟨11515,2305878193862606864,2250502776992565297152⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk14OK : chunk14.all valid=true := by decide +kernel

private def chunk15 : List Row := [⟨11516,9227946007373938688,8448608785758974640128⟩,⟨11517,2449958205880533024,4316538113248035078144⟩,⟨11518,2882303780844470280,6935975771714791407616⟩,⟨11519,288230384775233538,1143698132569992200192⟩,⟨11520,36592296728461313,2914585563646109155328⟩,⟨11521,6755450980663300,2914585563646109155328⟩,⟨11522,450359962737050113,7895206463547688091648⟩,⟨11523,18446744279867981904,5792277639144799207424⟩,⟨11524,585467951591719172,6161212520618990239744⟩,⟨11525,1154047404514216000,3800029279184167632896⟩,⟨11526,576461852351926276,2914585563646109155328⟩,⟨11527,4616207210509238276,7600058558368335265792⟩,⟨11528,288371182627983360,5275768805080931762176⟩,⟨11529,18447869973616398416,6603934378388019478528⟩,⟨11530,2882303761584228608,6825295307272534097920⟩,⟨11531,9241386437511757952,6714614842830276788224⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk15OK : chunk15.all valid=true := by decide +kernel

private def chunk16 : List Row := [⟨11532,162133984631849104,3800029279184167632896⟩,⟨11534,594756625789747204,6677721354682857684992⟩,⟨11535,18446753419625496584,6419466937650923962368⟩,⟨11536,19599665578459529216,8891330643528003878912⟩,⟨11537,9223407223374348312,4021390208068682252288⟩,⟨11538,433471464134418448,4464112065837711491072⟩,⟨11539,9227884501294661632,6935975771714791407616⟩,⟨11540,4611686020843307017,2029141848108050677760⟩,⟨11541,18455751272964309632,7784525999105430781952⟩,⟨11542,595038100766326789,7600058558368335265792⟩,⟨11543,4612829647959228544,6677721354682857684992⟩,⟨11544,1161937774832518144,7600058558368335265792⟩,⟨11545,9227875640777115649,7563165070220916162560⟩,⟨11546,576469548396478504,2029141848108050677760⟩,⟨11547,9232519973598937088,8042780416137364504576⟩,⟨11548,846074197573648,1733993942928697851904⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk16OK : chunk16.all valid=true := by decide +kernel

private def chunk17 : List Row := [⟨11549,2816948798750736,1733993942928697851904⟩,⟨11551,9223372039069368392,2250502776992565297152⟩,⟨11552,18446744073726346244,5570916710260284588032⟩,⟨11553,9223372036857266432,3209733468825461981184⟩,⟨11554,1556908464930818,3209733468825461981184⟩,⟨11555,18448995873523763201,7563165070220916162560⟩,⟨11556,6917529577405284864,8596182738348651053056⟩,⟨11557,38315781238292488,5570916710260284588032⟩,⟨11558,4611826755915743365,5570916710260284588032⟩,⟨11559,1152923707941848064,5275768805080931762176⟩,⟨11560,9232379236110106640,7563165070220916162560⟩,⟨11561,2314850217058893828,4058283696216101355520⟩,⟨11562,4611703610615529544,2250502776992565297152⟩,⟨11563,2308094946533441792,4021390208068682252288⟩,⟨11564,9223372603792556064,5718490662849961000960⟩,⟨11565,27021597764223058,2914585563646109155328⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk17OK : chunk17.all valid=true := by decide +kernel

private def chunk18 : List Row := [⟨11566,2305930970143916052,5792277639144799207424⟩,⟨11567,1152992010798366728,3357307421415138394112⟩,⟨11568,20752587082990370848,8891330643528003878912⟩,⟨11569,289356413765943300,2250502776992565297152⟩,⟨11570,288230384775233537,1143698132569992200192⟩,⟨11571,54078379900534789,3431094397709976600576⟩,⟨11572,4611723401822748680,3467987885857395703808⟩,⟨11573,9223934986812395536,4058283696216101355520⟩,⟨11574,566935684104,6530147402093181272064⟩,⟨11575,1188950301627924512,6308786473208666652672⟩,⟨11576,1152922604152029444,2029141848108050677760⟩,⟨11577,9223376435039698960,3431094397709976600576⟩,⟨11578,18446752878393033216,7341804141336401543168⟩,⟨11579,6755450980663298,2914585563646109155328⟩,⟨11580,4647714952885309442,4353431601395454181376⟩,⟨11581,72340168526266408,2029141848108050677760⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk18OK : chunk18.all valid=true := by decide +kernel

private def chunk19 : List Row := [⟨11582,585467951591719170,6161212520618990239744⟩,⟨11583,432354368910524420,6419466937650923962368⟩,⟨11584,576461852351926274,2914585563646109155328⟩,⟨11585,4616207210509238274,7600058558368335265792⟩,⟨11586,720575940379803688,6308786473208666652672⟩,⟨11587,18102359439720456,2914585563646109155328⟩,⟨11588,4613937955680026888,4058283696216101355520⟩,⟨11589,11821949021913096,2287396265139984400384⟩,⟨11590,1153062242632075392,2250502776992565297152⟩,⟨11591,1152921541114071044,2914585563646109155328⟩,⟨11592,594756625789747202,6677721354682857684992⟩,⟨11593,23058430092136955944,8928224131675422982144⟩,⟨11594,2449958205879484560,7489378093926077956096⟩,⟨11595,18446744080152068104,3431094397709976600576⟩,⟨11596,9225623836668465158,6419466937650923962368⟩,⟨11597,1152939169807335488,3357307421415138394112⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk19OK : chunk19.all valid=true := by decide +kernel

private def chunk20 : List Row := [⟨11598,4629700416936968256,7341804141336401543168⟩,⟨11599,288247970753675280,2914585563646109155328⟩,⟨11600,595038100766326787,7600058558368335265792⟩,⟨11601,2323857409870660352,4058283696216101355520⟩,⟨11602,4647714849814478852,6603934378388019478528⟩,⟨11603,75435328118194240,6308786473208666652672⟩,⟨11604,36169538802286612,1733993942928697851904⟩,⟨11605,1556908464930817,3209733468825461981184⟩,⟨11606,9259400833873756165,6714614842830276788224⟩,⟨11607,4684869787254259712,8633076226496070156288⟩,⟨11608,1407392073908224,1143698132569992200192⟩,⟨11609,613615449233424400,7858312975400268988416⟩,⟨11610,18446744073726346242,5570916710260284588032⟩,⟨11611,4612811918476869632,3947603231773844045824⟩,⟨11612,2323857545162147840,6382573449503504859136⟩,⟨11613,580964353006632976,5718490662849961000960⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk20OK : chunk20.all valid=true := by decide +kernel

private def chunk21 : List Row := [⟨11614,10273836649943168,3209733468825461981184⟩,⟨11615,585467951562620932,6161212520618990239744⟩,⟨11616,4611826755915743363,5570916710260284588032⟩,⟨11617,576742227280143376,3209733468825461981184⟩,⟨11619,2314850217058893826,4058283696216101355520⟩,⟨11620,2306405959167180868,2287396265139984400384⟩,⟨11621,234187180627462144,7784525999105430781952⟩,⟨11622,577023736616591368,5570916710260284588032⟩,⟨11623,4683743612465398016,6419466937650923962368⟩,⟨11624,2305930970143916050,5792277639144799207424⟩,⟨11625,2449958197425078272,6419466937650923962368⟩,⟨11626,648518346341490692,5829171127292218310656⟩,⟨11627,289356413765943298,2250502776992565297152⟩,⟨11628,360289070238138400,6308786473208666652672⟩,⟨11629,54078379900534787,3431094397709976600576⟩,⟨11630,6755450980663297,2914585563646109155328⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk21OK : chunk21.all valid=true := by decide +kernel

private def chunk22 : List Row := [⟨11631,4647714952885309441,4353431601395454181376⟩,⟨11632,577586652277506560,5570916710260284588032⟩,⟨11633,585467951591719169,6161212520618990239744⟩,⟨11634,1152922604152029442,2029141848108050677760⟩,⟨11635,576461852351926273,2914585563646109155328⟩,⟨11636,4616207210509238273,7600058558368335265792⟩,⟨11637,4685995412413218818,8116567392432202711040⟩,⟨11638,18446752938656268416,6382573449503504859136⟩,⟨11639,4899916534165536784,6862188795419953201152⟩,⟨11640,9326057626796034,2250502776992565297152⟩,⟨11641,432354368910524418,6419466937650923962368⟩,⟨11642,6917529031936573472,8042780416137364504576⟩,⟨11643,594756625789747201,6677721354682857684992⟩,⟨11644,649081296831643664,7858312975400268988416⟩,⟨11645,45177008639971328,4021390208068682252288⟩,⟨11646,9223380910257209348,4058283696216101355520⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk22OK : chunk22.all valid=true := by decide +kernel

private def chunk23 : List Row := [⟨11647,9225623836668465157,6419466937650923962368⟩,⟨11648,4649966623849971720,8116567392432202711040⟩,⟨11649,1152921541114071042,2914585563646109155328⟩,⟨11650,2306968926300405800,3467987885857395703808⟩,⟨11652,2323857407790285856,5829171127292218310656⟩,⟨11653,146366987891671048,2029141848108050677760⟩,⟨11654,9012147057067040,1143698132569992200192⟩,⟨11655,306247248562356480,6308786473208666652672⟩,⟨11656,108367866037796868,4058283696216101355520⟩,⟨11657,4683743616760316416,6603934378388019478528⟩,⟨11658,4683748010511828000,6714614842830276788224⟩,⟨11659,108086391350493184,2250502776992565297152⟩,⟨11660,4647714849814478850,6603934378388019478528⟩,⟨11661,18446744073726346241,5570916710260284588032⟩,⟨11662,36169538802286610,1733993942928697851904⟩,⟨11663,9259400902593220624,4574792530279968800768⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk23OK : chunk23.all valid=true := by decide +kernel

private def chunk24 : List Row := [⟨11664,9259400833873756163,6714614842830276788224⟩,⟨11665,11265597211934720,5570916710260284588032⟩,⟨11666,290484374988654656,3357307421415138394112⟩,⟨11667,1152922604122931204,2029141848108050677760⟩,⟨11668,1155454779397505088,4353431601395454181376⟩,⟨11669,9241949402497548800,8633076226496070156288⟩,⟨11670,2314850217058893825,4058283696216101355520⟩,⟨11671,36873226244063744,5570916710260284588032⟩,⟨11672,9077843145261120,1733993942928697851904⟩,⟨11673,585467951562620930,6161212520618990239744⟩,⟨11674,9082240923337216,2914585563646109155328⟩,⟨11675,2305930970143916049,5792277639144799207424⟩,⟨11676,5764642707407372320,8706863202790908362752⟩,⟨11677,9227875636483229696,6603934378388019478528⟩,⟨11678,289356413765943297,2250502776992565297152⟩,⟨11679,282608848076801,7968993439842526298112⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk24OK : chunk24.all valid=true := by decide +kernel

private def chunk25 : List Row := [⟨11680,4611688217589055489,2176715800697727090688⟩,⟨11681,9224497945619988608,6603934378388019478528⟩,⟨11682,648659118189445184,7858312975400268988416⟩,⟨11683,2308095908572561412,4058283696216101355520⟩,⟨11684,648518346341490690,5829171127292218310656⟩,⟨11685,1152922604152029441,2029141848108050677760⟩,⟨11686,288516251859288064,5570916710260284588032⟩,⟨11687,1441151949478166592,7600058558368335265792⟩,⟨11688,4685995412413218817,8116567392432202711040⟩,⟨11689,576777411652255746,5792277639144799207424⟩,⟨11690,594486145929183360,4464112065837711491072⟩,⟨11691,9326057626796033,2250502776992565297152⟩,⟨11692,432354368910524417,6419466937650923962368⟩,⟨11693,9367487226004374544,4574792530279968800768⟩,⟨11694,2308094843388198912,5792277639144799207424⟩,⟨11695,2305860601401835780,3209733468825461981184⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk25OK : chunk25.all valid=true := by decide +kernel

private def chunk26 : List Row := [⟨11696,5188164362916921348,8633076226496070156288⟩,⟨11697,4611826755915743320,5570916710260284588032⟩,⟨11698,720593807443230736,7858312975400268988416⟩,⟨11699,2691604464795712,5570916710260284588032⟩,⟨11700,1152921541114071041,2914585563646109155328⟩,⟨11701,2401333396111364,1733993942928697851904⟩,⟨11702,27021597764223052,2914585563646109155328⟩,⟨11703,27023796787544072,3209733468825461981184⟩,⟨11704,9223380910257209346,4058283696216101355520⟩,⟨11705,9225623836668465155,6419466937650923962368⟩,⟨11706,9223372071348732672,5570916710260284588032⟩,⟨11707,9227875670841884930,6677721354682857684992⟩,⟨11708,2305984846213678084,3431094397709976600576⟩,⟨11710,2305878193862606856,2250502776992565297152⟩,⟨11711,4647714849814478849,6603934378388019478528⟩,⟨11712,2323857407740084352,4021390208068682252288⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk26OK : chunk26.all valid=true := by decide +kernel

private def chunk27 : List Row := [⟨11713,36169538802286609,1733993942928697851904⟩,⟨11714,108367866037796866,4058283696216101355520⟩,⟨11715,4616189669594370048,6419466937650923962368⟩,⟨11716,9007890744541184,1143698132569992200192⟩,⟨11717,137438961736,7304910653188982439936⟩,⟨11718,4611686020843307014,2029141848108050677760⟩,⟨11719,18446744108203507746,3431094397709976600576⟩,⟨11720,9223372174562691072,3800029279184167632896⟩,⟨11721,18031990829752328,1143698132569992200192⟩,⟨11722,577868694122659840,7784525999105430781952⟩,⟨11723,576531258486554692,2250502776992565297152⟩,⟨11724,585467951562620929,6161212520618990239744⟩,⟨11725,1152922604122931202,2029141848108050677760⟩,⟨11726,2449960396313329920,6677721354682857684992⟩,⟨11727,162133984631849096,3800029279184167632896⟩,⟨11728,9224779411755106368,8374821809464136433664⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk27OK : chunk27.all valid=true := by decide +kernel

private def chunk28 : List Row := [⟨11729,2306405959167180865,2287396265139984400384⟩,⟨11730,1161946433486594048,4501005553985130594304⟩,⟨11731,4629700571557789696,7563165070220916162560⟩,⟨11732,4611756662049489024,3431094397709976600576⟩,⟨11733,4647856102690521092,8042780416137364504576⟩,⟨11734,1008806316530993280,8891330643528003878912⟩,⟨11735,648518346341490689,5829171127292218310656⟩,⟨11736,9367487226004899840,7858312975400268988416⟩,⟨11737,594475150846723072,3947603231773844045824⟩,⟨11738,4683743612465578272,6419466937650923962368⟩,⟨11739,4755819073567195200,8448608785758974640128⟩,⟨11740,576777411652255745,5792277639144799207424⟩,⟨11741,2308095908572561410,4058283696216101355520⟩,⟨11742,4611723401822732608,6161212520618990239744⟩,⟨11743,846074197573640,1733993942928697851904⟩,⟨11744,2816948798750728,1733993942928697851904⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk28OK : chunk28.all valid=true := by decide +kernel

private def chunk29 : List Row := [⟨11745,18446745242007765056,6308786473208666652672⟩,⟨11746,360569445166354448,6603934378388019478528⟩,⟨11747,2882303780844470276,6935975771714791407616⟩,⟨11748,4611694831834497028,5570916710260284588032⟩,⟨11749,290482175986368576,2176715800697727090688⟩,⟨11751,73188441780649984,3357307421415138394112⟩,⟨11752,4611690418621382944,3209733468825461981184⟩,⟨11753,2305860601401835778,3209733468825461981184⟩,⟨11754,5188164362916921346,8633076226496070156288⟩,⟨11755,9223380910257209345,4058283696216101355520⟩,⟨11756,11821949072179200,3357307421415138394112⟩,⟨11757,38913915530248256,6419466937650923962368⟩,⟨11758,9227875670841884929,6677721354682857684992⟩,⟨11759,2401333396111362,1733993942928697851904⟩,⟨11760,27021597764223050,2914585563646109155328⟩,⟨11761,2305930970143916044,5792277639144799207424⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk29OK : chunk29.all valid=true := by decide +kernel

private def chunk30 : List Row := [⟨11762,1441187065399085056,6935975771714791407616⟩,⟨11763,1224983505281220610,4464112065837711491072⟩,⟨11764,18446753419625496580,6419466937650923962368⟩,⟨11765,108367866037796865,4058283696216101355520⟩,⟨11766,2305984846213678082,3431094397709976600576⟩,⟨11767,1154047407202238464,3467987885857395703808⟩,⟨11768,9223934986812395528,4058283696216101355520⟩,⟨11769,4611686020843307013,2029141848108050677760⟩,⟨11770,18446744108203507745,3431094397709976600576⟩,⟨11771,288511885492355136,5275768805080931762176⟩,⟨11772,9223376435039698952,3431094397709976600576⟩,⟨11773,9060011246354432,5275768805080931762176⟩,⟨11774,72057680205713408,1143698132569992200192⟩,⟨11775,576469548396478500,2029141848108050677760⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk30OK : chunk30.all valid=true := by decide +kernel

private def suffix30 : List Row := chunk30
private theorem suffix30OK : suffix30.all valid=true := chunk30OK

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
  ((mark ls ||| mark hs) >>> 11264) % 2^512

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checked : cover (rows.map Row.offset) holes = 2^512-1 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem hereHit (entries missing : List ℕ)
    (same : cover entries missing = 2^512-1) (i : ℕ) (inside : i<512) :
    11264+i ∈ entries ∨ 11264+i ∈ missing := by
  have test := congrArg (fun x : ℕ => x.testBit i) same
  rw [cover,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
    decide_eq_true inside] at test
  change (mark entries ||| mark missing).testBit (11264+i)=true at test
  rwa [Nat.testBit_or,Bool.or_eq_true,mark_mem,mark_mem] at test

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro q lo hi outside
  let i := q-906625808
  have within : i<512 := by dsimp [i]; omega
  have rel : 11264+i=q-906614544 := by dsimp [i]; omega
  have hit := hereHit (rows.map Row.offset) holes checked i within
  rw [rel] at hit
  have listed := hit.resolve_right outside
  obtain ⟨row,mem,offset⟩ := List.mem_map.mp listed
  have proof := row_sound row (List.all_eq_true.mp suffix0OK row mem)
  have point : 906614544+row.offset=q := by omega
  rw [point] at proof
  exact proof

end WitnessLedger
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := WitnessLedger.answer
