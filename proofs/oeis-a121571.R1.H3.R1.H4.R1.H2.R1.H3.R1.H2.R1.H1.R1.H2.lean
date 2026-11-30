import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib

namespace R147Cardinality
open Finset

private def eligible : List ℕ :=
  (List.range 490).filter (fun p => decide (7≤p ∧ p.Prime))

private theorem eligible_iff (p : ℕ) :
    p∈eligible ↔ p∈(range 490).filter (fun p => 7≤p ∧ p.Prime) := by
  simp [eligible,Finset.mem_filter]

private def enumerated : List ℕ :=
  (eligible.flatMap (fun p =>
    (eligible.filter (fun q => decide (p<q))).map (fun q => p^4/240+q^4/240+2))).filter
      (fun x => decide (x<236760139))

private theorem members (x : ℕ) :
    x∈enumerated ↔ x∈(((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139)) := by
  simp only [enumerated,List.mem_filter,List.mem_flatMap,List.mem_map,decide_eq_true_eq,
    Finset.mem_filter,Finset.mem_image,Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨p,hp,q,⟨hq,ord⟩,rfl⟩,limit⟩
    have different : p≠q := Nat.ne_of_lt ord
    have subset : ({p,q} : Finset ℕ) ⊆ (range 490).filter (fun p => 7≤p ∧ p.Prime) := by
      intro z hz
      rcases (show z=p ∨ z=q by simpa using hz) with rfl | rfl
      · exact (eligible_iff p).mp hp
      · exact (eligible_iff q).mp hq
    exact ⟨⟨{p,q},⟨subset,by simp [different]⟩,by simp [different]⟩,limit⟩
  · rintro ⟨⟨s,⟨subset,card⟩,eq⟩,limit⟩
    obtain ⟨p,q,different,rfl⟩ := Finset.card_eq_two.mp card
    have hp := (eligible_iff p).mpr (subset (by simp))
    have hq := (eligible_iff q).mpr (subset (by simp))
    have sum : p^4/240+q^4/240+2=x := by simpa [different] using eq
    rcases lt_or_gt_of_ne different with ord | ord
    · exact ⟨⟨p,hp,q,⟨hq,ord⟩,sum⟩,limit⟩
    · exact ⟨⟨q,hq,p,⟨hp,ord⟩,by omega⟩,limit⟩

def addFront (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y::ys => if x=y then y::ys else x::y::ys

def squash : List ℕ → List ℕ
  | [] => []
  | x::xs => addFront x (squash xs)

theorem mem_squash (a : ℕ) (xs : List ℕ) : a∈squash xs ↔ a∈xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change a∈addFront x (squash xs) ↔ a∈x::xs
    rw [List.mem_cons,←ih]
    cases h : squash xs with
    | nil => simp [addFront]
    | cons y ys => by_cases e : x=y <;> simp [addFront,e]

theorem increasing_squash (xs : List ℕ) (sorted : xs.Pairwise (·≤·)) : (squash xs).Pairwise (·<·) := by
  induction xs with
  | nil => simp [squash]
  | cons x xs ih =>
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp sorted
    have inc := ih rest
    change (addFront x (squash xs)).Pairwise (·<·)
    cases e : squash xs with
    | nil => simp [addFront]
    | cons y ys =>
      rw [e] at inc
      have contains : y ∈ squash xs := by rw [e];exact List.mem_cons_self ..
      have le := before y ((mem_squash y xs).mp contains)
      by_cases eq : x=y
      · simpa [addFront,eq] using inc
      · rw [addFront,if_neg eq]
        apply List.pairwise_cons.mpr
        refine ⟨?_,inc⟩
        have xy : x<y := lt_of_le_of_ne le eq
        intro t mem
        rcases List.mem_cons.mp mem with rfl|q
        · exact xy
        · exact lt_trans xy ((List.pairwise_cons.mp inc).1 _ q)

def unique (xs : List ℕ) := squash (xs.mergeSort (·≤·))

theorem unique_mem (xs : List ℕ) (a : ℕ) : a∈unique xs ↔ a∈xs :=
  (mem_squash a _).trans (List.mergeSort_perm xs (·≤·)).mem_iff

theorem unique_nodup (xs : List ℕ) : (unique xs).Nodup := by
  have s := increasing_squash _ (List.pairwise_mergeSort' (·≤·) xs)
  exact s.imp fun h => ne_of_lt h


private theorem conversion :
    (unique enumerated).toFinset=(((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139)) := by
  ext x
  exact List.mem_toFinset.trans ((unique_mem enumerated x).trans (members x))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def actual : (unique enumerated).length=3766 := by decide +kernel

theorem correctness : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  exact (congrArg Finset.card conversion).symm.trans
    ((List.toFinset_card_of_nodup (unique_nodup enumerated)).trans actual)

end R147Cardinality

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := R147Cardinality.correctness
