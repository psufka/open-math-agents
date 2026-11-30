import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib


namespace FourthRep
open Finset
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

end FourthRep

namespace SparseExchangePoints

open Finset

/-- Search only subsets with the requested cardinality and cost within the remaining cap. -/
def scan (hit : ℕ → Bool) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], k, _, acc => k == 0 && hit acc
  | x::xs, k, cap, acc =>
      if k = 0 then hit acc
      else if cap < k*x then false
      else scan hit xs k cap acc || scan hit xs (k-1) (cap-x) (acc+x)

/-- Every actual subset is detected. The order assumption justifies the cheap product bound. -/
theorem detects (hit : ℕ → Bool) (xs : List ℕ) (s : Finset ℕ) (k cap acc : ℕ)
    (ordered : xs.Pairwise (· ≤ ·)) (contained : s ⊆ xs.toFinset) (card : s.card = k)
    (fits : (∑ i ∈ s, i) ≤ cap) (found : hit (acc + (∑ i ∈ s, i)) = true) :
    scan hit xs k cap acc = true := by
  induction xs generalizing s k cap acc with
  | nil =>
      have empty : s = ∅ := Finset.subset_empty.mp (by simpa using contained)
      subst s
      simp only [Finset.card_empty] at card
      subst k
      simpa [scan] using found
  | cons x xs ih =>
      by_cases zero : k = 0
      · have empty : s = ∅ := Finset.card_eq_zero.mp (card.trans zero)
        subst s
        subst k
        simpa [scan] using found
      have ord := List.pairwise_cons.mp ordered
      have minEvery (t : ℕ) (ht : t ∈ s) : x ≤ t := by
        rcases List.mem_cons.mp (List.mem_toFinset.mp (contained ht)) with same | tail
        · omega
        · exact ord.1 t tail
      have lb : k*x ≤ ∑ t ∈ s, t := by
        calc
          k*x = ∑ _t ∈ s, x := by simp [card, Nat.mul_comm]
          _ ≤ _ := sum_le_sum minEvery
      have enough : ¬cap < k*x := by omega
      rw [scan,if_neg zero,if_neg enough,Bool.or_eq_true]
      by_cases picked : x ∈ s
      · right
        let t := s.erase x
        have tSub : t ⊆ xs.toFinset := by
          intro v hv
          have er := mem_erase.mp hv
          rcases List.mem_cons.mp (List.mem_toFinset.mp (contained er.2)) with eq | tail
          · exact False.elim (er.1 eq)
          · exact List.mem_toFinset.mpr tail
        have tCard : t.card = k-1 := by
          simp [t,card_erase_of_mem picked,card]
        have tSum : (∑ i ∈ t, i) + x = ∑ i ∈ s, i := sum_erase_add s (fun v => v) picked
        have tFit : (∑ i ∈ t, i) ≤ cap-x := by omega
        have tFound : hit (acc+x + (∑ i ∈ t, i))=true := by
          rw [show acc+x + (∑ i ∈ t, i) = acc + (∑ i ∈ s, i) by omega]
          exact found
        exact ih t (k-1) (cap-x) (acc+x) ord.2 tSub tCard tFit tFound
      · left
        have tail : s ⊆ xs.toFinset := by
          intro v hv
          rcases List.mem_cons.mp (List.mem_toFinset.mp (contained hv)) with eq | inside
          · exact False.elim (picked (eq ▸ hv))
          · exact List.mem_toFinset.mpr inside
        exact ih s k cap acc ord.2 tail card fits found

end SparseExchangePoints

namespace StaticCostSearch

inductive Tree
  | empty
  | node (pivot : ℕ) (lower upper : Tree)

def contains : Tree → ℕ → Bool
  | .empty, _ => false
  | .node pivot lower upper, q =>
    if q < pivot then contains lower q
    else if pivot < q then contains upper q
    else true

end StaticCostSearch

namespace SparseExchangePoints

open Finset

private theorem excludedBySearch (base cap k floorD floorU : ℕ)
    (down up queries knownUpper : List ℕ) (lowEntry : ℕ → Bool)
    (sortedDown : down.Pairwise (·≤·)) (sortedUp : up.Pairwise (·≤·))
    (qmax : ∀ q∈queries, q≤base+cap)
    (lowerD : ∀ s⊆down.toFinset, s.card=k → floorD≤∑ i∈s,i)
    (lowerU : ∀ s⊆up.toFinset, s.card=k → floorU≤∑ i∈s,i)
    (completeD : scan (fun n => !lowEntry n) down k (cap-floorU) 0=false)
    (completeU : scan (fun n => !(knownUpper.contains n)) up k (cap-floorD) 0=false)
    (exclude : ∀ q∈queries, ∀ u∈knownUpper, base+u+floorD≤q → lowEntry (q-base-u)=false)
    (x y : Finset ℕ) (hx : x⊆down.toFinset) (hy : y⊆up.toFinset)
    (cx : x.card=k) (cy : y.card=k) (q : ℕ) (hq : q∈queries) :
    q ≠ base+(∑ i∈x,i)+(∑ i∈y,i) := by
  intro equation
  let a := ∑ i∈x,i
  let b := ∑ i∈y,i
  have total : q=base+a+b := equation
  have maxq := qmax q hq
  have minA : floorD≤a := lowerD x hx cx
  have minB : floorU≤b := lowerU y hy cy
  have rangeA : a≤cap-floorU := by omega
  have rangeB : b≤cap-floorD := by omega
  have hasB : b∈knownUpper := by
    by_contra n
    have flag : !(knownUpper.contains b)=true := by
      have e : knownUpper.contains b=false := by
        cases h : knownUpper.contains b
        · rfl
        · exact (n (List.contains_iff_mem.mp h)).elim
      simp only [e,Bool.not_false]
    have hit := detects (fun n => !(knownUpper.contains n)) up y k (cap-floorD) 0
      sortedUp hy cy rangeB (by simpa only [Nat.zero_add] using flag)
    rw [completeU] at hit
    contradiction
  have no : lowEntry a=false := by
    have eq : q-base-b=a := by omega
    simpa only [eq] using (exclude q hq b hasB (by omega))
  have flag : !lowEntry a=true := by simp only [no,Bool.not_false]
  have hit := detects (fun n => !lowEntry n) down x k (cap-floorU) 0
    sortedDown hx cx rangeA (by simpa only [Nat.zero_add] using flag)
  rw [completeD] at hit
  contradiction

end SparseExchangePoints

namespace SparseExchangePoints
open Finset

private def downCost : List ℕ := [0,460808,1775446,2597267,2992353,3751788,5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
private def upCost : List ℕ := [2482181,4121116,5878950,7761299,8417408,10474737,11922654,12670189,16652701,22956131,24923122,25935510,28019319]
private def queries : List ℕ := [165059824,165244958,165317004,165435580,165596933,165819259,166018891,166214345,166253042,166254827,166401984,166610609,166623400,166749204,167007957,167036166,167402571,167905194,168147039,168200001,168284333,168310371,168350804,168414959,168732458,168811612,168940442,169345692,169345743,169345801,169346030,169346225,169346848,169348629,169349530,169353491,169357456,169359927,169366014,169378559,169396171,169403373,169429645,169451564,169464008,169507974,169543425,169551857,169607108,169714554,169758288,169779267,169814644,169872185,169891847,169933841,170025046,170310591,170336880,170429618]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 140121294+30308324 := by decide +kernel

private theorem floor (u v : Finset ℕ) (j edge ans : ℕ)
    (shape : u.card=j) (val : (∑ i ∈ u,i)=ans)
    (inside : ∀ i∈u, i≤edge) (outside : ∀ i∈v\u, edge ≤ i)
    (s : Finset ℕ) (sub : s ⊆ v) (hc : s.card=j) :
    ans ≤ ∑ i ∈ s,i := by
  rw [← val]
  exact FourthRep.minimum_sum u s id edge inside
    (fun i hi => outside i (mem_sdiff.mpr ⟨sub (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩))
    (by omega)



private def lowTree : StaticCostSearch.Tree := (.node 13509679 (.node 9778237 (.node 5797013 (.node 2597267 (.node 460808 (.node 0 .empty .empty) (.node 1775446 .empty .empty)) (.node 3751788 (.node 2992353 .empty .empty) .empty)) (.node 8274644 (.node 7780267 (.node 7521514 .empty .empty) .empty) (.node 9583831 (.node 8510580 .empty .empty) .empty))) (.node 12500423 (.node 11524289 (.node 10815026 (.node 10323573 .empty .empty) (.node 11114545 .empty .empty)) (.node 12002159 (.node 11889654 .empty .empty) .empty)) (.node 12971908 (.node 12828761 (.node 12588030 .empty .empty) .empty) (.node 13467685 (.node 13376480 .empty .empty) .empty)))) (.node 14035512 (.node 13937518 (.node 13794418 (.node 13622259 (.node 13586882 .empty .empty) (.node 13686972 .empty .empty)) (.node 13893552 (.node 13858101 .empty .empty) .empty)) (.node 13998153 (.node 13971881 (.node 13949962 .empty .empty) .empty) (.node 14022967 (.node 14005355 .empty .empty) .empty))) (.node 14054678 (.node 14048035 (.node 14044070 (.node 14041599 .empty .empty) .empty) (.node 14052897 (.node 14051996 .empty .empty) .empty)) (.node 14055725 (.node 14055496 (.node 14055301 .empty .empty) .empty) (.node 14055834 (.node 14055783 .empty .empty) .empty)))))
private def upper : List ℕ := [2482181,4121116,5878950,7761299,8417408,10474737,11922654,12670189,16652701,22956131,24923122,25935510,28019319]
private def seen (n : ℕ) : Bool := StaticCostSearch.contains lowTree n

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def allLow : scan (fun n => !seen n) downCost 1 27826143 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def allUpper : scan (fun n => !(upper.contains n)) upCost 1 30308324 0 = false := by
  decide +kernel

private def good (q : ℕ) : Bool :=
  upper.all (fun u => decide (q<140121294+u+0) || !(seen (q-140121294-u)))


private def block1 : List ℕ := [165059824,165244958,165317004,165435580,165596933,165819259,166018891,166214345,166253042,166254827]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checked1 : block1.all good=true := by decide +kernel

private def block2 : List ℕ := [166401984,166610609,166623400,166749204,167007957,167036166,167402571,167905194,168147039,168200001]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checked2 : block2.all good=true := by decide +kernel

private def block3 : List ℕ := [168284333,168310371,168350804,168414959,168732458,168811612,168940442,169345692,169345743,169345801]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checked3 : block3.all good=true := by decide +kernel

private def block4 : List ℕ := [169346030,169346225,169346848,169348629,169349530,169353491,169357456,169359927,169366014,169378559]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checked4 : block4.all good=true := by decide +kernel

private def block5 : List ℕ := [169396171,169403373,169429645,169451564,169464008,169507974,169543425,169551857,169607108,169714554]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checked5 : block5.all good=true := by decide +kernel

private def block6 : List ℕ := [169758288,169779267,169814644,169872185,169891847,169933841,170025046,170310591,170336880,170429618]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checked6 : block6.all good=true := by decide +kernel

private theorem allGood : queries.all good=true := by
  have split : queries=block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 := by decide +kernel
  rw [split]
  simp only [List.all_append,checked1,checked2,checked3,checked4,checked5,checked6,Bool.true_and]

private theorem blocksSound (q : ℕ) (hq : q∈queries) (u : ℕ) (hu : u∈upper)
    (inside : 140121294+u+0≤q) : seen (q-140121294-u)=false := by
  have here : good q=true := List.all_eq_true.mp allGood q hq
  unfold good at here
  have checked := List.all_eq_true.mp here u hu
  have no : ¬ q<140121294+u+0 := Nat.not_lt.mpr inside
  simp only [decide_eq_false no,Bool.false_or,Bool.not_eq_true'] at checked
  exact checked

theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro x y hx hy cx cy q hq
  apply excludedBySearch 140121294 30308324 1 0 2482181
    downCost upCost queries upper seen downOrder upOrder qBound
  · exact floor ([0] : List ℕ).toFinset downCost.toFinset 1 0 0
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181] : List ℕ).toFinset upCost.toFinset 1 2482181 2482181
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact allLow
  · exact allUpper
  · exact blocksSound
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := SparseExchangePoints.answer
