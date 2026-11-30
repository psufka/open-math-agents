import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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

def rejectedDemand (pts : List ℕ) (base small : ℕ) (hit : ℕ → Bool) (u : ℕ) : Bool :=
  pts.any (fun q => decide (base+u+small ≤ q) && !(hit (q-base-u)))

private theorem excludes (base cap jA jB smallA smallB : ℕ)
    (down up qs : List ℕ) (hit : ℕ → Bool)
    (downSorted : down.Pairwise (· ≤ ·)) (upSorted : up.Pairwise (· ≤ ·))
    (upper : ∀ q ∈ qs, q ≤ base+cap)
    (floorA : ∀ a ⊆ down.toFinset, a.card=jA → smallA ≤ ∑ i ∈ a,i)
    (floorB : ∀ b ⊆ up.toFinset, b.card=jB → smallB ≤ ∑ i ∈ b,i)
    (high : scan (rejectedDemand qs base smallA hit) up jB (cap-smallA) 0 = false)
    (low : scan hit down jA (cap-smallB) 0 = false)
    (a b : Finset ℕ) (ha : a ⊆ down.toFinset) (hb : b ⊆ up.toFinset)
    (ca : a.card=jA) (cb : b.card=jB) {q : ℕ} (hq : q∈qs) :
    q ≠ base + (∑ i ∈ a,i) + (∑ i ∈ b,i) := by
  intro equality
  let ca' := ∑ i ∈ a,i
  let cb' := ∑ i ∈ b,i
  have ma : smallA ≤ ca' := floorA a ha ca
  have mb : smallB ≤ cb' := floorB b hb cb
  have qmax := upper q hq
  have eql : q = base+ca'+cb' := equality
  have hbfit : cb' ≤ cap-smallA := by omega
  have hafit : ca' ≤ cap-smallB := by omega
  have valid : hit (q-base-cb')=true := by
    cases bit : hit (q-base-cb') with
    | true => rfl
    | false =>
        have bad : rejectedDemand qs base smallA hit cb'=true := by
          apply List.any_eq_true.mpr
          exact ⟨q,hq,by simp [bit,show base+cb'+smallA≤q by omega]⟩
        have yes := detects (rejectedDemand qs base smallA hit) up b jB (cap-smallA) 0
          upSorted hb cb hbfit (by simpa only [Nat.zero_add] using bad)
        rw [high] at yes
        contradiction
  have hitA : hit ca'=true := by
    rw [show ca'=q-base-cb' by omega]
    exact valid
  have yes := detects hit down a jA (cap-smallB) 0
    downSorted ha ca hafit (by simpa only [Nat.zero_add] using hitA)
  rw [low] at yes
  contradiction


private theorem scan_reassemble (hit : Nat → Bool) (x : Nat) (xs : List Nat) (k cap acc : Nat)
    (notZero : k ≠ 0) (enough : ¬ cap < k*x)
    (skipNoHit : scan hit xs k cap acc = false)
    (takeNoHit : scan hit xs (k-1) (cap-x) (acc+x) = false) :
    scan hit (x::xs) k cap acc = false := by
  rw [scan,if_neg notZero,if_neg enough,skipNoHit,takeNoHit] <;> rfl



private def downCost : List ℕ := [3751788,5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
private def upCost : List ℕ := [2482181,4121116,5878950,7761299,8417408,10474737,11922654,12670189,16652701,22956131,24923122,25935510,28019319,35959209,39685480,46353853,47758671,50641668,55153790,61532184,66597817,71913893,75601084,81352677,89446643,93681496,102539710,114367759,116837373,129723944,132411344,140699922,146417781,155289836,167685426,174132387,177419440,184122539,205290708,220315550,228111025,244283731,252667298,265623175,292945058,297686297,342869855,358969263,387004331,404566435,422699094,428872213,447784652,480643305,501181736,522353146,529553166,551588596,574287245,589794634,597662289,646494914,689374140,698194471,716083718,743546803,771777435,781360657,840713652,861216957,892660769,935894595,992089751,1038811605,1099480304,1149872922,1188775279,1228644767,1255769566,1311348856,1354215641,1383365542]
private def queries : List ℕ := [216570283,220883324]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 143574455+77308869 := by decide +kernel

private theorem floor (u v : Finset ℕ) (j edge ans : ℕ)
    (shape : u.card=j) (val : (∑ i ∈ u,i)=ans)
    (inside : ∀ i∈u, i≤edge) (outside : ∀ i∈v\u, edge ≤ i)
    (s : Finset ℕ) (sub : s ⊆ v) (hc : s.card=j) :
    ans ≤ ∑ i ∈ s,i := by
  rw [← val]
  exact FourthRep.minimum_sum u s id edge inside
    (fun i hi => outside i (mem_sdiff.mpr ⟨sub (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩))
    (by omega)


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def hit6 (q : ℕ) : Bool := (if q < 21667464 then (if q < 19129006 then (if q < 17823306 then (if q < 17385688 then (if q < 17211419 then (if q < 17125962 then (if q < 17123350 then (q == 17075771) else (q == 17123350)) else (if q < 17142711 then (q == 17125962) else (if q < 17167197 then (q == 17142711) else (q == 17167197)))) else (if q < 17277648 then (if q < 17217388 then (q == 17211419) else (if q < 17227457 then (q == 17217388) else (q == 17227457))) else (if q < 17354423 then (q == 17277648) else (if q < 17371172 then (q == 17354423) else (q == 17371172))))) else (if q < 17590751 then (if q < 17456491 then (if q < 17402437 then (q == 17385688) else (q == 17402437)) else (if q < 17494165 then (q == 17456491) else (if q < 17506109 then (q == 17494165) else (q == 17506109)))) else (if q < 17681089 then (if q < 17628425 then (q == 17590751) else (if q < 17645851 then (q == 17628425) else (q == 17645851))) else (if q < 17699228 then (q == 17681089) else (if q < 17803515 then (q == 17699228) else (q == 17803515)))))) else (if q < 18551050 then (if q < 18116618 then (if q < 17890246 then (if q < 17873497 then (q == 17823306) else (q == 17873497)) else (if q < 17915158 then (q == 17890246) else (if q < 17958954 then (q == 17915158) else (q == 17958954)))) else (if q < 18301960 then (if q < 18177496 then (q == 18116618) else (if q < 18241700 then (q == 18177496) else (q == 18241700))) else (if q < 18399364 then (q == 18301960) else (if q < 18459624 then (q == 18399364) else (q == 18459624))))) else (if q < 18833605 then (if q < 18665305 then (if q < 18571267 then (q == 18551050) else (q == 18571267)) else (if q < 18725565 then (q == 18665305) else (if q < 18815903 then (q == 18725565) else (q == 18815903)))) else (if q < 18925031 then (if q < 18850354 then (q == 18833605) else (if q < 18900545 then (q == 18850354) else (q == 18900545))) else (if q < 18985291 then (q == 18925031) else (if q < 19093768 then (q == 18985291) else (q == 19093768))))))) else (if q < 20166883 then (if q < 19510774 then (if q < 19284786 then (if q < 19207159 then (if q < 19133100 then (q == 19129006) else (q == 19133100)) else (if q < 19267360 then (q == 19207159) else (if q < 19268037 then (q == 19267360) else (q == 19268037)))) else (if q < 19411752 then (if q < 19321414 then (q == 19284786) else (if q < 19338163 then (q == 19321414) else (q == 19338163))) else (if q < 19472012 then (q == 19411752) else (if q < 19473100 then (q == 19472012) else (q == 19473100))))) else (if q < 19689617 then (if q < 19581140 then (if q < 19563438 then (q == 19510774) else (q == 19563438)) else (if q < 19597889 then (q == 19581140) else (if q < 19648080 then (q == 19597889) else (q == 19648080)))) else (if q < 19880635 then (if q < 19749877 then (q == 19689617) else (if q < 19841303 then (q == 19749877) else (q == 19841303))) else (if q < 19940895 then (q == 19880635) else (if q < 19998967 then (q == 19940895) else (q == 19998967)))))) else (if q < 21042620 then (if q < 20655076 then (if q < 20219547 then (if q < 20183632 then (q == 20166883) else (q == 20183632)) else (if q < 20497412 then (q == 20219547) else (if q < 20628596 then (q == 20497412) else (q == 20628596)))) else (if q < 20782894 then (if q < 20715954 then (q == 20655076) else (if q < 20732703 then (q == 20715954) else (q == 20732703))) else (if q < 20890934 then (q == 20782894) else (if q < 21011355 then (q == 20890934) else (q == 21011355))))) else (if q < 21388812 then (if q < 21149709 then (if q < 21095997 then (q == 21042620) else (q == 21095997)) else (if q < 21328552 then (q == 21149709) else (if q < 21378743 then (q == 21328552) else (q == 21378743)))) else (if q < 21480238 then (if q < 21439003 then (q == 21388812) else (if q < 21463489 then (q == 21439003) else (q == 21463489))) else (if q < 21530429 then (q == 21480238) else (if q < 21638469 then (q == 21530429) else (q == 21638469)))))))) else (if q < 25776530 then (if q < 23581078 then (if q < 22773283 then (if q < 22136347 then (if q < 21805818 then (if q < 21698729 then (q == 21667464) else (q == 21698729)) else (if q < 21807206 then (q == 21805818) else (if q < 21941466 then (q == 21807206) else (q == 21941466)))) else (if q < 22490537 then (if q < 22186538 then (q == 22136347) else (if q < 22224212 then (q == 22186538) else (q == 22224212))) else (if q < 22554741 then (q == 22490537) else (if q < 22712405 then (q == 22554741) else (q == 22712405))))) else (if q < 23238072 then (if q < 22978346 then (if q < 22907543 then (q == 22773283) else (q == 22907543)) else (if q < 23086386 then (q == 22978346) else (if q < 23146646 then (q == 23086386) else (q == 23146646)))) else (if q < 23520818 then (if q < 23429392 then (q == 23238072) else (if q < 23446141 then (q == 23429392) else (q == 23446141))) else (if q < 23563652 then (q == 23520818) else (if q < 23580401 then (q == 23563652) else (q == 23580401)))))) else (if q < 24479924 then (if q < 23863147 then (if q < 23672129 then (if q < 23634455 then (q == 23581078) else (q == 23634455)) else (if q < 23724793 then (q == 23672129) else (if q < 23823815 then (q == 23724793) else (q == 23823815)))) else (if q < 24176927 then (if q < 23894181 then (q == 23863147) else (if q < 24002658 then (q == 23894181) else (q == 24002658))) else (if q < 24193676 then (q == 24176927) else (if q < 24419664 then (q == 24193676) else (q == 24419664))))) else (if q < 25446001 then (if q < 25028995 then (if q < 24968735 then (q == 24479924) else (q == 24968735)) else (if q < 25203975 then (q == 25028995) else (if q < 25311064 then (q == 25203975) else (q == 25311064)))) else (if q < 25624844 then (if q < 25462750 then (q == 25446001) else (if q < 25620981 then (q == 25462750) else (q == 25620981))) else (if q < 25641593 then (q == 25624844) else (if q < 25691784 then (q == 25641593) else (q == 25691784))))))) else (if q < 29607356 then (if q < 27742433 then (if q < 27068898 then (if q < 26058599 then (if q < 25951510 then (q == 25776530) else (q == 25951510)) else (if q < 26118859 then (q == 26058599) else (if q < 26537253 then (q == 26118859) else (q == 26537253)))) else (if q < 27399427 then (if q < 27086324 then (q == 27068898) else (if q < 27220584 then (q == 27086324) else (q == 27220584))) else (if q < 27503330 then (q == 27399427) else (if q < 27682173 then (q == 27503330) else (q == 27682173))))) else (if q < 28159439 then (if q < 27833859 then (if q < 27816433 then (q == 27742433) else (q == 27816433)) else (if q < 27876693 then (q == 27833859) else (if q < 27985170 then (q == 27876693) else (q == 27985170)))) else (if q < 28732705 then (if q < 28176188 then (q == 28159439) else (if q < 28489968 then (q == 28176188) else (q == 28489968))) else (if q < 28951247 then (q == 28732705) else (if q < 29281776 then (q == 28951247) else (q == 29281776)))))) else (if q < 31995214 then (if q < 29937885 then (if q < 29698782 then (if q < 29624105 then (q == 29607356) else (q == 29624105)) else (if q < 29759042 then (q == 29698782) else (if q < 29934022 then (q == 29759042) else (q == 29934022)))) else (if q < 31381939 then (if q < 30354891 then (q == 29937885) else (if q < 30371640 then (q == 30354891) else (q == 30371640))) else (if q < 31664685 then (q == 31381939) else (if q < 31816371 then (q == 31664685) else (q == 31816371))))) else (if q < 33920397 then (if q < 32472480 then (if q < 32129474 then (q == 31995214) else (if q < 32412220 then (q == 32129474) else (q == 32412220))) else (if q < 33264288 then (q == 32472480) else (if q < 33860137 then (q == 33264288) else (q == 33860137)))) else (if q < 35977726 then (if q < 34011823 then (q == 33920397) else (if q < 34667932 then (q == 34011823) else (q == 34667932))) else (if q < 36725261 then (q == 35977726) else (if q < 38173178 then (q == 36725261) else (q == 38173178)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up6 : scan (rejectedDemand queries 143574455 17070315 hit6) (upCost.drop 0) 6 60238554 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk0 : scan (hit6) (downCost.drop 10) 3 38173178 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk1 : scan (hit6) (downCost.drop 10) 2 27358152 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk2 : scan (hit6) (downCost.drop 9) 3 38173178 0 = false := by
  change scan (hit6) (10815026 :: downCost.drop 10) 3 38173178 0 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 10) 3 38173178 0
    (by decide) (by decide) down6Chunk0 down6Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk3 : scan (hit6) (downCost.drop 9) 2 27849605 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk4 : scan (hit6) (downCost.drop 8) 3 38173178 0 = false := by
  change scan (hit6) (10323573 :: downCost.drop 9) 3 38173178 0 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 9) 3 38173178 0
    (by decide) (by decide) down6Chunk2 down6Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk5 : scan (hit6) (downCost.drop 11) 2 28394941 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk6 : scan (hit6) (downCost.drop 11) 1 17280396 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk7 : scan (hit6) (downCost.drop 10) 2 28394941 9778237 = false := by
  change scan (hit6) (11114545 :: downCost.drop 11) 2 28394941 9778237 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 11) 2 28394941 9778237
    (by decide) (by decide) down6Chunk5 down6Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk8 : scan (hit6) (downCost.drop 10) 1 17579915 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk9 : scan (hit6) (downCost.drop 9) 2 28394941 9778237 = false := by
  change scan (hit6) (10815026 :: downCost.drop 10) 2 28394941 9778237 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 10) 2 28394941 9778237
    (by decide) (by decide) down6Chunk7 down6Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk10 : scan (hit6) (downCost.drop 9) 1 18071368 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk11 : scan (hit6) (downCost.drop 8) 2 28394941 9778237 = false := by
  change scan (hit6) (10323573 :: downCost.drop 9) 2 28394941 9778237 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 9) 2 28394941 9778237
    (by decide) (by decide) down6Chunk9 down6Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk12 : scan (hit6) (downCost.drop 7) 3 38173178 0 = false := by
  change scan (hit6) (9778237 :: downCost.drop 8) 3 38173178 0 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 8) 3 38173178 0
    (by decide) (by decide) down6Chunk4 down6Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk13 : scan (hit6) (downCost.drop 11) 2 28589347 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk14 : scan (hit6) (downCost.drop 11) 1 17474802 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk15 : scan (hit6) (downCost.drop 10) 2 28589347 9583831 = false := by
  change scan (hit6) (11114545 :: downCost.drop 11) 2 28589347 9583831 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 11) 2 28589347 9583831
    (by decide) (by decide) down6Chunk13 down6Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk16 : scan (hit6) (downCost.drop 10) 1 17774321 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk17 : scan (hit6) (downCost.drop 9) 2 28589347 9583831 = false := by
  change scan (hit6) (10815026 :: downCost.drop 10) 2 28589347 9583831 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 10) 2 28589347 9583831
    (by decide) (by decide) down6Chunk15 down6Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk18 : scan (hit6) (downCost.drop 9) 1 18265774 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk19 : scan (hit6) (downCost.drop 8) 2 28589347 9583831 = false := by
  change scan (hit6) (10323573 :: downCost.drop 9) 2 28589347 9583831 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 9) 2 28589347 9583831
    (by decide) (by decide) down6Chunk17 down6Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk20 : scan (hit6) (downCost.drop 8) 1 18811110 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk21 : scan (hit6) (downCost.drop 7) 2 28589347 9583831 = false := by
  change scan (hit6) (9778237 :: downCost.drop 8) 2 28589347 9583831 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 8) 2 28589347 9583831
    (by decide) (by decide) down6Chunk19 down6Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk22 : scan (hit6) (downCost.drop 6) 3 38173178 0 = false := by
  change scan (hit6) (9583831 :: downCost.drop 7) 3 38173178 0 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 7) 3 38173178 0
    (by decide) (by decide) down6Chunk12 down6Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk23 : scan (hit6) (downCost.drop 11) 2 29662598 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk24 : scan (hit6) (downCost.drop 11) 1 18548053 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk25 : scan (hit6) (downCost.drop 10) 2 29662598 8510580 = false := by
  change scan (hit6) (11114545 :: downCost.drop 11) 2 29662598 8510580 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 11) 2 29662598 8510580
    (by decide) (by decide) down6Chunk23 down6Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk26 : scan (hit6) (downCost.drop 10) 1 18847572 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk27 : scan (hit6) (downCost.drop 9) 2 29662598 8510580 = false := by
  change scan (hit6) (10815026 :: downCost.drop 10) 2 29662598 8510580 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 10) 2 29662598 8510580
    (by decide) (by decide) down6Chunk25 down6Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk28 : scan (hit6) (downCost.drop 9) 1 19339025 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk29 : scan (hit6) (downCost.drop 8) 2 29662598 8510580 = false := by
  change scan (hit6) (10323573 :: downCost.drop 9) 2 29662598 8510580 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 9) 2 29662598 8510580
    (by decide) (by decide) down6Chunk27 down6Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk30 : scan (hit6) (downCost.drop 8) 1 19884361 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk31 : scan (hit6) (downCost.drop 7) 2 29662598 8510580 = false := by
  change scan (hit6) (9778237 :: downCost.drop 8) 2 29662598 8510580 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 8) 2 29662598 8510580
    (by decide) (by decide) down6Chunk29 down6Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk32 : scan (hit6) (downCost.drop 7) 1 20078767 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk33 : scan (hit6) (downCost.drop 6) 2 29662598 8510580 = false := by
  change scan (hit6) (9583831 :: downCost.drop 7) 2 29662598 8510580 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 7) 2 29662598 8510580
    (by decide) (by decide) down6Chunk31 down6Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk34 : scan (hit6) (downCost.drop 5) 3 38173178 0 = false := by
  change scan (hit6) (8510580 :: downCost.drop 6) 3 38173178 0 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 6) 3 38173178 0
    (by decide) (by decide) down6Chunk22 down6Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk35 : scan (hit6) (downCost.drop 11) 2 29898534 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk36 : scan (hit6) (downCost.drop 11) 1 18783989 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk37 : scan (hit6) (downCost.drop 10) 2 29898534 8274644 = false := by
  change scan (hit6) (11114545 :: downCost.drop 11) 2 29898534 8274644 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 11) 2 29898534 8274644
    (by decide) (by decide) down6Chunk35 down6Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk38 : scan (hit6) (downCost.drop 10) 1 19083508 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk39 : scan (hit6) (downCost.drop 9) 2 29898534 8274644 = false := by
  change scan (hit6) (10815026 :: downCost.drop 10) 2 29898534 8274644 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 10) 2 29898534 8274644
    (by decide) (by decide) down6Chunk37 down6Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk40 : scan (hit6) (downCost.drop 9) 1 19574961 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk41 : scan (hit6) (downCost.drop 8) 2 29898534 8274644 = false := by
  change scan (hit6) (10323573 :: downCost.drop 9) 2 29898534 8274644 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 9) 2 29898534 8274644
    (by decide) (by decide) down6Chunk39 down6Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk42 : scan (hit6) (downCost.drop 8) 1 20120297 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk43 : scan (hit6) (downCost.drop 7) 2 29898534 8274644 = false := by
  change scan (hit6) (9778237 :: downCost.drop 8) 2 29898534 8274644 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 8) 2 29898534 8274644
    (by decide) (by decide) down6Chunk41 down6Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk44 : scan (hit6) (downCost.drop 7) 1 20314703 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk45 : scan (hit6) (downCost.drop 6) 2 29898534 8274644 = false := by
  change scan (hit6) (9583831 :: downCost.drop 7) 2 29898534 8274644 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 7) 2 29898534 8274644
    (by decide) (by decide) down6Chunk43 down6Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk46 : scan (hit6) (downCost.drop 6) 1 21387954 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk47 : scan (hit6) (downCost.drop 5) 2 29898534 8274644 = false := by
  change scan (hit6) (8510580 :: downCost.drop 6) 2 29898534 8274644 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 6) 2 29898534 8274644
    (by decide) (by decide) down6Chunk45 down6Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk48 : scan (hit6) (downCost.drop 4) 3 38173178 0 = false := by
  change scan (hit6) (8274644 :: downCost.drop 5) 3 38173178 0 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 5) 3 38173178 0
    (by decide) (by decide) down6Chunk34 down6Chunk47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk49 : scan (hit6) (downCost.drop 11) 2 30392911 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk50 : scan (hit6) (downCost.drop 11) 1 19278366 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk51 : scan (hit6) (downCost.drop 10) 2 30392911 7780267 = false := by
  change scan (hit6) (11114545 :: downCost.drop 11) 2 30392911 7780267 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 11) 2 30392911 7780267
    (by decide) (by decide) down6Chunk49 down6Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk52 : scan (hit6) (downCost.drop 10) 1 19577885 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk53 : scan (hit6) (downCost.drop 9) 2 30392911 7780267 = false := by
  change scan (hit6) (10815026 :: downCost.drop 10) 2 30392911 7780267 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 10) 2 30392911 7780267
    (by decide) (by decide) down6Chunk51 down6Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk54 : scan (hit6) (downCost.drop 9) 1 20069338 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk55 : scan (hit6) (downCost.drop 8) 2 30392911 7780267 = false := by
  change scan (hit6) (10323573 :: downCost.drop 9) 2 30392911 7780267 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 9) 2 30392911 7780267
    (by decide) (by decide) down6Chunk53 down6Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk56 : scan (hit6) (downCost.drop 8) 1 20614674 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk57 : scan (hit6) (downCost.drop 7) 2 30392911 7780267 = false := by
  change scan (hit6) (9778237 :: downCost.drop 8) 2 30392911 7780267 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 8) 2 30392911 7780267
    (by decide) (by decide) down6Chunk55 down6Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk58 : scan (hit6) (downCost.drop 7) 1 20809080 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk59 : scan (hit6) (downCost.drop 6) 2 30392911 7780267 = false := by
  change scan (hit6) (9583831 :: downCost.drop 7) 2 30392911 7780267 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 7) 2 30392911 7780267
    (by decide) (by decide) down6Chunk57 down6Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk60 : scan (hit6) (downCost.drop 6) 1 21882331 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk61 : scan (hit6) (downCost.drop 5) 2 30392911 7780267 = false := by
  change scan (hit6) (8510580 :: downCost.drop 6) 2 30392911 7780267 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 6) 2 30392911 7780267
    (by decide) (by decide) down6Chunk59 down6Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk62 : scan (hit6) (downCost.drop 5) 1 22118267 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk63 : scan (hit6) (downCost.drop 4) 2 30392911 7780267 = false := by
  change scan (hit6) (8274644 :: downCost.drop 5) 2 30392911 7780267 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 5) 2 30392911 7780267
    (by decide) (by decide) down6Chunk61 down6Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk64 : scan (hit6) (downCost.drop 3) 3 38173178 0 = false := by
  change scan (hit6) (7780267 :: downCost.drop 4) 3 38173178 0 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 4) 3 38173178 0
    (by decide) (by decide) down6Chunk48 down6Chunk63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk65 : scan (hit6) (downCost.drop 11) 2 30651664 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk66 : scan (hit6) (downCost.drop 11) 1 19537119 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk67 : scan (hit6) (downCost.drop 10) 2 30651664 7521514 = false := by
  change scan (hit6) (11114545 :: downCost.drop 11) 2 30651664 7521514 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 11) 2 30651664 7521514
    (by decide) (by decide) down6Chunk65 down6Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk68 : scan (hit6) (downCost.drop 10) 1 19836638 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk69 : scan (hit6) (downCost.drop 9) 2 30651664 7521514 = false := by
  change scan (hit6) (10815026 :: downCost.drop 10) 2 30651664 7521514 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 10) 2 30651664 7521514
    (by decide) (by decide) down6Chunk67 down6Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk70 : scan (hit6) (downCost.drop 9) 1 20328091 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk71 : scan (hit6) (downCost.drop 8) 2 30651664 7521514 = false := by
  change scan (hit6) (10323573 :: downCost.drop 9) 2 30651664 7521514 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 9) 2 30651664 7521514
    (by decide) (by decide) down6Chunk69 down6Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk72 : scan (hit6) (downCost.drop 8) 1 20873427 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk73 : scan (hit6) (downCost.drop 7) 2 30651664 7521514 = false := by
  change scan (hit6) (9778237 :: downCost.drop 8) 2 30651664 7521514 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 8) 2 30651664 7521514
    (by decide) (by decide) down6Chunk71 down6Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk74 : scan (hit6) (downCost.drop 7) 1 21067833 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk75 : scan (hit6) (downCost.drop 6) 2 30651664 7521514 = false := by
  change scan (hit6) (9583831 :: downCost.drop 7) 2 30651664 7521514 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 7) 2 30651664 7521514
    (by decide) (by decide) down6Chunk73 down6Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk76 : scan (hit6) (downCost.drop 6) 1 22141084 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk77 : scan (hit6) (downCost.drop 5) 2 30651664 7521514 = false := by
  change scan (hit6) (8510580 :: downCost.drop 6) 2 30651664 7521514 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 6) 2 30651664 7521514
    (by decide) (by decide) down6Chunk75 down6Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk78 : scan (hit6) (downCost.drop 5) 1 22377020 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk79 : scan (hit6) (downCost.drop 4) 2 30651664 7521514 = false := by
  change scan (hit6) (8274644 :: downCost.drop 5) 2 30651664 7521514 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 5) 2 30651664 7521514
    (by decide) (by decide) down6Chunk77 down6Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk80 : scan (hit6) (downCost.drop 4) 1 22871397 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk81 : scan (hit6) (downCost.drop 3) 2 30651664 7521514 = false := by
  change scan (hit6) (7780267 :: downCost.drop 4) 2 30651664 7521514 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 4) 2 30651664 7521514
    (by decide) (by decide) down6Chunk79 down6Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk82 : scan (hit6) (downCost.drop 2) 3 38173178 0 = false := by
  change scan (hit6) (7521514 :: downCost.drop 3) 3 38173178 0 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 3) 3 38173178 0
    (by decide) (by decide) down6Chunk64 down6Chunk81

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk83 : scan (hit6) (downCost.drop 11) 2 32376165 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk84 : scan (hit6) (downCost.drop 11) 1 21261620 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk85 : scan (hit6) (downCost.drop 10) 2 32376165 5797013 = false := by
  change scan (hit6) (11114545 :: downCost.drop 11) 2 32376165 5797013 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 11) 2 32376165 5797013
    (by decide) (by decide) down6Chunk83 down6Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk86 : scan (hit6) (downCost.drop 10) 1 21561139 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk87 : scan (hit6) (downCost.drop 9) 2 32376165 5797013 = false := by
  change scan (hit6) (10815026 :: downCost.drop 10) 2 32376165 5797013 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 10) 2 32376165 5797013
    (by decide) (by decide) down6Chunk85 down6Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk88 : scan (hit6) (downCost.drop 9) 1 22052592 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk89 : scan (hit6) (downCost.drop 8) 2 32376165 5797013 = false := by
  change scan (hit6) (10323573 :: downCost.drop 9) 2 32376165 5797013 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 9) 2 32376165 5797013
    (by decide) (by decide) down6Chunk87 down6Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk90 : scan (hit6) (downCost.drop 8) 1 22597928 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk91 : scan (hit6) (downCost.drop 7) 2 32376165 5797013 = false := by
  change scan (hit6) (9778237 :: downCost.drop 8) 2 32376165 5797013 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 8) 2 32376165 5797013
    (by decide) (by decide) down6Chunk89 down6Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk92 : scan (hit6) (downCost.drop 7) 1 22792334 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk93 : scan (hit6) (downCost.drop 6) 2 32376165 5797013 = false := by
  change scan (hit6) (9583831 :: downCost.drop 7) 2 32376165 5797013 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 7) 2 32376165 5797013
    (by decide) (by decide) down6Chunk91 down6Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk94 : scan (hit6) (downCost.drop 6) 1 23865585 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk95 : scan (hit6) (downCost.drop 5) 2 32376165 5797013 = false := by
  change scan (hit6) (8510580 :: downCost.drop 6) 2 32376165 5797013 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 6) 2 32376165 5797013
    (by decide) (by decide) down6Chunk93 down6Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk96 : scan (hit6) (downCost.drop 5) 1 24101521 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk97 : scan (hit6) (downCost.drop 4) 2 32376165 5797013 = false := by
  change scan (hit6) (8274644 :: downCost.drop 5) 2 32376165 5797013 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 5) 2 32376165 5797013
    (by decide) (by decide) down6Chunk95 down6Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk98 : scan (hit6) (downCost.drop 4) 1 24595898 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk99 : scan (hit6) (downCost.drop 3) 2 32376165 5797013 = false := by
  change scan (hit6) (7780267 :: downCost.drop 4) 2 32376165 5797013 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 4) 2 32376165 5797013
    (by decide) (by decide) down6Chunk97 down6Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk100 : scan (hit6) (downCost.drop 3) 1 24854651 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk101 : scan (hit6) (downCost.drop 2) 2 32376165 5797013 = false := by
  change scan (hit6) (7521514 :: downCost.drop 3) 2 32376165 5797013 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 3) 2 32376165 5797013
    (by decide) (by decide) down6Chunk99 down6Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk102 : scan (hit6) (downCost.drop 1) 3 38173178 0 = false := by
  change scan (hit6) (5797013 :: downCost.drop 2) 3 38173178 0 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 2) 3 38173178 0
    (by decide) (by decide) down6Chunk82 down6Chunk101

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk103 : scan (hit6) (downCost.drop 11) 2 34421390 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk104 : scan (hit6) (downCost.drop 11) 1 23306845 14866333 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk105 : scan (hit6) (downCost.drop 10) 2 34421390 3751788 = false := by
  change scan (hit6) (11114545 :: downCost.drop 11) 2 34421390 3751788 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 11) 2 34421390 3751788
    (by decide) (by decide) down6Chunk103 down6Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk106 : scan (hit6) (downCost.drop 10) 1 23606364 14566814 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk107 : scan (hit6) (downCost.drop 9) 2 34421390 3751788 = false := by
  change scan (hit6) (10815026 :: downCost.drop 10) 2 34421390 3751788 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 10) 2 34421390 3751788
    (by decide) (by decide) down6Chunk105 down6Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk108 : scan (hit6) (downCost.drop 9) 1 24097817 14075361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk109 : scan (hit6) (downCost.drop 8) 2 34421390 3751788 = false := by
  change scan (hit6) (10323573 :: downCost.drop 9) 2 34421390 3751788 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 9) 2 34421390 3751788
    (by decide) (by decide) down6Chunk107 down6Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk110 : scan (hit6) (downCost.drop 8) 1 24643153 13530025 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk111 : scan (hit6) (downCost.drop 7) 2 34421390 3751788 = false := by
  change scan (hit6) (9778237 :: downCost.drop 8) 2 34421390 3751788 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 8) 2 34421390 3751788
    (by decide) (by decide) down6Chunk109 down6Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk112 : scan (hit6) (downCost.drop 7) 1 24837559 13335619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk113 : scan (hit6) (downCost.drop 6) 2 34421390 3751788 = false := by
  change scan (hit6) (9583831 :: downCost.drop 7) 2 34421390 3751788 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 7) 2 34421390 3751788
    (by decide) (by decide) down6Chunk111 down6Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk114 : scan (hit6) (downCost.drop 6) 1 25910810 12262368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk115 : scan (hit6) (downCost.drop 5) 2 34421390 3751788 = false := by
  change scan (hit6) (8510580 :: downCost.drop 6) 2 34421390 3751788 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 6) 2 34421390 3751788
    (by decide) (by decide) down6Chunk113 down6Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk116 : scan (hit6) (downCost.drop 5) 1 26146746 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk117 : scan (hit6) (downCost.drop 4) 2 34421390 3751788 = false := by
  change scan (hit6) (8274644 :: downCost.drop 5) 2 34421390 3751788 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 5) 2 34421390 3751788
    (by decide) (by decide) down6Chunk115 down6Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk118 : scan (hit6) (downCost.drop 4) 1 26641123 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk119 : scan (hit6) (downCost.drop 3) 2 34421390 3751788 = false := by
  change scan (hit6) (7780267 :: downCost.drop 4) 2 34421390 3751788 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 4) 2 34421390 3751788
    (by decide) (by decide) down6Chunk117 down6Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk120 : scan (hit6) (downCost.drop 3) 1 26899876 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk121 : scan (hit6) (downCost.drop 2) 2 34421390 3751788 = false := by
  change scan (hit6) (7521514 :: downCost.drop 3) 2 34421390 3751788 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 3) 2 34421390 3751788
    (by decide) (by decide) down6Chunk119 down6Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk122 : scan (hit6) (downCost.drop 2) 1 28624377 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk123 : scan (hit6) (downCost.drop 1) 2 34421390 3751788 = false := by
  change scan (hit6) (5797013 :: downCost.drop 2) 2 34421390 3751788 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 2) 2 34421390 3751788
    (by decide) (by decide) down6Chunk121 down6Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6 : scan (hit6) (downCost.drop 0) 3 38173178 0 = false := by
  change scan (hit6) (3751788 :: downCost.drop 1) 3 38173178 0 = false
  exact scan_reassemble (hit6) 3751788 (downCost.drop 1) 3 38173178 0
    (by decide) (by decide) down6Chunk102 down6Chunk123

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row6 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=6) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 143574455 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 143574455 77308869 3 6 17070315 39135691 downCost upCost queries hit6 downOrder upOrder qBound
  · exact floor ([3751788,5797013,7521514] : List ℕ).toFinset downCost.toFinset 3 7521514 17070315
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950,7761299,8417408,10474737] : List ℕ).toFinset upCost.toFinset 6 10474737 39135691
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up6
  · simpa only [List.drop_zero] using down6
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=6 := by omega
  exact row6 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := SparseExchangePoints.answer
