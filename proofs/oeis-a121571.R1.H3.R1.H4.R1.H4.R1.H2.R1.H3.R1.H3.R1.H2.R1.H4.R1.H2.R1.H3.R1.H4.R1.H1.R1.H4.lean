import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1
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



private def downCost : List ℕ := [10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
private def upCost : List ℕ := [2057329,3505246,4252781,8235293,14538723,16505714,17518102,19601911,27541801,31268072,37936445,39341263,42224260,46736382,53114776,58180409,63496485,67183676,72935269,81029235,85264088,94122302,105950351,108419965,121306536,123993936,132282514,138000373,146872428,159268018,165714979,169002032,175705131,196873300,211898142,219693617,235866323,244249890,257205767,284527650,289268889,334452447,350551855,378586923,396149027,414281686,420454805,439367244,472225897,492764328,513935738,521135758,543171188,565869837,581377226,589244881,638077506,680956732,689777063,707666310,735129395,763360027,772943249,832296244,852799549,884243361,927477187,983672343,1030394197,1091062896,1141455514,1180357871,1220227359,1247352158,1302931448,1345798233,1374948134]
private def queries : List ℕ := [341276146,342458632,347021483]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 243357760+103663723 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 43766792 then (if q < 37295663 then (if q < 34817455 then (if q < 33795935 then (if q < 33183605 then (if q < 32878302 then (if q < 32730705 then (if q < 32625512 then (if q < 32622902 then (q == 32622003) else (q == 32622902)) else (if q < 32663600 then (q == 32625512) else (if q < 32665102 then (q == 32663600) else (q == 32665102)))) else (if q < 32782780 then (if q < 32732812 then (q == 32730705) else (q == 32732812)) else (if q < 32798403 then (q == 32782780) else (if q < 32847523 then (q == 32798403) else (q == 32847523))))) else (if q < 33048400 then (if q < 32955144 then (if q < 32918174 then (q == 32878302) else (q == 32918174)) else (if q < 32961273 then (q == 32955144) else (if q < 32980010 then (q == 32961273) else (q == 32980010)))) else (if q < 33113311 then (if q < 33099129 then (q == 33048400) else (q == 33099129)) else (if q < 33115921 then (q == 33113311) else (if q < 33165656 then (q == 33115921) else (q == 33165656)))))) else (if q < 33480347 then (if q < 33300994 then (if q < 33218309 then (if q < 33193210 then (q == 33183605) else (q == 33193210)) else (if q < 33282474 then (q == 33218309) else (if q < 33283117 then (q == 33282474) else (q == 33283117)))) else (if q < 33394117 then (if q < 33353703 then (q == 33300994) else (q == 33353703)) else (if q < 33397376 then (q == 33394117) else (if q < 33412637 then (q == 33397376) else (q == 33412637))))) else (if q < 33637293 then (if q < 33548548 then (if q < 33545938 then (q == 33480347) else (q == 33545938)) else (if q < 33625837 then (q == 33548548) else (if q < 33628739 then (q == 33625837) else (q == 33628739)))) else (if q < 33718646 then (if q < 33702679 then (q == 33637293) else (q == 33702679)) else (if q < 33745778 then (q == 33718646) else (if q < 33745995 then (q == 33745778) else (q == 33745995))))))) else (if q < 34316284 then (if q < 34066979 then (if q < 33913191 then (if q < 33846664 then (if q < 33804489 then (q == 33795935) else (q == 33804489)) else (if q < 33847588 then (q == 33846664) else (if q < 33862813 then (q == 33847588) else (q == 33862813)))) else (if q < 34002236 then (if q < 33980889 then (q == 33913191) else (q == 33980889)) else (if q < 34030009 then (q == 34002236) else (if q < 34060788 then (q == 34030009) else (q == 34060788))))) else (if q < 34137630 then (if q < 34079525 then (if q < 34069920 then (q == 34066979) else (q == 34069920)) else (if q < 34111517 then (q == 34079525) else (if q < 34119054 then (q == 34111517) else (q == 34119054)))) else (if q < 34230697 then (if q < 34178622 then (q == 34137630) else (q == 34178622)) else (if q < 34295440 then (q == 34230697) else (if q < 34313382 then (q == 34295440) else (q == 34313382)))))) else (if q < 34595123 then (if q < 34483480 then (if q < 34384828 then (if q < 34366091 then (q == 34316284) else (q == 34366091)) else (if q < 34412666 then (q == 34384828) else (if q < 34427927 then (q == 34412666) else (q == 34427927)))) else (if q < 34560329 then (if q < 34555627 then (q == 34483480) else (q == 34555627)) else (if q < 34561228 then (q == 34560329) else (if q < 34579862 then (q == 34561228) else (q == 34579862))))) else (if q < 34731034 then (if q < 34641127 then (if q < 34630591 then (q == 34595123) else (q == 34630591)) else (if q < 34705812 then (q == 34641127) else (if q < 34728424 then (q == 34705812) else (q == 34728424)))) else (if q < 34749771 then (if q < 34748911 then (q == 34731034) else (if q < 34749128 then (q == 34748911) else (q == 34749128))) else (if q < 34808323 then (q == 34749771) else (if q < 34814514 then (q == 34808323) else (q == 34814514)))))))) else (if q < 36078508 then (if q < 35496663 then (if q < 35160201 then (if q < 34928264 then (if q < 34859052 then (if q < 34845293 then (q == 34817455) else (q == 34845293)) else (if q < 34866589 then (q == 34859052) else (if q < 34885165 then (q == 34866589) else (q == 34885165)))) else (if q < 35063819 then (if q < 34988254 then (q == 34928264) else (q == 34988254)) else (if q < 35079367 then (q == 35063819) else (if q < 35150596 then (q == 35079367) else (q == 35150596))))) else (if q < 35328672 then (if q < 35249465 then (if q < 35188684 then (q == 35160201) else (q == 35188684)) else (if q < 35252406 then (q == 35249465) else (if q < 35307864 then (q == 35252406) else (q == 35307864)))) else (if q < 35477926 then (if q < 35361108 then (q == 35328672) else (q == 35361108)) else (if q < 35495868 then (q == 35477926) else (if q < 35496446 then (q == 35495868) else (q == 35496446)))))) else (if q < 35826902 then (if q < 35718200 then (if q < 35527442 then (if q < 35499273 then (q == 35496663) else (q == 35499273)) else (if q < 35592828 then (q == 35527442) else (if q < 35667958 then (q == 35592828) else (q == 35667958)))) else (if q < 35742815 then (if q < 35721102 then (q == 35718200) else (q == 35721102)) else (if q < 35761299 then (q == 35742815) else (if q < 35761516 then (q == 35761299) else (q == 35761516))))) else (if q < 35997000 then (if q < 35832745 then (if q < 35829804 then (q == 35826902) else (q == 35829804)) else (if q < 35888298 then (q == 35832745) else (if q < 35931397 then (q == 35888298) else (q == 35931397)))) else (if q < 36027779 then (if q < 35999941 then (q == 35997000) else (if q < 36003544 then (q == 35999941) else (q == 36003544))) else (if q < 36057366 then (q == 36027779) else (if q < 36076207 then (q == 36057366) else (q == 36076207))))))) else (if q < 36644138 then (if q < 36314506 then (if q < 36197688 then (if q < 36153729 then (if q < 36086045 then (q == 36078508) else (q == 36086045)) else (if q < 36163334 then (q == 36153729) else (if q < 36170740 then (q == 36163334) else (q == 36170740)))) else (if q < 36262431 then (if q < 36261853 then (q == 36197688) else (q == 36261853)) else (if q < 36274977 then (q == 36262431) else (if q < 36280373 then (q == 36274977) else (q == 36280373))))) else (if q < 36508834 then (if q < 36371170 then (if q < 36333082 then (q == 36314506) else (q == 36333082)) else (if q < 36468637 then (q == 36371170) else (if q < 36490350 then (q == 36468637) else (q == 36490350)))) else (if q < 36511736 then (if q < 36509051 then (q == 36508834) else (q == 36509051)) else (if q < 36608118 then (q == 36511736) else (if q < 36636601 then (q == 36608118) else (q == 36636601)))))) else (if q < 36901264 then (if q < 36775314 then (if q < 36733490 then (if q < 36678932 then (q == 36644138) else (q == 36678932)) else (if q < 36751079 then (q == 36733490) else (if q < 36755781 then (q == 36751079) else (q == 36755781)))) else (if q < 36833580 then (if q < 36826043 then (q == 36775314) else (q == 36826043)) else (if q < 36842192 then (q == 36833580) else (if q < 36900686 then (q == 36842192) else (q == 36900686))))) else (if q < 37095823 then (if q < 36944580 then (if q < 36943785 then (q == 36901264) else (q == 36943785)) else (if q < 36962522 then (q == 36944580) else (if q < 37009388 then (q == 36962522) else (q == 37009388)))) else (if q < 37175722 then (if q < 37098433 then (q == 37095823) else (if q < 37166117 then (q == 37098433) else (q == 37166117))) else (if q < 37239852 then (q == 37175722) else (if q < 37274819 then (q == 37239852) else (q == 37274819))))))))) else (if q < 40472862 then (if q < 38700481 then (if q < 37938267 then (if q < 37685191 then (if q < 37462859 then (if q < 37384136 then (if q < 37336215 then (q == 37295663) else (q == 37336215)) else (if q < 37391673 then (q == 37384136) else (if q < 37444917 then (q == 37391673) else (q == 37444917)))) else (if q < 37524124 then (if q < 37481025 then (q == 37462859) else (q == 37481025)) else (if q < 37611251 then (q == 37524124) else (if q < 37656526 then (q == 37611251) else (q == 37656526))))) else (if q < 37826624 then (if q < 37728290 then (if q < 37691320 then (q == 37685191) else (q == 37691320)) else (if q < 37728507 then (q == 37728290) else (if q < 37819087 then (q == 37728507) else (q == 37819087)))) else (if q < 37845968 then (if q < 37845325 then (q == 37826624) else (q == 37845325)) else (if q < 37913652 then (q == 37845968) else (if q < 37916554 then (q == 37913652) else (q == 37916554)))))) else (if q < 38404061 then (if q < 38281497 then (if q < 38024357 then (if q < 37956968 then (q == 37938267) else (q == 37956968)) else (if q < 38043198 then (q == 38024357) else (if q < 38083750 then (q == 38043198) else (q == 38083750)))) else (if q < 38348603 then (if q < 38286600 then (q == 38281497) else (q == 38286600)) else (if q < 38358786 then (q == 38348603) else (if q < 38367340 then (q == 38358786) else (q == 38367340))))) else (if q < 38543740 then (if q < 38457305 then (if q < 38410439 then (q == 38404061) else (q == 38410439)) else (if q < 38475825 then (q == 38457305) else (if q < 38476042 then (q == 38475825) else (q == 38476042)))) else (if q < 38574159 then (if q < 38566622 then (q == 38543740) else (q == 38566622)) else (if q < 38592860 then (q == 38574159) else (if q < 38623639 then (q == 38592860) else (q == 38623639))))))) else (if q < 39491115 then (if q < 39133108 then (if q < 38928942 then (if q < 38839590 then (if q < 38839012 then (q == 38700481) else (q == 38839012)) else (if q < 38867677 then (q == 38839590) else (if q < 38910776 then (q == 38867677) else (q == 38910776)))) else (if q < 39036745 then (if q < 39034135 then (q == 38928942) else (q == 39034135)) else (if q < 39046331 then (q == 39036745) else (if q < 39096138 then (q == 39046331) else (q == 39096138))))) else (if q < 39291275 then (if q < 39157974 then (if q < 39142713 then (q == 39133108) else (q == 39142713)) else (if q < 39206843 then (q == 39157974) else (if q < 39290376 then (q == 39206843) else (q == 39290376)))) else (if q < 39371174 then (if q < 39293885 then (q == 39291275) else (q == 39293885)) else (if q < 39448016 then (q == 39371174) else (if q < 39469086 then (q == 39448016) else (q == 39469086)))))) else (if q < 40022076 then (if q < 39812316 then (if q < 39623517 then (if q < 39586547 then (q == 39491115) else (q == 39586547)) else (if q < 39658311 then (q == 39623517) else (if q < 39700806 then (q == 39658311) else (q == 39700806)))) else (if q < 39851978 then (if q < 39815257 then (q == 39812316) else (q == 39815257)) else (if q < 39880643 then (q == 39851978) else (if q < 39923959 then (q == 39880643) else (q == 39923959))))) else (if q < 40219231 then (if q < 40040777 then (if q < 40039878 then (q == 40022076) else (q == 40039878)) else (if q < 40058719 then (q == 40040777) else (if q < 40216621 then (q == 40058719) else (q == 40216621)))) else (if q < 40370409 then (if q < 40305666 then (q == 40219231) else (if q < 40315594 then (q == 40305666) else (q == 40315594))) else (if q < 40371052 then (q == 40370409) else (if q < 40451149 then (q == 40371052) else (q == 40451149)))))))) else (if q < 42025710 then (if q < 41222364 then (if q < 40824704 then (if q < 40590630 then (if q < 40494248 then (if q < 40482052 then (q == 40472862) else (q == 40482052)) else (if q < 40559851 then (q == 40494248) else (if q < 40562792 then (q == 40559851) else (q == 40562792)))) else (if q < 40738293 then (if q < 40733591 then (q == 40590630) else (q == 40733591)) else (if q < 40787413 then (q == 40738293) else (if q < 40806003 then (q == 40787413) else (q == 40806003))))) else (if q < 41053201 then (if q < 40895933 then (if q < 40883292 then (q == 40824704) else (q == 40883292)) else (if q < 40934021 then (q == 40895933) else (if q < 41034464 then (q == 40934021) else (q == 41034464)))) else (if q < 41117944 then (if q < 41063129 then (q == 41053201) else (q == 41063129)) else (if q < 41120554 then (q == 41117944) else (if q < 41148723 then (q == 41120554) else (q == 41148723)))))) else (if q < 41553538 then (if q < 41382797 then (if q < 41338165 then (if q < 41241783 then (q == 41222364) else (q == 41241783)) else (if q < 41366648 then (q == 41338165) else (if q < 41374185 then (q == 41366648) else (q == 41374185)))) else (if q < 41485828 then (if q < 41463537 then (q == 41382797) else (q == 41463537)) else (if q < 41506636 then (q == 41485828) else (if q < 41552895 then (q == 41506636) else (q == 41552895))))) else (if q < 41896258 then (if q < 41664538 then (if q < 41572239 then (q == 41553538) else (q == 41572239)) else (if q < 41802703 then (q == 41664538) else (if q < 41818969 then (q == 41802703) else (q == 41818969)))) else (if q < 41969899 then (if q < 41899066 then (q == 41896258) else (if q < 41920779 then (q == 41899066) else (q == 41920779))) else (if q < 42006869 then (q == 41969899) else (if q < 42007768 then (q == 42006869) else (q == 42007768))))))) else (if q < 42911454 then (if q < 42501118 then (if q < 42303040 then (if q < 42235330 then (if q < 42130332 then (q == 42025710) else (q == 42130332)) else (if q < 42254171 then (q == 42235330) else (if q < 42300430 then (q == 42254171) else (q == 42300430)))) else (if q < 42381938 then (if q < 42331209 then (q == 42303040) else (q == 42331209)) else (if q < 42386573 then (q == 42381938) else (if q < 42389475 then (q == 42386573) else (q == 42389475))))) else (if q < 42583803 then (if q < 42556671 then (if q < 42549134 then (q == 42501118) else (q == 42549134)) else (if q < 42565283 then (q == 42556671) else (if q < 42565861 then (q == 42565283) else (q == 42565861)))) else (if q < 42668314 then (if q < 42646601 then (q == 42583803) else (q == 42646601)) else (if q < 42754404 then (q == 42668314) else (if q < 42822102 then (q == 42754404) else (q == 42822102)))))) else (if q < 43349788 then (if q < 43078744 then (if q < 43016647 then (if q < 43001455 then (q == 42911454) else (q == 43001455)) else (if q < 43019257 then (q == 43016647) else (if q < 43020156 then (q == 43019257) else (q == 43020156)))) else (if q < 43137010 then (if q < 43129473 then (q == 43078744) else (q == 43129473)) else (if q < 43189355 then (q == 43137010) else (if q < 43312818 then (q == 43189355) else (q == 43312818))))) else (if q < 43569059 then (if q < 43417816 then (if q < 43401863 then (q == 43349788) else (q == 43401863)) else (if q < 43430528 then (q == 43417816) else (if q < 43473627 then (q == 43430528) else (q == 43473627)))) else (if q < 43658989 then (if q < 43569637 then (q == 43569059) else (if q < 43578249 then (q == 43569637) else (q == 43578249))) else (if q < 43748347 then (q == 43658989) else (if q < 43766289 then (q == 43748347) else (q == 43766289)))))))))) else (if q < 53336517 then (if q < 47641595 then (if q < 45545240 then (if q < 44760735 then (if q < 44199133 then (if q < 44004588 then (if q < 43834490 then (if q < 43769694 then (q == 43766792) else (q == 43769694)) else (if q < 43936890 then (q == 43834490) else (if q < 43988621 then (q == 43936890) else (q == 43988621)))) else (if q < 44031937 then (if q < 44031720 then (q == 44004588) else (q == 44031720)) else (if q < 44097323 then (q == 44031937) else (if q < 44149398 then (q == 44097323) else (q == 44149398))))) else (if q < 44464564 then (if q < 44202321 then (if q < 44201743 then (q == 44199133) else (q == 44201743)) else (if q < 44221162 then (q == 44202321) else (if q < 44353564 then (q == 44221162) else (q == 44353564)))) else (if q < 44582025 then (if q < 44532274 then (q == 44464564) else (q == 44532274)) else (if q < 44584927 then (q == 44582025) else (if q < 44752123 then (q == 44584927) else (q == 44752123)))))) else (if q < 45171107 then (if q < 44949278 then (if q < 44779472 then (if q < 44779255 then (q == 44760735) else (q == 44779255)) else (if q < 44782082 then (q == 44779472) else (if q < 44878445 then (q == 44782082) else (q == 44878445)))) else (if q < 45035713 then (if q < 45016976 then (q == 44949278) else (q == 45016976)) else (if q < 45100456 then (q == 45035713) else (if q < 45103066 then (q == 45100456) else (q == 45103066))))) else (if q < 45368854 then (if q < 45214206 then (if q < 45212099 then (q == 45171107) else (q == 45212099)) else (if q < 45214709 then (q == 45214206) else (if q < 45279809 then (q == 45214709) else (q == 45279809)))) else (if q < 45436538 then (if q < 45384807 then (q == 45368854) else (q == 45384807)) else (if q < 45446143 then (q == 45436538) else (if q < 45536050 then (q == 45446143) else (q == 45536050))))))) else (if q < 46532750 then (if q < 46112844 then (if q < 45785215 then (if q < 45625980 then (if q < 45597315 then (q == 45545240) else (q == 45597315)) else (if q < 45647050 then (q == 45625980) else (if q < 45764511 then (q == 45647050) else (q == 45764511)))) else (if q < 45850601 then (if q < 45801481 then (q == 45785215) else (q == 45801481)) else (if q < 45878770 then (q == 45850601) else (if q < 45961741 then (q == 45878770) else (q == 45961741))))) else (if q < 46282942 then (if q < 46116389 then (if q < 46115746 then (q == 46112844) else (q == 46115746)) else (if q < 46184073 then (q == 46116389) else (if q < 46227389 then (q == 46184073) else (q == 46227389)))) else (if q < 46394585 then (if q < 46285552 then (q == 46282942) else (q == 46285552)) else (if q < 46397195 then (q == 46394585) else (if q < 46483630 then (q == 46397195) else (q == 46483630)))))) else (if q < 47061256 then (if q < 46863281 then (if q < 46549016 then (if q < 46548373 then (q == 46532750) else (q == 46548373)) else (if q < 46619024 then (q == 46549016) else (if q < 46727726 then (q == 46619024) else (q == 46727726)))) else (if q < 46894060 then (if q < 46865891 then (q == 46863281) else (q == 46865891)) else (if q < 46983967 then (q == 46894060) else (if q < 47033087 then (q == 46983967) else (q == 47033087))))) else (if q < 47295330 then (if q < 47119522 then (if q < 47111985 then (q == 47061256) else (q == 47111985)) else (if q < 47128134 then (q == 47119522) else (if q < 47231165 then (q == 47128134) else (q == 47231165)))) else (if q < 47366559 then (if q < 47295908 then (q == 47295330) else (if q < 47298518 then (q == 47295908) else (q == 47298518))) else (if q < 47560761 then (q == 47366559) else (if q < 47564306 then (q == 47560761) else (q == 47564306)))))))) else (if q < 50275287 then (if q < 49057834 then (if q < 48311198 then (if q < 47980667 then (if q < 47731502 then (if q < 47730859 then (q == 47641595) else (q == 47730859)) else (if q < 47752206 then (q == 47731502) else (if q < 47875669 then (q == 47752206) else (q == 47875669)))) else (if q < 48131910 then (if q < 48079835 then (q == 47980667) else (q == 48079835)) else (if q < 48308296 then (q == 48131910) else (if q < 48310299 then (q == 48308296) else (q == 48310299))))) else (if q < 48567439 then (if q < 48478394 then (if q < 48329140 then (q == 48311198) else (q == 48329140)) else (if q < 48481004 then (q == 48478394) else (if q < 48499741 then (q == 48481004) else (q == 48499741)))) else (if q < 48761767 then (if q < 48743247 then (q == 48567439) else (q == 48743247)) else (if q < 48761984 then (q == 48761767) else (if q < 48764594 then (q == 48761984) else (q == 48764594)))))) else (if q < 49579827 then (if q < 49323586 then (if q < 49262321 then (if q < 49095125 then (q == 49057834) else (q == 49095125)) else (if q < 49314974 then (q == 49262321) else (if q < 49322687 then (q == 49314974) else (q == 49322687)))) else (if q < 49492785 then (if q < 49490782 then (q == 49323586) else (q == 49490782)) else (if q < 49512129 then (q == 49492785) else (if q < 49527752 then (q == 49512129) else (q == 49527752))))) else (if q < 49947658 then (if q < 49777057 then (if q < 49733958 then (q == 49579827) else (q == 49733958)) else (if q < 49842660 then (q == 49777057) else (if q < 49944253 then (q == 49842660) else (q == 49944253)))) else (if q < 50166585 then (if q < 50070222 then (q == 49947658) else (if q < 50098901 then (q == 50070222) else (q == 50098901))) else (if q < 50209901 then (q == 50166585) else (if q < 50240320 then (q == 50209901) else (q == 50240320))))))) else (if q < 51595938 then (if q < 50960046 then (if q < 50656994 then (if q < 50505173 then (if q < 50327362 then (q == 50275287) else (q == 50327362)) else (if q < 50505751 then (q == 50505173) else (if q < 50524592 then (q == 50505751) else (q == 50524592)))) else (if q < 50845793 then (if q < 50710238 then (q == 50656994) else (q == 50710238)) else (if q < 50848403 then (q == 50845793) else (if q < 50957436 then (q == 50848403) else (q == 50957436))))) else (if q < 51349071 then (if q < 51252708 then (if q < 51181875 then (q == 50960046) else (q == 51181875)) else (if q < 51289678 then (q == 51252708) else (if q < 51290577 then (q == 51289678) else (q == 51290577)))) else (if q < 51457773 then (if q < 51406496 then (q == 51349071) else (q == 51406496)) else (if q < 51518139 then (q == 51457773) else (if q < 51546818 then (q == 51518139) else (q == 51546818)))))) else (if q < 52294353 then (if q < 51929410 then (if q < 51688237 then (if q < 51624107 then (q == 51595938) else (q == 51624107)) else (if q < 51839480 then (q == 51688237) else (if q < 51858181 then (q == 51839480) else (q == 51858181)))) else (if q < 52104911 then (if q < 52037213 then (q == 51929410) else (q == 52037213)) else (if q < 52154031 then (q == 52104911) else (if q < 52293710 then (q == 52154031) else (q == 52293710))))) else (if q < 53040346 then (if q < 52588982 then (if q < 52472164 then (q == 52294353) else (q == 52472164)) else (if q < 52700625 then (q == 52588982) else (if q < 52852446 then (q == 52700625) else (q == 52852446)))) else (if q < 53219699 then (if q < 53041245 then (q == 53040346) else (if q < 53043855 then (q == 53041245) else (q == 53043855))) else (if q < 53287397 then (q == 53219699) else (if q < 53306098 then (q == 53287397) else (q == 53306098))))))))) else (if q < 60298986 then (if q < 56578717 then (if q < 55133410 then (if q < 54222832 then (if q < 54034932 then (if q < 53485130 then (if q < 53373487 then (q == 53336517) else (q == 53373487)) else (if q < 53601948 then (q == 53485130) else (if q < 53825172 then (q == 53601948) else (q == 53825172)))) else (if q < 54053633 then (if q < 54052734 then (q == 54034932) else (q == 54052734)) else (if q < 54055636 then (q == 54053633) else (if q < 54121022 then (q == 54055636) else (q == 54121022))))) else (if q < 54555973 then (if q < 54385875 then (if q < 54383265 then (q == 54222832) else (q == 54383265)) else (if q < 54488263 then (q == 54385875) else (if q < 54507104 then (q == 54488263) else (q == 54507104)))) else (if q < 54784434 then (if q < 54667616 then (q == 54555973) else (q == 54667616)) else (if q < 54803171 then (q == 54784434) else (if q < 55068024 then (q == 54803171) else (q == 55068024)))))) else (if q < 55815559 then (if q < 55500651 then (if q < 55235798 then (if q < 55235220 then (q == 55133410) else (q == 55235220)) else (if q < 55273089 then (q == 55235798) else (if q < 55303508 then (q == 55273089) else (q == 55303508)))) else (if q < 55568361 then (if q < 55565751 then (q == 55500651) else (q == 55565751)) else (if q < 55568939 then (q == 55568361) else (if q < 55670749 then (q == 55568939) else (q == 55670749))))) else (if q < 56136543 then (if q < 55911922 then (if q < 55831182 then (q == 55815559) else (q == 55831182)) else (if q < 56019725 then (q == 55911922) else (if q < 56020624 then (q == 56019725) else (q == 56020624)))) else (if q < 56315896 then (if q < 56248186 then (q == 56136543) else (if q < 56251088 then (q == 56248186) else (q == 56251088))) else (if q < 56402331 then (q == 56315896) else (if q < 56418284 then (q == 56402331) else (q == 56418284))))))) else (if q < 58103534 then (if q < 57319029 then (if q < 57013668 then (if q < 56683137 then (if q < 56581327 then (q == 56578717) else (q == 56581327)) else (if q < 56751425 then (q == 56683137) else (if q < 56834958 then (q == 56751425) else (q == 56834958)))) else (if q < 57151833 then (if q < 57035015 then (q == 57013668) else (q == 57035015)) else (if q < 57202211 then (q == 57151833) else (if q < 57263476 then (q == 57202211) else (q == 57263476))))) else (if q < 57763813 then (if q < 57467642 then (if q < 57430672 then (q == 57319029) else (q == 57430672)) else (if q < 57584460 then (q == 57467642) else (if q < 57761203 then (q == 57584460) else (q == 57761203)))) else (if q < 57850248 then (if q < 57782550 then (q == 57763813) else (q == 57782550)) else (if q < 57899368 then (q == 57850248) else (if q < 58017444 then (q == 57899368) else (q == 58017444)))))) else (if q < 59286020 then (if q < 58766946 then (if q < 58331995 then (if q < 58215177 then (q == 58103534) else (q == 58215177)) else (if q < 58597783 then (q == 58331995) else (if q < 58650128 then (q == 58597783) else (q == 58650128)))) else (if q < 59115922 then (if q < 58785683 then (q == 58766946) else (q == 58785683)) else (if q < 59118824 then (q == 59115922) else (if q < 59230467 then (q == 59118824) else (q == 59230467))))) else (if q < 59798071 then (if q < 59397663 then (if q < 59347285 then (q == 59286020) else (q == 59347285)) else (if q < 59514481 then (q == 59397663) else (if q < 59551451 then (q == 59514481) else (q == 59551451)))) else (if q < 60131212 then (if q < 59866359 then (q == 59798071) else (if q < 60128602 then (q == 59866359) else (q == 60128602))) else (if q < 60233600 then (q == 60131212) else (if q < 60298408 then (q == 60233600) else (q == 60298408)))))))) else (if q < 66602416 then (if q < 62580295 then (if q < 61576519 then (if q < 60981135 then (if q < 60563839 then (if q < 60561229 then (q == 60298986) else (q == 60561229)) else (if q < 60733937 then (q == 60563839) else (if q < 60878747 then (q == 60733937) else (q == 60878747)))) else (if q < 61311374 then (if q < 61245988 then (q == 60981135) else (q == 61245988)) else (if q < 61314276 then (q == 61311374) else (if q < 61481472 then (q == 61314276) else (q == 61481472))))) else (if q < 61993523 then (if q < 61746325 then (if q < 61743715 then (q == 61576519) else (q == 61743715)) else (if q < 61765062 then (q == 61746325) else (if q < 61881880 then (q == 61765062) else (q == 61881880)))) else (if q < 62324054 then (if q < 62323155 then (q == 61993523) else (q == 62323155)) else (if q < 62326664 then (q == 62324054) else (if q < 62493860 then (q == 62326664) else (q == 62493860)))))) else (if q < 64861259 then (if q < 63848871 then (if q < 63329797 then (if q < 63212979 then (q == 62580295) else (q == 63212979)) else (if q < 63505641 then (q == 63329797) else (if q < 63771072 then (q == 63505641) else (q == 63771072)))) else (if q < 64077332 then (if q < 63960514 then (q == 63848871) else (q == 63960514)) else (if q < 64406964 then (q == 64077332) else (if q < 64518607 then (q == 64406964) else (q == 64518607))))) else (if q < 65701093 then (if q < 65296788 then (if q < 64953558 then (q == 64861259) else (q == 64953558)) else (if q < 65419352 then (q == 65296788) else (if q < 65589450 then (q == 65419352) else (q == 65589450)))) else (if q < 66306566 then (if q < 65854881 then (q == 65701093) else (if q < 66044323 then (q == 65854881) else (q == 66044323))) else (if q < 66309176 then (q == 66306566) else (if q < 66601838 then (q == 66309176) else (q == 66601838))))))) else (if q < 70764281 then (if q < 68568829 then (if q < 67614804 then (if q < 67037367 then (if q < 66867269 then (q == 66602416) else (q == 66867269)) else (if q < 67056711 then (q == 67037367) else (if q < 67386343 then (q == 67056711) else (q == 67386343)))) else (if q < 68049755 then (if q < 67784902 then (q == 67614804) else (q == 67784902)) else (if q < 68068492 then (q == 68049755) else (if q < 68501119 then (q == 68068492) else (q == 68501119))))) else (if q < 69683605 then (if q < 68834260 then (if q < 68797290 then (q == 68568829) else (q == 68797290)) else (if q < 69516409 then (q == 68834260) else (if q < 69581795 then (q == 69516409) else (q == 69581795)))) else (if q < 70152301 then (if q < 70016746 then (q == 69683605) else (q == 70016746)) else (if q < 70263944 then (q == 70152301) else (if q < 70584928 then (q == 70263944) else (q == 70584928)))))) else (if q < 73564307 then (if q < 72347753 then (if q < 71597316 then (if q < 71164689 then (q == 70764281) else (q == 71164689)) else (if q < 71600218 then (q == 71597316) else (if q < 71767414 then (q == 71600218) else (q == 71767414)))) else (if q < 72779802 then (if q < 72612606 then (q == 72347753) else (q == 72612606)) else (if q < 73131680 then (q == 72779802) else (if q < 73360141 then (q == 73131680) else (q == 73360141))))) else (if q < 76330265 then (if q < 74579597 then (if q < 74246456 then (q == 73564307) else (q == 74246456)) else (if q < 74746793 then (q == 74579597) else (if q < 75327132 then (q == 74746793) else (q == 75327132)))) else (if q < 79867737 then (if q < 77342653 then (q == 76330265) else (if q < 79309644 then (q == 77342653) else (q == 79309644))) else (if q < 81050223 then (q == 79867737) else (if q < 85613074 then (q == 81050223) else (q == 85613074)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 243357760 32617290 hit4) (upCost.drop 0) 4 71046433 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 33) 3 85613074 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 33) 2 63223785 22389289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 32) 3 85613074 0 = false := by
  change scan (hit4) (22389289 :: downCost.drop 33) 3 85613074 0 = false
  exact scan_reassemble (hit4) 22389289 (downCost.drop 33) 3 85613074 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 32) 2 63245704 22367370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 31) 3 85613074 0 = false := by
  change scan (hit4) (22367370 :: downCost.drop 32) 3 85613074 0 = false
  exact scan_reassemble (hit4) 22367370 (downCost.drop 32) 3 85613074 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 31) 2 63258148 22354926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 30) 3 85613074 0 = false := by
  change scan (hit4) (22354926 :: downCost.drop 31) 3 85613074 0 = false
  exact scan_reassemble (hit4) 22354926 (downCost.drop 31) 3 85613074 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 30) 2 63302114 22310960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 29) 3 85613074 0 = false := by
  change scan (hit4) (22310960 :: downCost.drop 30) 3 85613074 0 = false
  exact scan_reassemble (hit4) 22310960 (downCost.drop 30) 3 85613074 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 29) 2 63337565 22275509 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 28) 3 85613074 0 = false := by
  change scan (hit4) (22275509 :: downCost.drop 29) 3 85613074 0 = false
  exact scan_reassemble (hit4) 22275509 (downCost.drop 29) 3 85613074 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 28) 2 63401248 22211826 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 27) 3 85613074 0 = false := by
  change scan (hit4) (22211826 :: downCost.drop 28) 3 85613074 0 = false
  exact scan_reassemble (hit4) 22211826 (downCost.drop 28) 3 85613074 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 27) 2 63508694 22104380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 26) 3 85613074 0 = false := by
  change scan (hit4) (22104380 :: downCost.drop 27) 3 85613074 0 = false
  exact scan_reassemble (hit4) 22104380 (downCost.drop 27) 3 85613074 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 26) 2 63573407 22039667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 25) 3 85613074 0 = false := by
  change scan (hit4) (22039667 :: downCost.drop 26) 3 85613074 0 = false
  exact scan_reassemble (hit4) 22039667 (downCost.drop 26) 3 85613074 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 25) 2 63608784 22004290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 24) 3 85613074 0 = false := by
  change scan (hit4) (22004290 :: downCost.drop 25) 3 85613074 0 = false
  exact scan_reassemble (hit4) 22004290 (downCost.drop 25) 3 85613074 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 24) 2 63685987 21927087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 23) 3 85613074 0 = false := by
  change scan (hit4) (21927087 :: downCost.drop 24) 3 85613074 0 = false
  exact scan_reassemble (hit4) 21927087 (downCost.drop 24) 3 85613074 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 23) 2 63727981 21885093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 22) 3 85613074 0 = false := by
  change scan (hit4) (21885093 :: downCost.drop 23) 3 85613074 0 = false
  exact scan_reassemble (hit4) 21885093 (downCost.drop 23) 3 85613074 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 22) 2 63819186 21793888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 21) 3 85613074 0 = false := by
  change scan (hit4) (21793888 :: downCost.drop 22) 3 85613074 0 = false
  exact scan_reassemble (hit4) 21793888 (downCost.drop 22) 3 85613074 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 21) 2 64223758 21389316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 20) 3 85613074 0 = false := by
  change scan (hit4) (21389316 :: downCost.drop 21) 3 85613074 0 = false
  exact scan_reassemble (hit4) 21389316 (downCost.drop 21) 3 85613074 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 20) 2 64366905 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 19) 3 85613074 0 = false := by
  change scan (hit4) (21246169 :: downCost.drop 20) 3 85613074 0 = false
  exact scan_reassemble (hit4) 21246169 (downCost.drop 20) 3 85613074 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 19) 2 64607636 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 18) 3 85613074 0 = false := by
  change scan (hit4) (21005438 :: downCost.drop 19) 3 85613074 0 = false
  exact scan_reassemble (hit4) 21005438 (downCost.drop 19) 3 85613074 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 18) 2 64695243 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 17) 3 85613074 0 = false := by
  change scan (hit4) (20917831 :: downCost.drop 18) 3 85613074 0 = false
  exact scan_reassemble (hit4) 20917831 (downCost.drop 18) 3 85613074 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 17) 2 65193507 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 16) 3 85613074 0 = false := by
  change scan (hit4) (20419567 :: downCost.drop 17) 3 85613074 0 = false
  exact scan_reassemble (hit4) 20419567 (downCost.drop 17) 3 85613074 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 16) 2 65306012 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 15) 3 85613074 0 = false := by
  change scan (hit4) (20307062 :: downCost.drop 16) 3 85613074 0 = false
  exact scan_reassemble (hit4) 20307062 (downCost.drop 16) 3 85613074 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 15) 2 65671377 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 14) 3 85613074 0 = false := by
  change scan (hit4) (19941697 :: downCost.drop 15) 3 85613074 0 = false
  exact scan_reassemble (hit4) 19941697 (downCost.drop 15) 3 85613074 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 14) 2 66081121 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 13) 3 85613074 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 3 85613074 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 3 85613074 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 14) 2 66380640 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 14) 1 46848687 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 13) 2 66380640 19232434 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 66380640 19232434 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 66380640 19232434
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 12) 3 85613074 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 3 85613074 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 3 85613074 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 14) 2 66872093 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 14) 1 47340140 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 13) 2 66872093 18740981 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 66872093 18740981 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 66872093 18740981
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 13) 1 47639659 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 12) 2 66872093 18740981 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 66872093 18740981 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 66872093 18740981
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 11) 3 85613074 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 3 85613074 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 3 85613074 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 14) 2 67417429 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 14) 1 47885476 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 13) 2 67417429 18195645 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 67417429 18195645 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 67417429 18195645
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 13) 1 48184995 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 12) 2 67417429 18195645 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 67417429 18195645 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 67417429 18195645
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 12) 1 48676448 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 11) 2 67417429 18195645 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 67417429 18195645 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 67417429 18195645
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 10) 3 85613074 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 3 85613074 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 3 85613074 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 14) 2 67611835 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 14) 1 48079882 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 13) 2 67611835 18001239 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 67611835 18001239 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 67611835 18001239
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 13) 1 48379401 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 12) 2 67611835 18001239 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 67611835 18001239 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 67611835 18001239
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 12) 1 48870854 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 11) 2 67611835 18001239 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 67611835 18001239 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 67611835 18001239
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 11) 1 49416190 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 10) 2 67611835 18001239 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 67611835 18001239 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 67611835 18001239
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 9) 3 85613074 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 3 85613074 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 3 85613074 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 14) 2 68685086 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 14) 1 49153133 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 13) 2 68685086 16927988 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 68685086 16927988 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 68685086 16927988
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 13) 1 49452652 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 12) 2 68685086 16927988 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 68685086 16927988 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 68685086 16927988
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 12) 1 49944105 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 11) 2 68685086 16927988 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 68685086 16927988 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 68685086 16927988
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 11) 1 50489441 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 10) 2 68685086 16927988 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 68685086 16927988 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 68685086 16927988
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 10) 1 50683847 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 9) 2 68685086 16927988 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 68685086 16927988 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 68685086 16927988
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 8) 3 85613074 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 3 85613074 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 3 85613074 0
    (by decide) (by decide) down4Chunk68 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 14) 2 68921022 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 14) 1 49389069 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 13) 2 68921022 16692052 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 68921022 16692052 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 68921022 16692052
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 13) 1 49688588 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 12) 2 68921022 16692052 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 68921022 16692052 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 68921022 16692052
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 12) 1 50180041 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 11) 2 68921022 16692052 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 68921022 16692052 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 68921022 16692052
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 11) 1 50725377 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 10) 2 68921022 16692052 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 68921022 16692052 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 68921022 16692052
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 10) 1 50919783 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 9) 2 68921022 16692052 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 68921022 16692052 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 68921022 16692052
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 9) 1 51993034 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 8) 2 68921022 16692052 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 68921022 16692052 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 68921022 16692052
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 7) 3 85613074 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 3 85613074 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 3 85613074 0
    (by decide) (by decide) down4Chunk80 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 14) 2 69415399 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 14) 1 49883446 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 13) 2 69415399 16197675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 69415399 16197675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 69415399 16197675
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 13) 1 50182965 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 12) 2 69415399 16197675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 69415399 16197675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 69415399 16197675
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 12) 1 50674418 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 11) 2 69415399 16197675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 69415399 16197675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 69415399 16197675
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 11) 1 51219754 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 10) 2 69415399 16197675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 69415399 16197675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 69415399 16197675
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 10) 1 51414160 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 9) 2 69415399 16197675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 69415399 16197675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 69415399 16197675
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 9) 1 52487411 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 8) 2 69415399 16197675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 69415399 16197675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 69415399 16197675
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 8) 1 52723347 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 7) 2 69415399 16197675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 69415399 16197675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 69415399 16197675
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 6) 3 85613074 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 3 85613074 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 3 85613074 0
    (by decide) (by decide) down4Chunk94 down4Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 14) 2 69674152 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 14) 1 50142199 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 13) 2 69674152 15938922 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 69674152 15938922 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 69674152 15938922
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 13) 1 50441718 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 12) 2 69674152 15938922 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 69674152 15938922 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 69674152 15938922
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 12) 1 50933171 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 11) 2 69674152 15938922 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 69674152 15938922 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 69674152 15938922
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 11) 1 51478507 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 10) 2 69674152 15938922 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 69674152 15938922 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 69674152 15938922
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 10) 1 51672913 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 9) 2 69674152 15938922 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 69674152 15938922 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 69674152 15938922
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan (hit4) (downCost.drop 9) 1 52746164 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan (hit4) (downCost.drop 8) 2 69674152 15938922 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 69674152 15938922 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 69674152 15938922
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan (hit4) (downCost.drop 8) 1 52982100 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan (hit4) (downCost.drop 7) 2 69674152 15938922 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 69674152 15938922 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 69674152 15938922
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan (hit4) (downCost.drop 7) 1 53476477 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan (hit4) (downCost.drop 6) 2 69674152 15938922 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 69674152 15938922 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 69674152 15938922
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk128 : scan (hit4) (downCost.drop 5) 3 85613074 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 3 85613074 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 3 85613074 0
    (by decide) (by decide) down4Chunk110 down4Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk129 : scan (hit4) (downCost.drop 14) 2 71398653 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk130 : scan (hit4) (downCost.drop 14) 1 51866700 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk131 : scan (hit4) (downCost.drop 13) 2 71398653 14214421 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 71398653 14214421 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 71398653 14214421
    (by decide) (by decide) down4Chunk129 down4Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk132 : scan (hit4) (downCost.drop 13) 1 52166219 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk133 : scan (hit4) (downCost.drop 12) 2 71398653 14214421 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 71398653 14214421 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 71398653 14214421
    (by decide) (by decide) down4Chunk131 down4Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk134 : scan (hit4) (downCost.drop 12) 1 52657672 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk135 : scan (hit4) (downCost.drop 11) 2 71398653 14214421 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 71398653 14214421 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 71398653 14214421
    (by decide) (by decide) down4Chunk133 down4Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk136 : scan (hit4) (downCost.drop 11) 1 53203008 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk137 : scan (hit4) (downCost.drop 10) 2 71398653 14214421 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 71398653 14214421 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 71398653 14214421
    (by decide) (by decide) down4Chunk135 down4Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk138 : scan (hit4) (downCost.drop 10) 1 53397414 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk139 : scan (hit4) (downCost.drop 9) 2 71398653 14214421 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 71398653 14214421 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 71398653 14214421
    (by decide) (by decide) down4Chunk137 down4Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk140 : scan (hit4) (downCost.drop 9) 1 54470665 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk141 : scan (hit4) (downCost.drop 8) 2 71398653 14214421 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 71398653 14214421 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 71398653 14214421
    (by decide) (by decide) down4Chunk139 down4Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk142 : scan (hit4) (downCost.drop 8) 1 54706601 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk143 : scan (hit4) (downCost.drop 7) 2 71398653 14214421 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 71398653 14214421 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 71398653 14214421
    (by decide) (by decide) down4Chunk141 down4Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk144 : scan (hit4) (downCost.drop 7) 1 55200978 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk145 : scan (hit4) (downCost.drop 6) 2 71398653 14214421 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 71398653 14214421 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 71398653 14214421
    (by decide) (by decide) down4Chunk143 down4Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk146 : scan (hit4) (downCost.drop 6) 1 55459731 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk147 : scan (hit4) (downCost.drop 5) 2 71398653 14214421 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 71398653 14214421 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 71398653 14214421
    (by decide) (by decide) down4Chunk145 down4Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk148 : scan (hit4) (downCost.drop 4) 3 85613074 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 3 85613074 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 3 85613074 0
    (by decide) (by decide) down4Chunk128 down4Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk149 : scan (hit4) (downCost.drop 14) 2 73443878 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk150 : scan (hit4) (downCost.drop 14) 1 53911925 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk151 : scan (hit4) (downCost.drop 13) 2 73443878 12169196 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 73443878 12169196 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 73443878 12169196
    (by decide) (by decide) down4Chunk149 down4Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk152 : scan (hit4) (downCost.drop 13) 1 54211444 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk153 : scan (hit4) (downCost.drop 12) 2 73443878 12169196 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 73443878 12169196 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 73443878 12169196
    (by decide) (by decide) down4Chunk151 down4Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk154 : scan (hit4) (downCost.drop 12) 1 54702897 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk155 : scan (hit4) (downCost.drop 11) 2 73443878 12169196 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 73443878 12169196 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 73443878 12169196
    (by decide) (by decide) down4Chunk153 down4Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk156 : scan (hit4) (downCost.drop 11) 1 55248233 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk157 : scan (hit4) (downCost.drop 10) 2 73443878 12169196 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 73443878 12169196 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 73443878 12169196
    (by decide) (by decide) down4Chunk155 down4Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk158 : scan (hit4) (downCost.drop 10) 1 55442639 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk159 : scan (hit4) (downCost.drop 9) 2 73443878 12169196 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 73443878 12169196 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 73443878 12169196
    (by decide) (by decide) down4Chunk157 down4Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk160 : scan (hit4) (downCost.drop 9) 1 56515890 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk161 : scan (hit4) (downCost.drop 8) 2 73443878 12169196 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 73443878 12169196 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 73443878 12169196
    (by decide) (by decide) down4Chunk159 down4Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk162 : scan (hit4) (downCost.drop 8) 1 56751826 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk163 : scan (hit4) (downCost.drop 7) 2 73443878 12169196 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 73443878 12169196 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 73443878 12169196
    (by decide) (by decide) down4Chunk161 down4Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk164 : scan (hit4) (downCost.drop 7) 1 57246203 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk165 : scan (hit4) (downCost.drop 6) 2 73443878 12169196 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 73443878 12169196 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 73443878 12169196
    (by decide) (by decide) down4Chunk163 down4Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk166 : scan (hit4) (downCost.drop 6) 1 57504956 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk167 : scan (hit4) (downCost.drop 5) 2 73443878 12169196 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 73443878 12169196 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 73443878 12169196
    (by decide) (by decide) down4Chunk165 down4Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk168 : scan (hit4) (downCost.drop 5) 1 59229457 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk169 : scan (hit4) (downCost.drop 4) 2 73443878 12169196 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 2 73443878 12169196 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 2 73443878 12169196
    (by decide) (by decide) down4Chunk167 down4Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk170 : scan (hit4) (downCost.drop 3) 3 85613074 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 4) 3 85613074 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 4) 3 85613074 0
    (by decide) (by decide) down4Chunk148 down4Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk171 : scan (hit4) (downCost.drop 14) 2 74203313 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk172 : scan (hit4) (downCost.drop 14) 1 54671360 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk173 : scan (hit4) (downCost.drop 13) 2 74203313 11409761 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 74203313 11409761 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 74203313 11409761
    (by decide) (by decide) down4Chunk171 down4Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk174 : scan (hit4) (downCost.drop 13) 1 54970879 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk175 : scan (hit4) (downCost.drop 12) 2 74203313 11409761 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 74203313 11409761 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 74203313 11409761
    (by decide) (by decide) down4Chunk173 down4Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk176 : scan (hit4) (downCost.drop 12) 1 55462332 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk177 : scan (hit4) (downCost.drop 11) 2 74203313 11409761 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 74203313 11409761 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 74203313 11409761
    (by decide) (by decide) down4Chunk175 down4Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk178 : scan (hit4) (downCost.drop 11) 1 56007668 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk179 : scan (hit4) (downCost.drop 10) 2 74203313 11409761 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 74203313 11409761 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 74203313 11409761
    (by decide) (by decide) down4Chunk177 down4Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk180 : scan (hit4) (downCost.drop 10) 1 56202074 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk181 : scan (hit4) (downCost.drop 9) 2 74203313 11409761 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 74203313 11409761 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 74203313 11409761
    (by decide) (by decide) down4Chunk179 down4Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk182 : scan (hit4) (downCost.drop 9) 1 57275325 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk183 : scan (hit4) (downCost.drop 8) 2 74203313 11409761 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 74203313 11409761 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 74203313 11409761
    (by decide) (by decide) down4Chunk181 down4Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk184 : scan (hit4) (downCost.drop 8) 1 57511261 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk185 : scan (hit4) (downCost.drop 7) 2 74203313 11409761 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 74203313 11409761 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 74203313 11409761
    (by decide) (by decide) down4Chunk183 down4Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk186 : scan (hit4) (downCost.drop 7) 1 58005638 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk187 : scan (hit4) (downCost.drop 6) 2 74203313 11409761 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 74203313 11409761 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 74203313 11409761
    (by decide) (by decide) down4Chunk185 down4Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk188 : scan (hit4) (downCost.drop 6) 1 58264391 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk189 : scan (hit4) (downCost.drop 5) 2 74203313 11409761 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 74203313 11409761 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 74203313 11409761
    (by decide) (by decide) down4Chunk187 down4Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk190 : scan (hit4) (downCost.drop 5) 1 59988892 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk191 : scan (hit4) (downCost.drop 4) 2 74203313 11409761 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 2 74203313 11409761 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 2 74203313 11409761
    (by decide) (by decide) down4Chunk189 down4Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk192 : scan (hit4) (downCost.drop 4) 1 62034117 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk193 : scan (hit4) (downCost.drop 3) 2 74203313 11409761 = false := by
  change scan (hit4) (12169196 :: downCost.drop 4) 2 74203313 11409761 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 4) 2 74203313 11409761
    (by decide) (by decide) down4Chunk191 down4Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk194 : scan (hit4) (downCost.drop 2) 3 85613074 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 3) 3 85613074 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 3) 3 85613074 0
    (by decide) (by decide) down4Chunk170 down4Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk195 : scan (hit4) (downCost.drop 14) 2 74598399 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk196 : scan (hit4) (downCost.drop 14) 1 55066446 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk197 : scan (hit4) (downCost.drop 13) 2 74598399 11014675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 74598399 11014675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 74598399 11014675
    (by decide) (by decide) down4Chunk195 down4Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk198 : scan (hit4) (downCost.drop 13) 1 55365965 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk199 : scan (hit4) (downCost.drop 12) 2 74598399 11014675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 74598399 11014675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 74598399 11014675
    (by decide) (by decide) down4Chunk197 down4Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk200 : scan (hit4) (downCost.drop 12) 1 55857418 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk201 : scan (hit4) (downCost.drop 11) 2 74598399 11014675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 74598399 11014675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 74598399 11014675
    (by decide) (by decide) down4Chunk199 down4Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk202 : scan (hit4) (downCost.drop 11) 1 56402754 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk203 : scan (hit4) (downCost.drop 10) 2 74598399 11014675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 74598399 11014675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 74598399 11014675
    (by decide) (by decide) down4Chunk201 down4Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk204 : scan (hit4) (downCost.drop 10) 1 56597160 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk205 : scan (hit4) (downCost.drop 9) 2 74598399 11014675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 74598399 11014675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 74598399 11014675
    (by decide) (by decide) down4Chunk203 down4Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk206 : scan (hit4) (downCost.drop 9) 1 57670411 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk207 : scan (hit4) (downCost.drop 8) 2 74598399 11014675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 74598399 11014675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 74598399 11014675
    (by decide) (by decide) down4Chunk205 down4Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk208 : scan (hit4) (downCost.drop 8) 1 57906347 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk209 : scan (hit4) (downCost.drop 7) 2 74598399 11014675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 74598399 11014675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 74598399 11014675
    (by decide) (by decide) down4Chunk207 down4Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk210 : scan (hit4) (downCost.drop 7) 1 58400724 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk211 : scan (hit4) (downCost.drop 6) 2 74598399 11014675 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 74598399 11014675 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 74598399 11014675
    (by decide) (by decide) down4Chunk209 down4Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk212 : scan (hit4) (downCost.drop 6) 1 58659477 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk213 : scan (hit4) (downCost.drop 5) 2 74598399 11014675 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 74598399 11014675 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 74598399 11014675
    (by decide) (by decide) down4Chunk211 down4Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk214 : scan (hit4) (downCost.drop 5) 1 60383978 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk215 : scan (hit4) (downCost.drop 4) 2 74598399 11014675 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 2 74598399 11014675 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 2 74598399 11014675
    (by decide) (by decide) down4Chunk213 down4Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk216 : scan (hit4) (downCost.drop 4) 1 62429203 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk217 : scan (hit4) (downCost.drop 3) 2 74598399 11014675 = false := by
  change scan (hit4) (12169196 :: downCost.drop 4) 2 74598399 11014675 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 4) 2 74598399 11014675
    (by decide) (by decide) down4Chunk215 down4Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk218 : scan (hit4) (downCost.drop 3) 1 63188638 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk219 : scan (hit4) (downCost.drop 2) 2 74598399 11014675 = false := by
  change scan (hit4) (11409761 :: downCost.drop 3) 2 74598399 11014675 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 3) 2 74598399 11014675
    (by decide) (by decide) down4Chunk217 down4Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk220 : scan (hit4) (downCost.drop 1) 3 85613074 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 2) 3 85613074 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 2) 3 85613074 0
    (by decide) (by decide) down4Chunk194 down4Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk221 : scan (hit4) (downCost.drop 14) 2 75420220 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk222 : scan (hit4) (downCost.drop 14) 1 55888267 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk223 : scan (hit4) (downCost.drop 13) 2 75420220 10192854 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 75420220 10192854 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 75420220 10192854
    (by decide) (by decide) down4Chunk221 down4Chunk222

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk224 : scan (hit4) (downCost.drop 13) 1 56187786 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk225 : scan (hit4) (downCost.drop 12) 2 75420220 10192854 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 75420220 10192854 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 75420220 10192854
    (by decide) (by decide) down4Chunk223 down4Chunk224

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk226 : scan (hit4) (downCost.drop 12) 1 56679239 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk227 : scan (hit4) (downCost.drop 11) 2 75420220 10192854 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 75420220 10192854 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 75420220 10192854
    (by decide) (by decide) down4Chunk225 down4Chunk226

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk228 : scan (hit4) (downCost.drop 11) 1 57224575 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk229 : scan (hit4) (downCost.drop 10) 2 75420220 10192854 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 75420220 10192854 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 75420220 10192854
    (by decide) (by decide) down4Chunk227 down4Chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk230 : scan (hit4) (downCost.drop 10) 1 57418981 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk231 : scan (hit4) (downCost.drop 9) 2 75420220 10192854 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 75420220 10192854 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 75420220 10192854
    (by decide) (by decide) down4Chunk229 down4Chunk230

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk232 : scan (hit4) (downCost.drop 9) 1 58492232 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk233 : scan (hit4) (downCost.drop 8) 2 75420220 10192854 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 75420220 10192854 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 75420220 10192854
    (by decide) (by decide) down4Chunk231 down4Chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk234 : scan (hit4) (downCost.drop 8) 1 58728168 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk235 : scan (hit4) (downCost.drop 7) 2 75420220 10192854 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 75420220 10192854 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 75420220 10192854
    (by decide) (by decide) down4Chunk233 down4Chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk236 : scan (hit4) (downCost.drop 7) 1 59222545 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk237 : scan (hit4) (downCost.drop 6) 2 75420220 10192854 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 75420220 10192854 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 75420220 10192854
    (by decide) (by decide) down4Chunk235 down4Chunk236

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk238 : scan (hit4) (downCost.drop 6) 1 59481298 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk239 : scan (hit4) (downCost.drop 5) 2 75420220 10192854 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 75420220 10192854 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 75420220 10192854
    (by decide) (by decide) down4Chunk237 down4Chunk238

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk240 : scan (hit4) (downCost.drop 5) 1 61205799 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk241 : scan (hit4) (downCost.drop 4) 2 75420220 10192854 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 2 75420220 10192854 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 2 75420220 10192854
    (by decide) (by decide) down4Chunk239 down4Chunk240

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk242 : scan (hit4) (downCost.drop 4) 1 63251024 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk243 : scan (hit4) (downCost.drop 3) 2 75420220 10192854 = false := by
  change scan (hit4) (12169196 :: downCost.drop 4) 2 75420220 10192854 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 4) 2 75420220 10192854
    (by decide) (by decide) down4Chunk241 down4Chunk242

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk244 : scan (hit4) (downCost.drop 3) 1 64010459 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk245 : scan (hit4) (downCost.drop 2) 2 75420220 10192854 = false := by
  change scan (hit4) (11409761 :: downCost.drop 3) 2 75420220 10192854 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 3) 2 75420220 10192854
    (by decide) (by decide) down4Chunk243 down4Chunk244

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk246 : scan (hit4) (downCost.drop 2) 1 64405545 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk247 : scan (hit4) (downCost.drop 1) 2 75420220 10192854 = false := by
  change scan (hit4) (11014675 :: downCost.drop 2) 2 75420220 10192854 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 2) 2 75420220 10192854
    (by decide) (by decide) down4Chunk245 down4Chunk246

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 85613074 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 1) 3 85613074 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 1) 3 85613074 0
    (by decide) (by decide) down4Chunk220 down4Chunk247

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 243357760 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 243357760 103663723 3 4 32617290 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([10192854,11014675,11409761] : List ℕ).toFinset downCost.toFinset 3 11409761 32617290
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2057329,3505246,4252781,8235293] : List ℕ).toFinset upCost.toFinset 4 8235293 18050649
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up4
  · simpa only [List.drop_zero] using down4
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1.H4 := SparseExchangePoints.answer
