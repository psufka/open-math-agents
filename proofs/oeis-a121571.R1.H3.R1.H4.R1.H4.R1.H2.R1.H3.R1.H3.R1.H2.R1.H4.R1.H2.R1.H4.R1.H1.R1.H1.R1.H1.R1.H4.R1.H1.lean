import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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



private def downCost : List ℕ := [8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 248134985+98886498 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 28244813 then (if q < 23070625 then (if q < 21067007 then (if q < 19958844 then (if q < 19520454 then (if q < 19250674 then (if q < 19189923 then (if q < 19088113 then (if q < 19087470 then (q == 19071321) else (q == 19087470)) else (if q < 19094491 then (q == 19088113) else (if q < 19168210 then (q == 19094491) else (q == 19168210)))) else (if q < 19199113 then (if q < 19190501 then (q == 19189923) else (q == 19190501)) else (if q < 19211309 then (q == 19199113) else (if q < 19227792 then (q == 19211309) else (q == 19227792))))) else (if q < 19307691 then (if q < 19276912 then (if q < 19258211 then (q == 19250674) else (q == 19258211)) else (if q < 19279853 then (q == 19276912) else (if q < 19305081 then (q == 19279853) else (q == 19305081)))) else (if q < 19387153 then (if q < 19369211 then (q == 19307691) else (q == 19369211)) else (if q < 19450652 then (q == 19387153) else (if q < 19455354 then (q == 19450652) else (q == 19455354)))))) else (if q < 19652584 then (if q < 19609485 then (if q < 19523642 then (if q < 19523064 then (q == 19520454) else (q == 19523064)) else (if q < 19600353 then (q == 19523642) else (if q < 19600931 then (q == 19600353) else (q == 19600931)))) else (if q < 19612994 then (if q < 19610384 then (q == 19609485) else (q == 19610384)) else (if q < 19625452 then (q == 19612994) else (if q < 19651082 then (q == 19625452) else (q == 19651082))))) else (if q < 19785885 then (if q < 19730383 then (if q < 19718187 then (q == 19652584) else (q == 19718187)) else (if q < 19770262 then (q == 19730383) else (if q < 19780190 then (q == 19770262) else (q == 19780190)))) else (if q < 19842026 then (if q < 19835005 then (q == 19785885) else (q == 19835005)) else (if q < 19865784 then (q == 19842026) else (if q < 19866625 then (q == 19865784) else (q == 19866625))))))) else (if q < 20533420 then (if q < 20205791 then (if q < 20083709 then (if q < 19975327 then (if q < 19974428 then (q == 19958844) else (q == 19974428)) else (if q < 20035882 then (q == 19975327) else (if q < 20055226 then (q == 20035882) else (q == 20055226)))) else (if q < 20091246 then (if q < 20086611 then (q == 20083709) else (q == 20086611)) else (if q < 20153138 then (q == 20091246) else (if q < 20202889 then (q == 20153138) else (q == 20202889))))) else (if q < 20372987 then (if q < 20269956 then (if q < 20253807 then (q == 20205791) else (q == 20253807)) else (if q < 20270599 then (q == 20269956) else (if q < 20288476 then (q == 20270599) else (q == 20288476)))) else (if q < 20384858 then (if q < 20381599 then (q == 20372987) else (q == 20381599)) else (if q < 20400119 then (q == 20384858) else (if q < 20499309 then (q == 20400119) else (q == 20499309)))))) else (if q < 20783417 then (if q < 20706128 then (if q < 20613319 then (if q < 20536030 then (q == 20533420) else (q == 20536030)) else (if q < 20616127 then (q == 20613319) else (if q < 20637840 then (q == 20616127) else (q == 20637840)))) else (if q < 20723930 then (if q < 20721320 then (q == 20706128) else (q == 20721320)) else (if q < 20724829 then (q == 20723930) else (if q < 20742771 then (q == 20724829) else (q == 20742771))))) else (if q < 20968371 then (if q < 20834146 then (if q < 20791971 then (q == 20783417) else (q == 20791971)) else (if q < 20835070 then (q == 20834146) else (if q < 20900673 then (q == 20835070) else (q == 20900673)))) else (if q < 21048270 then (if q < 20989718 then (q == 20968371) else (if q < 21017491 then (q == 20989718) else (q == 21017491))) else (if q < 21054461 then (q == 21048270) else (if q < 21057402 then (q == 21054461) else (q == 21057402)))))))) else (if q < 22050700 then (if q < 21539163 then (if q < 21273732 then (if q < 21166104 then (if q < 21106536 then (if q < 21098999 then (q == 21067007) else (q == 21098999)) else (if q < 21135201 then (q == 21106536) else (if q < 21156914 then (q == 21135201) else (q == 21156914)))) else (if q < 21218179 then (if q < 21178300 then (q == 21166104) else (q == 21178300)) else (if q < 21246844 then (q == 21218179) else (if q < 21266195 then (q == 21246844) else (q == 21266195))))) else (if q < 21417643 then (if q < 21300864 then (if q < 21282922 then (q == 21273732) else (q == 21282922)) else (if q < 21363662 then (q == 21300864) else (if q < 21385375 then (q == 21363662) else (q == 21385375)))) else (if q < 21470962 then (if q < 21422345 then (q == 21417643) else (q == 21422345)) else (if q < 21471465 then (q == 21470962) else (if q < 21499634 then (q == 21471465) else (q == 21499634)))))) else (if q < 21737253 then (if q < 21715906 then (if q < 21582605 then (if q < 21567344 then (q == 21539163) else (q == 21567344)) else (if q < 21618073 then (q == 21582605) else (if q < 21693294 then (q == 21618073) else (q == 21693294)))) else (if q < 21733708 then (if q < 21718516 then (q == 21715906) else (q == 21718516)) else (if q < 21736393 then (q == 21733708) else (if q < 21736610 then (q == 21736393) else (q == 21736610))))) else (if q < 21846534 then (if q < 21801996 then (if q < 21795805 then (q == 21737253) else (q == 21795805)) else (if q < 21804937 then (q == 21801996) else (if q < 21832775 then (q == 21804937) else (q == 21832775)))) else (if q < 21906416 then (if q < 21854071 then (q == 21846534) else (if q < 21903806 then (q == 21854071) else (q == 21903806))) else (if q < 21925835 then (q == 21906416) else (if q < 21975736 then (q == 21925835) else (q == 21975736))))))) else (if q < 22604831 then (if q < 22286698 then (if q < 22169880 then (if q < 22066849 then (if q < 22058237 then (q == 22050700) else (q == 22058237)) else (if q < 22147589 then (q == 22066849) else (if q < 22169237 then (q == 22147589) else (q == 22169237)))) else (if q < 22190688 then (if q < 22188078 then (q == 22169880) else (q == 22188078)) else (if q < 22236947 then (q == 22190688) else (if q < 22239888 then (q == 22236947) else (q == 22239888))))) else (if q < 22484145 then (if q < 22465408 then (if q < 22348590 then (q == 22286698) else (q == 22348590)) else (if q < 22483350 then (q == 22465408) else (if q < 22483928 then (q == 22483350) else (q == 22483928)))) else (if q < 22514924 then (if q < 22486755 then (q == 22484145) else (q == 22486755)) else (if q < 22580310 then (q == 22514924) else (if q < 22583118 then (q == 22580310) else (q == 22583118)))))) else (if q < 22814384 then (if q < 22721649 then (if q < 22655440 then (if q < 22653951 then (q == 22604831) else (q == 22653951)) else (if q < 22682120 then (q == 22655440) else (if q < 22705682 then (q == 22682120) else (q == 22705682)))) else (if q < 22740386 then (if q < 22732849 then (q == 22721649) else (q == 22732849)) else (if q < 22748781 then (q == 22740386) else (if q < 22748998 then (q == 22748781) else (q == 22748998))))) else (if q < 22919382 then (if q < 22916194 then (if q < 22875780 then (q == 22814384) else (q == 22875780)) else (if q < 22916772 then (q == 22916194) else (if q < 22918879 then (q == 22916772) else (q == 22918879)))) else (if q < 22987423 then (if q < 22938223 then (q == 22919382) else (if q < 22984482 then (q == 22938223) else (q == 22984482))) else (if q < 23015261 then (q == 22987423) else (if q < 23065990 then (q == 23015261) else (q == 23065990))))))))) else (if q < 25397921 then (if q < 24101868 then (if q < 23506154 then (if q < 23249913 then (if q < 23181625 then (if q < 23141211 then (if q < 23073527 then (q == 23070625) else (q == 23073527)) else (if q < 23150816 then (q == 23141211) else (if q < 23158222 then (q == 23150816) else (q == 23158222)))) else (if q < 23233186 then (if q < 23185170 then (q == 23181625) else (q == 23185170)) else (if q < 23240723 then (q == 23233186) else (if q < 23249335 then (q == 23240723) else (q == 23249335))))) else (if q < 23351723 then (if q < 23267855 then (if q < 23262459 then (q == 23249913) else (q == 23262459)) else (if q < 23301988 then (q == 23267855) else (if q < 23330653 then (q == 23301988) else (q == 23330653)))) else (if q < 23469184 then (if q < 23352366 then (q == 23351723) else (q == 23352366)) else (if q < 23496316 then (q == 23469184) else (if q < 23496533 then (q == 23496316) else (q == 23496533)))))) else (if q < 23821062 then (if q < 23700699 then (if q < 23592896 then (if q < 23583443 then (q == 23506154) else (q == 23583443)) else (if q < 23595506 then (q == 23592896) else (if q < 23666414 then (q == 23595506) else (q == 23666414)))) else (if q < 23762796 then (if q < 23752774 then (q == 23700699) else (q == 23752774)) else (if q < 23813525 then (q == 23762796) else (if q < 23817517 then (q == 23813525) else (q == 23817517))))) else (if q < 23932062 then (if q < 23888746 then (if q < 23888168 then (q == 23821062) else (q == 23888168)) else (if q < 23929160 then (q == 23888746) else (if q < 23931267 then (q == 23929160) else (q == 23931267)))) else (if q < 24083305 then (if q < 23950004 then (q == 23932062) else (if q < 23996870 then (q == 23950004) else (q == 23996870))) else (if q < 24085915 then (q == 24083305) else (if q < 24099258 then (q == 24085915) else (q == 24099258))))))) else (if q < 24715772 then (if q < 24382631 then (if q < 24253689 then (if q < 24163204 then (if q < 24153599 then (q == 24101868) else (q == 24153599)) else (if q < 24188303 then (q == 24163204) else (if q < 24253111 then (q == 24188303) else (q == 24253111)))) else (if q < 24323697 then (if q < 24262301 then (q == 24253689) else (q == 24262301)) else (if q < 24343041 then (q == 24323697) else (if q < 24364111 then (q == 24343041) else (q == 24364111))))) else (if q < 24595831 then (if q < 24450341 then (if q < 24432399 then (q == 24382631) else (q == 24432399)) else (if q < 24515932 then (q == 24450341) else (if q < 24518542 then (q == 24515932) else (q == 24518542)))) else (if q < 24672673 then (if q < 24598733 then (q == 24595831) else (q == 24598733)) else (if q < 24678802 then (q == 24672673) else (if q < 24688640 then (q == 24678802) else (q == 24688640)))))) else (if q < 25000003 then (if q < 24833450 then (if q < 24765929 then (if q < 24715989 then (q == 24715772) else (q == 24715989)) else (if q < 24816658 then (q == 24765929) else (if q < 24832807 then (q == 24816658) else (q == 24832807)))) else (if q < 24901134 then (if q < 24883185 then (q == 24833450) else (q == 24883185)) else (if q < 24935838 then (q == 24901134) else (if q < 24944450 then (q == 24935838) else (q == 24944450))))) else (if q < 25265434 then (if q < 25111646 then (if q < 25071232 then (q == 25000003) else (q == 25071232)) else (if q < 25148616 then (q == 25111646) else (if q < 25200691 then (q == 25148616) else (q == 25200691)))) else (if q < 25336085 then (if q < 25266077 then (q == 25265434) else (if q < 25268979 then (q == 25266077) else (q == 25268979))) else (if q < 25346268 then (q == 25336085) else (if q < 25354822 then (q == 25346268) else (q == 25354822)))))))) else (if q < 26802739 then (if q < 25948226 then (if q < 25701028 then (if q < 25531222 then (if q < 25444787 then (if q < 25436175 then (q == 25397921) else (q == 25436175)) else (if q < 25463307 then (q == 25444787) else (if q < 25463524 then (q == 25463307) else (q == 25463524)))) else (if q < 25580342 then (if q < 25565117 then (q == 25531222) else (q == 25565117)) else (if q < 25611121 then (q == 25580342) else (if q < 25698418 then (q == 25611121) else (q == 25698418))))) else (if q < 25829046 then (if q < 25778317 then (if q < 25719765 then (q == 25701028) else (q == 25719765)) else (if q < 25784508 then (q == 25778317) else (if q < 25787449 then (q == 25784508) else (q == 25787449)))) else (if q < 25855159 then (if q < 25836583 then (q == 25829046) else (q == 25836583)) else (if q < 25896151 then (q == 25855159) else (if q < 25898258 then (q == 25896151) else (q == 25898258)))))) else (if q < 26331102 then (if q < 26130195 then (if q < 26033813 then (if q < 26012969 then (q == 25948226) else (q == 26012969)) else (if q < 26083620 then (q == 26033813) else (if q < 26120590 then (q == 26083620) else (q == 26120590)))) else (if q < 26277858 then (if q < 26145456 then (q == 26130195) else (q == 26145456)) else (if q < 26278757 then (q == 26277858) else (if q < 26281367 then (q == 26278757) else (q == 26281367))))) else (if q < 26466657 then (if q < 26447920 then (if q < 26358656 then (q == 26331102) else (q == 26358656)) else (if q < 26448563 then (q == 26447920) else (if q < 26466440 then (q == 26448563) else (q == 26466440)))) else (if q < 26645793 then (if q < 26469267 then (q == 26466657) else (if q < 26562822 then (q == 26469267) else (q == 26562822))) else (if q < 26796896 then (q == 26645793) else (if q < 26799798 then (q == 26796896) else (q == 26799798))))))) else (if q < 27481730 then (if q < 27195455 then (if q < 27027360 then (if q < 26911441 then (if q < 26868125 then (q == 26802739) else (q == 26868125)) else (if q < 26966994 then (q == 26911441) else (if q < 26969935 then (q == 26966994) else (q == 26969935)))) else (if q < 27046201 then (if q < 27028259 then (q == 27027360) else (q == 27028259)) else (if q < 27078637 then (q == 27046201) else (if q < 27167682 then (q == 27078637) else (q == 27167682))))) else (if q < 27303076 then (if q < 27232425 then (if q < 27216802 then (q == 27195455) else (q == 27216802)) else (if q < 27244971 then (q == 27232425) else (if q < 27284500 then (q == 27244971) else (q == 27284500)))) else (if q < 27460344 then (if q < 27438631 then (q == 27303076) else (q == 27438631)) else (if q < 27478828 then (q == 27460344) else (if q < 27479045 then (q == 27478828) else (q == 27479045)))))) else (if q < 27803574 then (if q < 27721073 then (if q < 27550274 then (if q < 27547333 then (q == 27481730) else (q == 27547333)) else (if q < 27578112 then (q == 27550274) else (if q < 27648926 then (q == 27578112) else (q == 27648926)))) else (if q < 27745308 then (if q < 27725775 then (q == 27721073) else (q == 27725775)) else (if q < 27774895 then (q == 27745308) else (if q < 27796037 then (q == 27774895) else (q == 27796037))))) else (if q < 27979382 then (if q < 27871258 then (if q < 27812186 then (q == 27803574) else (q == 27812186)) else (if q < 27914574 then (q == 27871258) else (if q < 27915217 then (q == 27914574) else (q == 27915217)))) else (if q < 28050611 then (if q < 27979960 then (q == 27979382) else (if q < 28032035 then (q == 27979960) else (q == 28032035))) else (if q < 28209846 then (q == 28050611) else (if q < 28229265 then (q == 28209846) else (q == 28229265)))))))))) else (if q < 36478264 then (if q < 32004458 then (if q < 29999026 then (if q < 28995250 then (if q < 28662109 then (if q < 28451019 then (if q < 28354130 then (if q < 28325647 then (q == 28244813) else (q == 28325647)) else (if q < 28361667 then (q == 28354130) else (if q < 28414911 then (q == 28361667) else (q == 28414911)))) else (if q < 28494118 then (if q < 28473310 then (q == 28451019) else (q == 28473310)) else (if q < 28559721 then (q == 28494118) else (if q < 28661314 then (q == 28559721) else (q == 28661314))))) else (if q < 28908261 then (if q < 28815962 then (if q < 28664719 then (q == 28662109) else (q == 28664719)) else (if q < 28883646 then (q == 28815962) else (if q < 28886548 then (q == 28883646) else (q == 28886548)))) else (if q < 28957381 then (if q < 28926962 then (q == 28908261) else (q == 28926962)) else (if q < 28992348 then (q == 28957381) else (if q < 28994351 then (q == 28992348) else (q == 28994351)))))) else (if q < 29445819 then (if q < 29241653 then (if q < 29053744 then (if q < 29013192 then (q == 28995250) else (q == 29013192)) else (if q < 29162446 then (q == 29053744) else (if q < 29222812 then (q == 29162446) else (q == 29222812)))) else (if q < 29328780 then (if q < 29251491 then (q == 29241653) else (q == 29251491)) else (if q < 29374055 then (q == 29328780) else (if q < 29427299 then (q == 29374055) else (q == 29427299))))) else (if q < 29634083 then (if q < 29536616 then (if q < 29446036 then (q == 29445819) else (q == 29446036)) else (if q < 29544153 then (q == 29536616) else (if q < 29562854 then (q == 29544153) else (q == 29562854)))) else (if q < 29741886 then (if q < 29655796 then (q == 29634083) else (if q < 29674497 then (q == 29655796) else (q == 29674497))) else (if q < 29809584 then (q == 29741886) else (if q < 29898936 then (q == 29809584) else (q == 29898936))))))) else (if q < 30850637 then (if q < 30341168 then (if q < 30127968 then (if q < 30006739 then (if q < 30004129 then (q == 29999026) else (q == 30004129)) else (if q < 30007638 then (q == 30006739) else (if q < 30066132 then (q == 30007638) else (q == 30066132)))) else (if q < 30176837 then (if q < 30174834 then (q == 30127968) else (q == 30174834)) else (if q < 30261269 then (q == 30176837) else (if q < 30263879 then (q == 30261269) else (q == 30263879))))) else (if q < 30557119 then (if q < 30418010 then (if q < 30405298 then (q == 30341168) else (q == 30405298)) else (if q < 30461109 then (q == 30418010) else (if q < 30556541 then (q == 30461109) else (q == 30556541)))) else (if q < 30646471 then (if q < 30628305 then (q == 30557119) else (q == 30628305)) else (if q < 30754274 then (q == 30646471) else (if q < 30821972 then (q == 30754274) else (q == 30821972)))))) else (if q < 31341046 then (if q < 31011414 then (if q < 30924372 then (if q < 30893953 then (q == 30850637) else (q == 30893953)) else (if q < 30992070 then (q == 30924372) else (if q < 31010771 then (q == 30992070) else (q == 31010771)))) else (if q < 31189225 then (if q < 31186615 then (q == 31011414) else (q == 31186615)) else (if q < 31189803 then (q == 31189225) else (if q < 31208644 then (q == 31189803) else (q == 31208644))))) else (if q < 31641488 then (if q < 31529845 then (if q < 31452046 then (q == 31341046) else (q == 31452046)) else (if q < 31532786 then (q == 31529845) else (if q < 31569507 then (q == 31532786) else (q == 31569507)))) else (if q < 31758306 then (if q < 31739605 then (q == 31641488) else (if q < 31757407 then (q == 31739605) else (q == 31757407))) else (if q < 31865927 then (q == 31758306) else (if q < 31936760 then (q == 31865927) else (q == 31936760)))))))) else (if q < 34048738 then (if q < 32939893 then (if q < 32455822 then (if q < 32199581 then (if q < 32033123 then (if q < 32023195 then (q == 32004458) else (q == 32023195)) else (if q < 32087938 then (q == 32033123) else (if q < 32090548 then (q == 32087938) else (q == 32090548)))) else (if q < 32211777 then (if q < 32202191 then (q == 32199581) else (q == 32202191)) else (if q < 32308159 then (q == 32211777) else (if q < 32372289 then (q == 32308159) else (q == 32372289))))) else (if q < 32751993 then (if q < 32542233 then (if q < 32523532 then (q == 32455822) else (q == 32523532)) else (if q < 32613462 then (q == 32542233) else (if q < 32634532 then (q == 32613462) else (q == 32634532)))) else (if q < 32788963 then (if q < 32772697 then (q == 32751993) else (q == 32772697)) else (if q < 32838083 then (q == 32788963) else (if q < 32866252 then (q == 32838083) else (q == 32866252)))))) else (if q < 33520232 then (if q < 33270424 then (if q < 33100326 then (if q < 32977762 then (q == 32939893) else (q == 32977762)) else (if q < 33205324 then (q == 33100326) else (if q < 33224165 then (q == 33205324) else (q == 33224165)))) else (if q < 33382067 then (if q < 33273034 then (q == 33270424) else (q == 33273034)) else (if q < 33384677 then (q == 33382067) else (if q < 33471112 then (q == 33384677) else (q == 33471112))))) else (if q < 33724398 then (if q < 33536498 then (if q < 33535855 then (q == 33520232) else (q == 33535855)) else (if q < 33616595 then (q == 33536498) else (if q < 33638308 then (q == 33616595) else (q == 33638308)))) else (if q < 33971449 then (if q < 33725297 then (q == 33724398) else (if q < 33952859 then (q == 33725297) else (q == 33952859))) else (if q < 33990150 then (q == 33971449) else (if q < 34020569 then (q == 33990150) else (q == 34020569))))))) else (if q < 35135345 then (if q < 34628983 then (if q < 34283390 then (if q < 34107004 then (if q < 34099467 then (q == 34048738) else (q == 34099467)) else (if q < 34218647 then (q == 34107004) else (if q < 34282812 then (q == 34218647) else (q == 34282812)))) else (if q < 34387810 then (if q < 34286000 then (q == 34283390) else (q == 34286000)) else (if q < 34539631 then (q == 34387810) else (if q < 34548243 then (q == 34539631) else (q == 34548243))))) else (if q < 34739688 then (if q < 34718984 then (if q < 34718341 then (q == 34628983) else (q == 34718341)) else (if q < 34736786 then (q == 34718984) else (if q < 34737685 then (q == 34736786) else (q == 34737685)))) else (if q < 34968149 then (if q < 34906884 then (q == 34739688) else (q == 34906884)) else (if q < 35067317 then (q == 34968149) else (if q < 35119392 then (q == 35067317) else (q == 35119392)))))) else (if q < 35730729 then (if q < 35468486 then (if q < 35191156 then (if q < 35172315 then (q == 35135345) else (q == 35172315)) else (if q < 35295778 then (q == 35191156) else (if q < 35465876 then (q == 35295778) else (q == 35465876)))) else (if q < 35552019 then (if q < 35487223 then (q == 35468486) else (q == 35487223)) else (if q < 35554921 then (q == 35552019) else (if q < 35722117 then (q == 35554921) else (q == 35722117))))) else (if q < 35919850 then (if q < 35749466 then (if q < 35749249 then (q == 35730729) else (q == 35749249)) else (if q < 35752076 then (q == 35749466) else (if q < 35919272 then (q == 35752076) else (q == 35919272)))) else (if q < 36249803 then (if q < 36182093 then (q == 35919850) else (if q < 36184703 then (q == 36182093) else (q == 36184703))) else (if q < 36302456 then (q == 36249803) else (if q < 36354801 then (q == 36302456) else (q == 36354801))))))))) else (if q < 43822440 then (if q < 39281835 then (if q < 37697720 then (if q < 37086383 then (if q < 36734505 then (if q < 36515234 then (if q < 36499611 then (q == 36478264) else (q == 36499611)) else (if q < 36567309 then (q == 36515234) else (if q < 36595974 then (q == 36567309) else (q == 36595974)))) else (if q < 36931735 then (if q < 36820595 then (q == 36734505) else (q == 36820595)) else (if q < 36932238 then (q == 36931735) else (if q < 36935140 then (q == 36932238) else (q == 36935140))))) else (if q < 37314844 then (if q < 37154067 then (if q < 37102336 then (q == 37086383) else (q == 37102336)) else (if q < 37197383 then (q == 37154067) else (if q < 37262769 then (q == 37197383) else (q == 37262769)))) else (if q < 37367189 then (if q < 37364579 then (q == 37314844) else (q == 37364579)) else (if q < 37502744 then (q == 37367189) else (if q < 37519010 then (q == 37502744) else (q == 37519010)))))) else (if q < 38336553 then (if q < 38003081 then (if q < 37835885 then (if q < 37833275 then (q == 37697720) else (q == 37833275)) else (if q < 37944918 then (q == 37835885) else (if q < 37947528 then (q == 37944918) else (q == 37947528)))) else (if q < 38201159 then (if q < 38114724 then (q == 38003081) else (q == 38114724)) else (if q < 38265902 then (q == 38201159) else (if q < 38268512 then (q == 38265902) else (q == 38268512))))) else (if q < 38701496 then (if q < 38534300 then (if q < 38445255 then (q == 38336553) else (q == 38445255)) else (if q < 38583420 then (q == 38534300) else (if q < 38611589 then (q == 38583420) else (q == 38611589)))) else (if q < 39016047 then (if q < 38845663 then (q == 38701496) else (if q < 38950661 then (q == 38845663) else (q == 38950661))) else (if q < 39278290 then (q == 39016047) else (if q < 39281192 then (q == 39278290) else (q == 39281192))))))) else (if q < 41475745 then (if q < 40293580 then (if q < 40027828 then (if q < 39450998 then (if q < 39448388 then (q == 39281835) else (q == 39448388)) else (if q < 39469735 then (q == 39450998) else (if q < 39698196 then (q == 39469735) else (q == 39698196)))) else (if q < 40031337 then (if q < 40028727 then (q == 40027828) else (q == 40028727)) else (if q < 40198533 then (q == 40031337) else (if q < 40284968 then (q == 40198533) else (q == 40284968))))) else (if q < 41040216 then (if q < 40482123 then (if q < 40460776 then (q == 40293580) else (q == 40460776)) else (if q < 40812654 then (q == 40482123) else (if q < 40917652 then (q == 40812654) else (q == 40917652)))) else (if q < 41210314 then (if q < 41041115 then (q == 41040216) else (q == 41041115)) else (if q < 41245281 then (q == 41210314) else (if q < 41297356 then (q == 41245281) else (q == 41297356)))))) else (if q < 42565932 then (if q < 42222702 then (if q < 41665187 then (if q < 41494586 then (q == 41475745) else (q == 41494586)) else (if q < 41927430 then (q == 41665187) else (if q < 41930040 then (q == 41927430) else (q == 41930040)))) else (if q < 42260571 then (if q < 42223280 then (q == 42222702) else (q == 42223280)) else (if q < 42427767 then (q == 42260571) else (if q < 42488133 then (q == 42427767) else (q == 42488133))))) else (if q < 43008106 then (if q < 42677575 then (if q < 42658231 then (q == 42565932) else (q == 42658231)) else (if q < 42899404 then (q == 42677575) else (if q < 43007207 then (q == 42899404) else (q == 43007207)))) else (if q < 43264347 then (if q < 43124025 then (q == 43008106) else (if q < 43235668 then (q == 43124025) else (q == 43235668))) else (if q < 43405766 then (q == 43264347) else (if q < 43670619 then (q == 43405766) else (q == 43670619)))))))) else (if q < 48869362 then (if q < 46385145 then (if q < 45023627 then (if q < 44418154 then (if q < 44013849 then (if q < 44011239 then (q == 43822440) else (q == 44011239)) else (if q < 44189693 then (q == 44013849) else (if q < 44306511 then (q == 44189693) else (q == 44306511)))) else (if q < 44571942 then (if q < 44455124 then (q == 44418154) else (q == 44455124)) else (if q < 44761384 then (q == 44571942) else (if q < 45004926 then (q == 44761384) else (q == 45004926))))) else (if q < 45754428 then (if q < 45202659 then (if q < 45091016 then (q == 45023627) else (q == 45091016)) else (if q < 45319477 then (q == 45202659) else (if q < 45637610 then (q == 45319477) else (q == 45637610)))) else (if q < 46103404 then (if q < 45773165 then (q == 45754428) else (q == 45773165)) else (if q < 46205792 then (q == 46103404) else (if q < 46273502 then (q == 46205792) else (q == 46273502)))))) else (if q < 47548711 then (if q < 47218180 then (if q < 46538933 then (if q < 46501963 then (q == 46385145) else (q == 46501963)) else (if q < 46785553 then (q == 46538933) else (if q < 46990618 then (q == 46785553) else (q == 46990618)))) else (if q < 47285890 then (if q < 47221082 then (q == 47218180) else (q == 47221082)) else (if q < 47286468 then (q == 47285890) else (if q < 47388278 then (q == 47286468) else (q == 47388278))))) else (if q < 48298856 then (if q < 47721419 then (if q < 47551321 then (q == 47548711) else (q == 47551321)) else (if q < 47968617 then (q == 47721419) else (if q < 48233470 then (q == 47968617) else (q == 48233470)))) else (if q < 48731197 then (if q < 48400666 then (q == 48298856) else (if q < 48468954 then (q == 48400666) else (q == 48468954))) else (if q < 48733807 then (q == 48731197) else (if q < 48752544 then (q == 48733807) else (q == 48752544))))))) else (if q < 53031805 then (if q < 50836353 then (if q < 49567777 then (if q < 49185171 then (if q < 48981005 then (q == 48869362) else (q == 48981005)) else (if q < 49301989 then (q == 49185171) else (if q < 49481342 then (q == 49301989) else (q == 49481342)))) else (if q < 50317279 then (if q < 50200461 then (q == 49567777) else (q == 50200461)) else (if q < 50367657 then (q == 50317279) else (if q < 50484475 then (q == 50367657) else (q == 50484475))))) else (if q < 51951129 then (if q < 51064814 then (if q < 50947996 then (q == 50836353) else (q == 50947996)) else (if q < 51268980 then (q == 51064814) else (if q < 51848741 then (q == 51268980) else (q == 51848741)))) else (if q < 52284270 then (if q < 52281368 then (q == 51951129) else (q == 52281368)) else (if q < 52451466 then (q == 52284270) else (if q < 52963517 then (q == 52451466) else (q == 52963517)))))) else (if q < 57572410 then (if q < 54930508 then (if q < 53296658 then (if q < 53294048 then (q == 53031805) else (q == 53294048)) else (if q < 53463854 then (q == 53296658) else (if q < 54044193 then (q == 53463854) else (q == 54044193)))) else (if q < 55488601 then (if q < 55047326 then (q == 54930508) else (q == 55047326)) else (if q < 56671087 then (q == 55488601) else (if q < 57014317 then (q == 56671087) else (q == 57014317))))) else (if q < 60551789 then (if q < 58584798 then (if q < 58026705 then (q == 57572410) else (q == 58026705)) else (if q < 58754896 then (q == 58584798) else (if q < 59767284 then (q == 58754896) else (q == 59767284)))) else (if q < 63317747 then (if q < 61233938 then (q == 60551789) else (if q < 61734275 then (q == 61233938) else (q == 61734275))) else (if q < 64330135 then (q == 63317747) else (if q < 66297126 then (q == 64330135) else (q == 66297126)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 248134985 19071070 hit5) (upCost.drop 0) 5 79815428 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 15) 2 66297126 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 15) 1 46765173 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 14) 2 66297126 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 66297126 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 66297126 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 14) 1 47064692 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 13) 2 66297126 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 66297126 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 66297126 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 13) 1 47556145 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 12) 2 66297126 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 66297126 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 66297126 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 12) 1 48101481 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 11) 2 66297126 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 66297126 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 66297126 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 11) 1 48295887 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 10) 2 66297126 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 66297126 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 66297126 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 10) 1 49369138 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 9) 2 66297126 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 66297126 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 66297126 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 9) 1 49605074 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 8) 2 66297126 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 66297126 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 66297126 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 8) 1 50099451 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 7) 2 66297126 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 66297126 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 66297126 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 7) 1 50358204 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 6) 2 66297126 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 66297126 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 66297126 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 6) 1 52082705 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 5) 2 66297126 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 66297126 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 66297126 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 5) 1 54127930 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 4) 2 66297126 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 66297126 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 66297126 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 4) 1 54887365 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 3) 2 66297126 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 2 66297126 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 2 66297126 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 3) 1 55282451 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 2) 2 66297126 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 2 66297126 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 2 66297126 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 2) 1 56104272 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 1) 2 66297126 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 2) 2 66297126 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 2) 2 66297126 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 1) 1 57418910 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 2 66297126 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 1) 2 66297126 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 1) 2 66297126 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 248134985 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 248134985 98886498 2 5 19071070 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([8878216,10192854] : List ℕ).toFinset downCost.toFinset 2 10192854 19071070
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2057329,3505246,4252781,8235293,14538723] : List ℕ).toFinset upCost.toFinset 5 14538723 32589372
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up5
  · simpa only [List.drop_zero] using down5
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := SparseExchangePoints.answer
