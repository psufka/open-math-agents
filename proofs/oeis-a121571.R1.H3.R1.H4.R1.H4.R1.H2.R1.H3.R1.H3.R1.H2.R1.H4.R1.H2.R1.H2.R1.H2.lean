import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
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



private def downCost : List ℕ := [2538458,4296292,5935227,8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 239717577+107303906 := by decide +kernel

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
private def hit3 (q : ℕ) : Bool := (if q < 30890086 then (if q < 17721015 then (if q < 12410629 then (if q < 9551744 then (if q < 8146546 then (if q < 7541290 then (if q < 7045418 then (if q < 7002102 then (if q < 6871494 then (if q < 6859141 then (q == 6852417) else (q == 6859141)) else (if q < 6934271 then (q == 6871494) else (if q < 6964060 then (q == 6934271) else (q == 6964060)))) else (if q < 7031770 then (if q < 7015037 then (q == 7002102) else (if q < 7017647 then (q == 7015037) else (q == 7017647))) else (if q < 7042973 then (q == 7031770) else (if q < 7045201 then (q == 7042973) else (q == 7045201))))) else (if q < 7245631 then (if q < 7184345 then (if q < 7048401 then (q == 7045418) else (q == 7048401)) else (if q < 7187745 then (q == 7184345) else (if q < 7218499 then (q == 7187745) else (q == 7218499)))) else (if q < 7440633 then (if q < 7270535 then (q == 7245631) else (if q < 7437053 then (q == 7270535) else (q == 7437053))) else (if q < 7449988 then (q == 7440633) else (if q < 7483167 then (q == 7449988) else (q == 7483167)))))) else (if q < 7724905 then (if q < 7678475 then (if q < 7599952 then (if q < 7545755 then (q == 7541290) else (q == 7545755)) else (if q < 7601066 then (q == 7599952) else (if q < 7619029 then (q == 7601066) else (q == 7619029)))) else (if q < 7711628 then (if q < 7681806 then (q == 7678475) else (if q < 7699796 then (q == 7681806) else (q == 7699796))) else (if q < 7712089 then (q == 7711628) else (if q < 7720175 then (q == 7712089) else (q == 7720175))))) else (if q < 8030327 then (if q < 7864805 then (if q < 7775147 then (q == 7724905) else (if q < 7857307 then (q == 7775147) else (q == 7857307))) else (if q < 7945245 then (q == 7864805) else (if q < 8017392 then (q == 7945245) else (q == 8017392)))) else (if q < 8041627 then (if q < 8034903 then (q == 8030327) else (if q < 8041260 then (q == 8034903) else (q == 8041260))) else (if q < 8063405 then (q == 8041627) else (if q < 8092356 then (q == 8063405) else (q == 8092356))))))) else (if q < 8650449 then (if q < 8382335 then (if q < 8227687 then (if q < 8197523 then (if q < 8184588 then (q == 8146546) else (q == 8184588)) else (if q < 8200133 then (q == 8197523) else (if q < 8220281 then (q == 8200133) else (q == 8220281)))) else (if q < 8286568 then (if q < 8230702 then (q == 8227687) else (if q < 8230887 then (q == 8230702) else (q == 8230887))) else (if q < 8325648 then (q == 8286568) else (if q < 8345146 then (q == 8325648) else (q == 8345146))))) else (if q < 8464326 then (if q < 8453021 then (if q < 8428117 then (q == 8382335) else (if q < 8450019 then (q == 8428117) else (q == 8450019))) else (if q < 8459624 then (q == 8453021) else (if q < 8462954 then (q == 8459624) else (q == 8462954)))) else (if q < 8612340 then (if q < 8536454 then (q == 8464326) else (if q < 8604842 then (q == 8536454) else (q == 8604842))) else (if q < 8615242 then (q == 8612340) else (if q < 8621498 then (q == 8615242) else (q == 8621498)))))) else (if q < 9047869 then (if q < 8940428 then (if q < 8783552 then (if q < 8782438 then (q == 8650449) else (q == 8782438)) else (if q < 8788795 then (q == 8783552) else (if q < 8860961 then (q == 8788795) else (q == 8860961)))) else (if q < 9034103 then (if q < 8957633 then (q == 8940428) else (if q < 9015392 then (q == 8957633) else (q == 9015392))) else (if q < 9039793 then (q == 9034103) else (if q < 9047291 then (q == 9039793) else (q == 9047291))))) else (if q < 9152770 then (if q < 9092681 then (if q < 9073183 then (q == 9047869) else (if q < 9075793 then (q == 9073183) else (q == 9075793))) else (if q < 9129227 then (q == 9092681) else (if q < 9129723 then (q == 9129227) else (q == 9129723)))) else (if q < 9237526 then (if q < 9223746 then (q == 9152770) else (if q < 9232669 then (q == 9223746) else (q == 9232669))) else (if q < 9354344 then (q == 9237526) else (if q < 9527632 then (q == 9354344) else (q == 9527632)))))))) else (if q < 10637487 then (if q < 10052759 then (if q < 9718940 then (if q < 9633886 then (if q < 9625099 then (if q < 9620132 then (q == 9551744) else (q == 9620132)) else (if q < 9627630 then (q == 9625099) else (if q < 9632505 then (q == 9627630) else (q == 9632505)))) else (if q < 9666787 then (if q < 9645440 then (q == 9633886) else (if q < 9646812 then (q == 9645440) else (q == 9646812))) else (if q < 9678619 then (q == 9666787) else (if q < 9697541 then (q == 9678619) else (q == 9697541))))) else (if q < 9803984 then (if q < 9783605 then (if q < 9742138 then (q == 9718940) else (if q < 9762284 then (q == 9742138) else (q == 9762284))) else (if q < 9787328 then (q == 9783605) else (if q < 9794826 then (q == 9787328) else (q == 9794826)))) else (if q < 9907541 then (if q < 9831796 then (q == 9803984) else (if q < 9832935 then (q == 9831796) else (q == 9832935))) else (if q < 9971281 then (q == 9907541) else (if q < 9984371 then (q == 9971281) else (q == 9984371)))))) else (if q < 10420012 then (if q < 10197878 then (if q < 10107971 then (if q < 10060257 then (q == 10052759) else (q == 10060257)) else (if q < 10122914 then (q == 10107971) else (if q < 10141615 then (q == 10122914) else (q == 10141615)))) else (if q < 10236712 then (if q < 10224880 then (q == 10197878) else (if q < 10230355 then (q == 10224880) else (q == 10230355))) else (if q < 10275167 then (q == 10236712) else (if q < 10299279 then (q == 10275167) else (q == 10299279))))) else (if q < 10536830 then (if q < 10513945 then (if q < 10424287 then (q == 10420012) else (if q < 10482020 then (q == 10424287) else (q == 10482020))) else (if q < 10520201 then (q == 10513945) else (if q < 10521100 then (q == 10520201) else (q == 10521100)))) else (if q < 10557588 then (if q < 10540598 then (q == 10536830) else (if q < 10548135 then (q == 10540598) else (q == 10548135))) else (if q < 10579331 then (q == 10557588) else (if q < 10595086 then (q == 10579331) else (q == 10595086))))))) else (if q < 11600877 then (if q < 11242743 then (if q < 10944770 then (if q < 10774672 then (if q < 10731906 then (q == 10637487) else (q == 10731906)) else (if q < 10816372 then (q == 10774672) else (if q < 10924624 then (q == 10816372) else (q == 10924624)))) else (if q < 11199660 then (if q < 11014282 then (q == 10944770) else (if q < 11166857 then (q == 11014282) else (q == 11166857))) else (if q < 11228143 then (q == 11199660) else (if q < 11235245 then (q == 11228143) else (q == 11235245))))) else (if q < 11347323 then (if q < 11321335 then (if q < 11261480 then (q == 11242743) else (if q < 11267736 then (q == 11261480) else (q == 11267736))) else (if q < 11323780 then (q == 11321335) else (if q < 11342621 then (q == 11323780) else (q == 11342621)))) else (if q < 11560523 then (if q < 11407366 then (q == 11347323) else (if q < 11419198 then (q == 11407366) else (q == 11419198))) else (if q < 11583578 then (q == 11560523) else (if q < 11594621 then (q == 11583578) else (q == 11594621)))))) else (if q < 11975678 then (if q < 11750596 then (if q < 11723084 then (if q < 11702687 then (q == 11600877) else (q == 11702687)) else (if q < 11730621 then (q == 11723084) else (if q < 11747196 then (q == 11730621) else (q == 11747196)))) else (if q < 11781350 then (if q < 11757753 then (q == 11750596) else (if q < 11761817 then (q == 11757753) else (q == 11761817))) else (if q < 11914392 then (q == 11781350) else (if q < 11957158 then (q == 11914392) else (q == 11957158))))) else (if q < 12190597 then (if q < 12012839 then (if q < 11999904 then (q == 11975678) else (if q < 12003484 then (q == 11999904) else (q == 12003484))) else (if q < 12027248 then (q == 12012839) else (if q < 12108606 then (q == 12027248) else (q == 12108606)))) else (if q < 12331113 then (if q < 12283026 then (q == 12190597) else (if q < 12308689 then (q == 12283026) else (q == 12308689))) else (if q < 12333723 then (q == 12331113) else (if q < 12336168 then (q == 12333723) else (q == 12336168))))))))) else (if q < 14838018 then (if q < 13527514 then (if q < 12790538 then (if q < 12709397 then (if q < 12529809 then (if q < 12503821 then (if q < 12450222 then (q == 12410629) else (q == 12450222)) else (if q < 12506266 then (q == 12503821) else (if q < 12508096 then (q == 12506266) else (q == 12508096)))) else (if q < 12604478 then (if q < 12597754 then (q == 12529809) else (if q < 12604010 then (q == 12597754) else (q == 12604010))) else (if q < 12632961 then (q == 12604478) else (if q < 12666699 then (q == 12632961) else (q == 12666699))))) else (if q < 12752141 then (if q < 12741663 then (if q < 12715653 then (q == 12709397) else (q == 12715653)) else (if q < 12743009 then (q == 12741663) else (if q < 12747439 then (q == 12743009) else (q == 12747439)))) else (if q < 12766064 then (if q < 12760374 then (q == 12752141) else (if q < 12762984 then (q == 12760374) else (q == 12762984))) else (if q < 12771307 then (q == 12766064) else (if q < 12783363 then (q == 12771307) else (q == 12783363)))))) else (if q < 13346403 then (if q < 13015872 then (if q < 12922940 then (if q < 12793738 then (q == 12790538) else (q == 12793738)) else (if q < 12940239 then (q == 12922940) else (if q < 12990968 then (q == 12940239) else (q == 12990968)))) else (if q < 13209734 then (if q < 13158164 then (q == 13015872) else (if q < 13162571 then (q == 13158164) else (q == 13162571))) else (if q < 13321077 then (q == 13209734) else (if q < 13345289 then (q == 13321077) else (q == 13345289))))) else (if q < 13431132 then (if q < 13380496 then (if q < 13351545 then (q == 13346403) else (if q < 13373083 then (q == 13351545) else (q == 13373083))) else (if q < 13423595 then (q == 13380496) else (if q < 13423812 then (q == 13423595) else (q == 13423812)))) else (if q < 13516209 then (if q < 13491175 then (q == 13431132) else (if q < 13513599 then (q == 13491175) else (q == 13513599))) else (if q < 13518654 then (q == 13516209) else (if q < 13520484 then (q == 13518654) else (q == 13520484))))))) else (if q < 14303159 then (if q < 13924149 then (if q < 13779030 then (if q < 13610142 then (if q < 13602644 then (q == 13527514) else (q == 13602644)) else (if q < 13616398 then (q == 13610142) else (if q < 13670475 then (q == 13616398) else (q == 13670475)))) else (if q < 13815447 then (if q < 13786496 then (q == 13779030) else (if q < 13786597 then (q == 13786496) else (q == 13786597))) else (if q < 13849185 then (q == 13815447) else (if q < 13898139 then (q == 13849185) else (q == 13898139))))) else (if q < 14207392 then (if q < 14090483 then (if q < 13934627 then (q == 13924149) else (if q < 13953793 then (q == 13934627) else (q == 13953793))) else (if q < 14105426 then (q == 14090483) else (if q < 14195356 then (q == 14105426) else (q == 14195356)))) else (if q < 14219224 then (if q < 14208291 then (q == 14207392) else (if q < 14209663 then (q == 14208291) else (q == 14209663))) else (if q < 14274406 then (q == 14219224) else (if q < 14281791 then (q == 14274406) else (q == 14281791)))))) else (if q < 14534132 then (if q < 14366835 then (if q < 14350179 then (if q < 14345057 then (q == 14303159) else (q == 14345057)) else (if q < 14357677 then (q == 14350179) else (if q < 14363933 then (q == 14357677) else (q == 14363933)))) else (if q < 14443520 then (if q < 14395786 then (q == 14366835) else (if q < 14419977 then (q == 14395786) else (q == 14419977))) else (if q < 14503563 then (q == 14443520) else (if q < 14534031 then (q == 14503563) else (q == 14534031))))) else (if q < 14760729 then (if q < 14613618 then (if q < 14562982 then (q == 14534132) else (if q < 14606081 then (q == 14562982) else (q == 14606081))) else (if q < 14685765 then (q == 14613618) else (if q < 14710000 then (q == 14685765) else (q == 14710000)))) else (if q < 14799462 then (if q < 14793206 then (q == 14760729) else (if q < 14798884 then (q == 14793206) else (q == 14798884))) else (if q < 14828413 then (q == 14799462) else (if q < 14835950 then (q == 14828413) else (q == 14835950)))))))) else (if q < 16324668 then (if q < 15602463 then (if q < 15318822 then (if q < 14982863 then (if q < 14954927 then (if q < 14852961 then (q == 14838018) else (q == 14852961)) else (if q < 14961516 then (q == 14954927) else (if q < 14966759 then (q == 14961516) else (q == 14966759)))) else (if q < 15118392 then (if q < 15073594 then (q == 14982863) else (if q < 15099681 then (q == 15073594) else (q == 15099681))) else (if q < 15286794 then (q == 15118392) else (if q < 15288068 then (q == 15286794) else (q == 15288068))))) else (if q < 15487475 then (if q < 15401710 then (if q < 15379223 then (q == 15318822) else (if q < 15389878 then (q == 15379223) else (q == 15389878))) else (if q < 15456892 then (q == 15401710) else (if q < 15485645 then (q == 15456892) else (q == 15485645)))) else (if q < 15546419 then (if q < 15507621 then (q == 15487475) else (if q < 15540956 then (q == 15507621) else (q == 15540956))) else (if q < 15577133 then (q == 15546419) else (if q < 15583389 then (q == 15577133) else (q == 15583389)))))) else (if q < 16010899 then (if q < 15805594 then (if q < 15729708 then (if q < 15626006 then (q == 15602463) else (q == 15626006)) else (if q < 15740265 then (q == 15729708) else (if q < 15798096 then (q == 15740265) else (q == 15798096)))) else (if q < 15970217 then (if q < 15811850 then (q == 15805594) else (if q < 15848338 then (q == 15811850) else (q == 15848338))) else (if q < 15981948 then (q == 15970217) else (if q < 15982049 then (q == 15981948) else (q == 15982049))))) else (if q < 16256080 then (if q < 16135226 then (if q < 16018436 then (q == 16010899) else (if q < 16045568 then (q == 16018436) else (q == 16045568))) else (if q < 16137413 then (q == 16135226) else (if q < 16149245 then (q == 16137413) else (q == 16149245)))) else (if q < 16291201 then (if q < 16265538 then (q == 16256080) else (if q < 16285935 then (q == 16265538) else (q == 16285935))) else (if q < 16293472 then (q == 16291201) else (if q < 16300878 then (q == 16293472) else (q == 16300878))))))) else (if q < 17069117 then (if q < 16520009 then (if q < 16469280 then (if q < 16386968 then (if q < 16330924 then (q == 16324668) else (q == 16330924)) else (if q < 16402844 then (q == 16386968) else (if q < 16410511 then (q == 16402844) else (q == 16410511)))) else (if q < 16478412 then (if q < 16470554 then (q == 16469280) else (if q < 16477243 then (q == 16470554) else (q == 16477243))) else (if q < 16487800 then (q == 16478412) else (if q < 16501308 then (q == 16487800) else (q == 16501308))))) else (if q < 16973480 then (if q < 16765875 then (if q < 16649211 then (q == 16520009) else (if q < 16723442 then (q == 16649211) else (q == 16723442))) else (if q < 16882761 then (q == 16765875) else (if q < 16922751 then (q == 16882761) else (q == 16922751)))) else (if q < 17030824 then (if q < 16994336 then (q == 16973480) else (if q < 17013073 then (q == 16994336) else (q == 17013073))) else (if q < 17038736 then (q == 17030824) else (if q < 17066672 then (q == 17038736) else (q == 17066672)))))) else (if q < 17396746 then (if q < 17253785 then (if q < 17145083 then (if q < 17092660 then (q == 17069117) else (q == 17092660)) else (if q < 17157403 then (q == 17145083) else (if q < 17228054 then (q == 17157403) else (q == 17228054)))) else (if q < 17317712 then (if q < 17303589 then (q == 17253785) else (if q < 17305860 then (q == 17303589) else (q == 17305860))) else (if q < 17328915 then (q == 17317712) else (if q < 17346214 then (q == 17328915) else (q == 17346214))))) else (if q < 17585330 then (if q < 17503090 then (if q < 17399356 then (q == 17396746) else (if q < 17473687 then (q == 17399356) else (q == 17473687))) else (if q < 17513410 then (q == 17503090) else (if q < 17569454 then (q == 17513410) else (q == 17569454)))) else (if q < 17660898 then (if q < 17592997 then (q == 17585330) else (if q < 17624765 then (q == 17592997) else (q == 17624765))) else (if q < 17670286 then (q == 17660898) else (if q < 17702174 then (q == 17670286) else (q == 17702174)))))))))) else (if q < 23872884 then (if q < 20700264 then (if q < 19118203 then (if q < 18436271 then (if q < 18076450 then (if q < 17892618 then (if q < 17778841 then (if q < 17772585 then (q == 17721015) else (q == 17772585)) else (if q < 17815329 then (q == 17778841) else (if q < 17831697 then (q == 17815329) else (q == 17831697)))) else (if q < 18051124 then (if q < 17935717 then (q == 17892618) else (if q < 17935934 then (q == 17935717) else (q == 17935934))) else (if q < 18054026 then (q == 18051124) else (if q < 18065247 then (q == 18054026) else (q == 18065247))))) else (if q < 18327569 then (if q < 18081505 then (if q < 18079060 then (q == 18076450) else (q == 18079060)) else (if q < 18169791 then (q == 18081505) else (if q < 18221222 then (q == 18169791) else (q == 18221222)))) else (if q < 18349347 then (if q < 18330678 then (q == 18327569) else (if q < 18339889 then (q == 18330678) else (q == 18339889))) else (if q < 18378298 then (q == 18349347) else (if q < 18412036 then (q == 18378298) else (q == 18412036)))))) else (if q < 18668277 then (if q < 18497478 then (if q < 18486075 then (if q < 18460990 then (q == 18436271) else (q == 18460990)) else (if q < 18486653 then (q == 18486075) else (if q < 18487000 then (q == 18486653) else (q == 18487000)))) else (if q < 18579232 then (if q < 18516644 then (q == 18497478) else (if q < 18562221 then (q == 18516644) else (q == 18562221))) else (if q < 18581842 then (q == 18579232) else (if q < 18637153 then (q == 18581842) else (q == 18637153))))) else (if q < 18961327 then (if q < 18844663 then (if q < 18714562 then (q == 18668277) else (if q < 18807251 then (q == 18714562) else (q == 18807251))) else (if q < 18884660 then (q == 18844663) else (if q < 18907908 then (q == 18884660) else (q == 18907908)))) else (if q < 19066414 then (if q < 18997815 then (q == 18961327) else (if q < 19045093 then (q == 18997815) else (q == 19045093))) else (if q < 19075104 then (q == 19066414) else (if q < 19096882 then (q == 19075104) else (q == 19096882))))))) else (if q < 19964561 then (if q < 19415812 then (if q < 19270580 then (if q < 19168932 then (if q < 19125833 then (q == 19118203) else (q == 19125833)) else (if q < 19176469 then (q == 19168932) else (if q < 19233610 then (q == 19176469) else (q == 19233610)))) else (if q < 19340535 then (if q < 19272851 then (q == 19270580) else (if q < 19301334 then (q == 19272851) else (q == 19301334))) else (if q < 19352277 then (q == 19340535) else (if q < 19361735 then (q == 19352277) else (q == 19361735))))) else (if q < 19669139 then (if q < 19523468 then (if q < 19499041 then (q == 19415812) else (if q < 19513164 then (q == 19499041) else (q == 19513164))) else (if q < 19524367 then (q == 19523468) else (if q < 19574609 then (q == 19524367) else (q == 19574609)))) else (if q < 19830944 then (if q < 19744707 then (q == 19669139) else (if q < 19819639 then (q == 19744707) else (q == 19819639))) else (if q < 19897048 then (q == 19830944) else (if q < 19952729 then (q == 19897048) else (q == 19952729)))))) else (if q < 20227579 then (if q < 20048496 then (if q < 20019743 then (if q < 20018115 then (q == 19964561) else (q == 20018115)) else (if q < 20027149 then (q == 20019743) else (if q < 20028080 then (q == 20027149) else (q == 20028080)))) else (if q < 20136782 then (if q < 20048869 then (q == 20048496) else (if q < 20109270 then (q == 20048869) else (q == 20109270))) else (if q < 20165314 then (q == 20136782) else (if q < 20188857 then (q == 20165314) else (q == 20188857))))) else (if q < 20573750 then (if q < 20483820 then (if q < 20271003 then (q == 20227579) else (if q < 20453066 then (q == 20271003) else (q == 20453066))) else (if q < 20523021 then (q == 20483820) else (if q < 20544799 then (q == 20523021) else (q == 20544799)))) else (if q < 20606589 then (if q < 20581287 then (q == 20573750) else (if q < 20604144 then (q == 20581287) else (q == 20604144))) else (if q < 20681527 then (q == 20606589) else (if q < 20681553 then (q == 20681527) else (q == 20681553)))))))) else (if q < 22313190 then (if q < 21541600 then (if q < 21033405 then (if q < 20798371 then (if q < 20712096 then (if q < 20705954 then (q == 20700264) else (q == 20705954)) else (if q < 20757095 then (q == 20712096) else (if q < 20775615 then (q == 20757095) else (q == 20775615)))) else (if q < 20865273 then (if q < 20818931 then (q == 20798371) else (if q < 20863729 then (q == 20818931) else (q == 20863729))) else (if q < 21013430 then (q == 20865273) else (if q < 21032131 then (q == 21013430) else (q == 21032131))))) else (if q < 21319268 then (if q < 21210566 then (if q < 21064159 then (q == 21033405) else (if q < 21200601 then (q == 21064159) else (q == 21200601))) else (if q < 21231355 then (q == 21210566) else (if q < 21286293 then (q == 21231355) else (q == 21286293)))) else (if q < 21466032 then (if q < 21328726 then (q == 21319268) else (if q < 21453489 then (q == 21328726) else (q == 21453489))) else (if q < 21485602 then (q == 21466032) else (if q < 21496786 then (q == 21485602) else (q == 21496786)))))) else (if q < 21958101 then (if q < 21786630 then (if q < 21593675 then (if q < 21557187 then (q == 21541600) else (q == 21557187)) else (if q < 21607277 then (q == 21593675) else (if q < 21718920 then (q == 21607277) else (q == 21718920)))) else (if q < 21864039 then (if q < 21789075 then (q == 21786630) else (if q < 21790905 then (q == 21789075) else (q == 21790905))) else (if q < 21880563 then (q == 21864039) else (if q < 21886819 then (q == 21880563) else (q == 21886819))))) else (if q < 22148181 then (if q < 22047759 then (if q < 21980857 then (q == 21958101) else (if q < 22036538 then (q == 21980857) else (q == 22036538))) else (if q < 22076261 then (q == 22047759) else (if q < 22132305 then (q == 22076261) else (q == 22132305)))) else (if q < 22223532 then (if q < 22155848 then (q == 22148181) else (if q < 22214296 then (q == 22155848) else (q == 22214296))) else (if q < 22223749 then (q == 22223532) else (if q < 22233137 then (q == 22223749) else (q == 22233137))))))) else (if q < 23144693 then (if q < 22765362 then (if q < 22634354 then (if q < 22394548 then (if q < 22354812 then (q == 22313190) else (q == 22354812)) else (if q < 22619665 then (q == 22394548) else (if q < 22628098 then (q == 22619665) else (q == 22628098)))) else (if q < 22690398 then (if q < 22648518 then (q == 22634354) else (if q < 22679272 then (q == 22648518) else (q == 22679272))) else (if q < 22713941 then (q == 22690398) else (if q < 22724086 then (q == 22713941) else (q == 22724086))))) else (if q < 22999122 then (if q < 22890420 then (if q < 22784073 then (q == 22765362) else (if q < 22789763 then (q == 22784073) else (q == 22789763))) else (if q < 22901406 then (q == 22890420) else (if q < 22902740 then (q == 22901406) else (q == 22902740)))) else (if q < 23060725 then (if q < 23027605 then (q == 22999122) else (if q < 23048926 then (q == 23027605) else (q == 23048926))) else (if q < 23069305 then (q == 23060725) else (if q < 23142083 then (q == 23069305) else (q == 23142083)))))) else (if q < 23557215 then (if q < 23396782 then (if q < 23226684 then (if q < 23146785 then (q == 23144693) else (q == 23146785)) else (if q < 23367200 then (q == 23226684) else (if q < 23370102 then (q == 23367200) else (q == 23370102)))) else (if q < 23495676 then (if q < 23406018 then (q == 23396782) else (if q < 23447511 then (q == 23406018) else (q == 23447511))) else (if q < 23524178 then (q == 23495676) else (if q < 23537298 then (q == 23524178) else (q == 23537298))))) else (if q < 23777750 then (if q < 23681054 then (if q < 23560666 then (q == 23557215) else (if q < 23637955 then (q == 23560666) else (q == 23637955))) else (if q < 23702786 then (q == 23681054) else (if q < 23775140 then (q == 23702786) else (q == 23775140)))) else (if q < 23802729 then (if q < 23796461 then (q == 23777750) else (if q < 23802151 then (q == 23796461) else (q == 23802151))) else (if q < 23813456 then (q == 23802729) else (if q < 23816840 then (q == 23813456) else (q == 23816840))))))))) else (if q < 27443988 then (if q < 25669777 then (if q < 24815117 then (if q < 24329271 then (if q < 24082271 then (if q < 23915128 then (if q < 23896427 then (q == 23872884) else (q == 23896427)) else (if q < 23947848 then (q == 23915128) else (if q < 24076015 then (q == 23947848) else (q == 24076015)))) else (if q < 24231990 then (if q < 24118759 then (q == 24082271) else (if q < 24210091 then (q == 24118759) else (q == 24210091))) else (if q < 24243211 then (q == 24231990) else (if q < 24307558 then (q == 24243211) else (q == 24307558))))) else (if q < 24560991 then (if q < 24409170 then (if q < 24382490 then (q == 24329271) else (q == 24382490)) else (if q < 24459899 then (q == 24409170) else (if q < 24549686 then (q == 24459899) else (q == 24549686)))) else (if q < 24590000 then (if q < 24586656 then (q == 24560991) else (if q < 24589101 then (q == 24586656) else (q == 24589101))) else (if q < 24739701 then (q == 24590000) else (if q < 24790430 then (q == 24739701) else (q == 24790430)))))) else (if q < 25223057 then (if q < 24995942 then (if q < 24957626 then (if q < 24885272 then (q == 24815117) else (q == 24885272)) else (if q < 24960236 then (q == 24957626) else (if q < 24985215 then (q == 24960236) else (q == 24985215)))) else (if q < 25085872 then (if q < 25015917 then (q == 24995942) else (if q < 25046671 then (q == 25015917) else (q == 25046671))) else (if q < 25097293 then (q == 25085872) else (if q < 25193675 then (q == 25097293) else (q == 25193675))))) else (if q < 25310493 then (if q < 25264757 then (if q < 25230594 then (q == 25223057) else (if q < 25244378 then (q == 25230594) else (q == 25244378))) else (if q < 25268805 then (q == 25264757) else (if q < 25301245 then (q == 25268805) else (q == 25301245)))) else (if q < 25336636 then (if q < 25319946 then (q == 25310493) else (if q < 25334191 then (q == 25319946) else (q == 25334191))) else (if q < 25574010 then (q == 25336636) else (if q < 25576281 then (q == 25574010) else (q == 25576281))))))) else (if q < 26502111 then (if q < 26109681 then (if q < 25773417 then (if q < 25763452 then (if q < 25743477 then (q == 25669777) else (q == 25743477)) else (if q < 25769142 then (q == 25763452) else (if q < 25771587 then (q == 25769142) else (q == 25771587)))) else (if q < 25997603 then (if q < 25794206 then (q == 25773417) else (if q < 25882119 then (q == 25794206) else (q == 25882119))) else (if q < 26008908 then (q == 25997603) else (if q < 26016340 then (q == 26008908) else (q == 26016340))))) else (if q < 26376161 then (if q < 26321545 then (if q < 26242982 then (q == 26109681) else (if q < 26279779 then (q == 26242982) else (q == 26279779))) else (if q < 26349481 then (q == 26321545) else (if q < 26351926 then (q == 26349481) else (q == 26351926)))) else (if q < 26426890 then (if q < 26405543 then (q == 26376161) else (if q < 26413080 then (q == 26405543) else (q == 26413080))) else (if q < 26440212 then (q == 26426890) else (if q < 26492979 then (q == 26440212) else (q == 26492979)))))) else (if q < 26784553 then (if q < 26610610 then (if q < 26519122 then (if q < 26516677 then (q == 26502111) else (q == 26516677)) else (if q < 26520952 then (q == 26519122) else (if q < 26543708 then (q == 26520952) else (q == 26543708)))) else (if q < 26696453 then (if q < 26616866 then (q == 26610610) else (if q < 26672910 then (q == 26616866) else (q == 26672910))) else (if q < 26756496 then (q == 26696453) else (if q < 26782108 then (q == 26756496) else (q == 26782108))))) else (if q < 27277484 then (if q < 27191394 then (if q < 26852263 then (q == 26784553) else (if q < 26984983 then (q == 26852263) else (q == 26984983))) else (if q < 27211369 then (q == 27191394) else (if q < 27242123 then (q == 27211369) else (q == 27242123)))) else (if q < 27352614 then (if q < 27286937 then (q == 27277484) else (if q < 27292167 then (q == 27286937) else (q == 27292167))) else (if q < 27420445 then (q == 27352614) else (if q < 27425468 then (q == 27420445) else (q == 27425468)))))))) else (if q < 28892122 then (if q < 28167469 then (if q < 27845030 then (if q < 27622698 then (if q < 27504031 then (if q < 27464257 then (q == 27443988) else (q == 27464257)) else (if q < 27514499 then (q == 27504031) else (if q < 27539727 then (q == 27514499) else (q == 27539727)))) else (if q < 27685298 then (if q < 27632156 then (q == 27622698) else (if q < 27684597 then (q == 27632156) else (q == 27684597))) else (if q < 27769462 then (q == 27685298) else (if q < 27799352 then (q == 27769462) else (q == 27799352))))) else (if q < 27968869 then (if q < 27959633 then (if q < 27855396 then (q == 27845030) else (if q < 27878939 then (q == 27855396) else (q == 27878939))) else (if q < 27964594 then (q == 27959633) else (if q < 27967039 then (q == 27964594) else (q == 27967039)))) else (if q < 28076672 then (if q < 28058527 then (q == 27968869) else (if q < 28064783 then (q == 28058527) else (q == 28064783))) else (if q < 28100149 then (q == 28076672) else (if q < 28101271 then (q == 28100149) else (q == 28101271)))))) else (if q < 28510699 then (if q < 28365002 then (if q < 28209973 then (if q < 28193490 then (q == 28167469) else (q == 28193490)) else (if q < 28287262 then (q == 28209973) else (if q < 28289872 then (q == 28287262) else (q == 28289872)))) else (if q < 28435735 then (if q < 28379691 then (q == 28365002) else (if q < 28432833 then (q == 28379691) else (q == 28432833))) else (if q < 28459278 then (q == 28435735) else (if q < 28459970 then (q == 28459278) else (q == 28459970))))) else (if q < 28806062 then (if q < 28696985 then (if q < 28602931 then (q == 28510699) else (if q < 28626474 then (q == 28602931) else (q == 28626474))) else (if q < 28722213 then (q == 28696985) else (if q < 28772942 then (q == 28722213) else (q == 28772942)))) else (if q < 28867784 then (if q < 28812318 then (q == 28806062) else (if q < 28848806 then (q == 28812318) else (q == 28848806))) else (if q < 28868362 then (q == 28867784) else (if q < 28891905 then (q == 28868362) else (q == 28891905))))))) else (if q < 29735179 then (if q < 29392459 then (if q < 29112537 then (if q < 28972021 then (if q < 28951948 then (q == 28892122) else (q == 28951948)) else (if q < 29027516 then (q == 28972021) else (if q < 29068792 then (q == 29027516) else (q == 29068792)))) else (if q < 29283757 then (if q < 29247269 then (q == 29112537) else (if q < 29259158 then (q == 29247269) else (q == 29259158))) else (if q < 29302552 then (q == 29283757) else (if q < 29375976 then (q == 29302552) else (q == 29375976))))) else (if q < 29523087 then (if q < 29472358 then (if q < 29448123 then (q == 29392459) else (if q < 29469748 then (q == 29448123) else (q == 29469748))) else (if q < 29481490 then (q == 29472358) else (if q < 29520477 then (q == 29481490) else (q == 29520477)))) else (if q < 29598308 then (if q < 29548066 then (q == 29523087) else (if q < 29558793 then (q == 29548066) else (q == 29558793))) else (if q < 29615319 then (q == 29598308) else (if q < 29652289 then (q == 29615319) else (q == 29652289)))))) else (if q < 30296723 then (if q < 30031292 then (if q < 29864096 then (if q < 29827608 then (q == 29735179) else (q == 29827608)) else (if q < 29880750 then (q == 29864096) else (if q < 29994804 then (q == 29880750) else (q == 29994804)))) else (if q < 30081180 then (if q < 30050848 then (q == 30031292) else (if q < 30074391 then (q == 30050848) else (q == 30074391))) else (if q < 30160481 then (q == 30081180) else (if q < 30251278 then (q == 30160481) else (q == 30251278))))) else (if q < 30422724 then (if q < 30331993 then (if q < 30304057 then (q == 30296723) else (if q < 30306328 then (q == 30304057) else (q == 30306328))) else (if q < 30334438 then (q == 30331993) else (if q < 30399824 then (q == 30334438) else (q == 30399824)))) else (if q < 30780794 then (if q < 30560454 then (q == 30422724) else (if q < 30663976 then (q == 30560454) else (q == 30663976))) else (if q < 30834775 then (q == 30780794) else (if q < 30842630 then (q == 30834775) else (q == 30842630))))))))))) else (if q < 48079450 then (if q < 38857555 then (if q < 34557655 then (if q < 32577687 then (if q < 31637621 then (if q < 31172869 then (if q < 30975931 then (if q < 30939012 then (if q < 30917665 then (q == 30890086) else (q == 30917665)) else (if q < 30967495 then (q == 30939012) else (if q < 30968394 then (q == 30967495) else (q == 30968394)))) else (if q < 31079528 then (if q < 31055830 then (q == 30975931) else (if q < 31063236 then (q == 31055830) else (q == 31063236))) else (if q < 31081973 then (q == 31079528) else (if q < 31170259 then (q == 31081973) else (q == 31170259))))) else (if q < 31479209 then (if q < 31319347 then (if q < 31263666 then (q == 31172869) else (q == 31263666)) else (if q < 31342967 then (q == 31319347) else (if q < 31415114 then (q == 31342967) else (q == 31415114)))) else (if q < 31565299 then (if q < 31486543 then (q == 31479209) else (if q < 31497105 then (q == 31486543) else (q == 31497105))) else (if q < 31582310 then (q == 31565299) else (if q < 31605210 then (q == 31582310) else (q == 31605210)))))) else (if q < 32149981 then (if q < 31847741 then (if q < 31751974 then (if q < 31715030 then (q == 31637621) else (q == 31715030)) else (if q < 31754245 then (q == 31751974) else (if q < 31827542 then (q == 31754245) else (q == 31827542)))) else (if q < 32048171 then (if q < 31855018 then (q == 31847741) else (if q < 31988319 then (q == 31855018) else (q == 31988319))) else (if q < 32066882 then (q == 32048171) else (if q < 32072572 then (q == 32066882) else (q == 32072572))))) else (if q < 32418247 then (if q < 32352745 then (if q < 32185549 then (q == 32149981) else (if q < 32247448 then (q == 32185549) else (q == 32247448))) else (if q < 32355355 then (q == 32352745) else (if q < 32362203 then (q == 32355355) else (q == 32362203)))) else (if q < 32527445 then (if q < 32441790 then (q == 32418247) else (if q < 32499509 then (q == 32441790) else (q == 32499509))) else (if q < 32529890 then (q == 32527445) else (if q < 32575077 then (q == 32529890) else (q == 32575077))))))) else (if q < 33590367 then (if q < 33051304 then (if q < 32820107 then (if q < 32679591 then (if q < 32618176 then (q == 32577687) else (q == 32618176)) else (if q < 32730320 then (q == 32679591) else (if q < 32747785 then (q == 32730320) else (q == 32747785)))) else (if q < 33010028 then (if q < 32897516 then (q == 32820107) else (if q < 32934460 then (q == 32897516) else (q == 32934460))) else (if q < 33022821 then (q == 33010028) else (if q < 33030227 then (q == 33022821) else (q == 33030227))))) else (if q < 33230657 then (if q < 33165782 then (if q < 33085538 then (q == 33051304) else (if q < 33162947 then (q == 33085538) else (q == 33162947))) else (if q < 33170484 then (q == 33165782) else (if q < 33189325 then (q == 33170484) else (q == 33189325)))) else (if q < 33430635 then (if q < 33259836 then (q == 33230657) else (if q < 33285064 then (q == 33259836) else (q == 33285064))) else (if q < 33514799 then (q == 33430635) else (if q < 33580914 then (q == 33514799) else (q == 33580914)))))) else (if q < 34022994 then (if q < 33800662 then (if q < 33757563 then (if q < 33681995 then (q == 33590367) else (q == 33681995)) else (if q < 33760173 then (q == 33757563) else (if q < 33798839 then (q == 33760173) else (q == 33798839)))) else (if q < 33846608 then (if q < 33810120 then (q == 33800662) else (if q < 33822009 then (q == 33810120) else (q == 33822009))) else (if q < 33938827 then (q == 33846608) else (if q < 33955310 then (q == 33938827) else (q == 33955310))))) else (if q < 34233790 then (if q < 34063692 then (if q < 34032599 then (q == 34022994) else (if q < 34035209 then (q == 34032599) else (q == 34035209))) else (if q < 34178170 then (q == 34063692) else (if q < 34182872 then (q == 34178170) else (q == 34182872)))) else (if q < 34352970 then (if q < 34268024 then (q == 34233790) else (if q < 34345433 then (q == 34268024) else (q == 34345433))) else (if q < 34380102 then (q == 34352970) else (if q < 34513403 then (q == 34380102) else (q == 34513403)))))))) else (if q < 36896755 then (if q < 35784920 then (if q < 35246178 then (if q < 34763400 then (if q < 34594143 then (if q < 34593302 then (q == 34557655) else (q == 34593302)) else (if q < 34613699 then (q == 34594143) else (if q < 34637242 then (q == 34613699) else (q == 34637242)))) else (if q < 34981325 then (if q < 34811227 then (q == 34763400) else (if q < 34814129 then (q == 34811227) else (q == 34814129))) else (if q < 35205480 then (q == 34981325) else (if q < 35226827 then (q == 35205480) else (q == 35226827))))) else (if q < 35480516 then (if q < 35365358 then (if q < 35246756 then (q == 35246178) else (if q < 35343645 then (q == 35246756) else (q == 35343645))) else (if q < 35397626 then (q == 35365358) else (if q < 35479617 then (q == 35397626) else (q == 35479617)))) else (if q < 35626087 then (if q < 35562588 then (q == 35480516) else (if q < 35620133 then (q == 35562588) else (q == 35620133))) else (if q < 35695889 then (q == 35626087) else (if q < 35775788 then (q == 35695889) else (q == 35775788)))))) else (if q < 36227152 then (if q < 36030683 then (if q < 35905818 then (if q < 35826517 then (q == 35784920) else (q == 35826517)) else (if q < 35955719 then (q == 35905818) else (if q < 35993713 then (q == 35955719) else (q == 35993713)))) else (if q < 36145161 then (if q < 36042060 then (q == 36030683) else (if q < 36049394 then (q == 36042060) else (q == 36049394))) else (if q < 36149863 then (q == 36145161) else (if q < 36168061 then (q == 36149863) else (q == 36168061))))) else (if q < 36635423 then (if q < 36429242 then (if q < 36259144 then (q == 36227152) else (if q < 36266681 then (q == 36259144) else (q == 36266681))) else (if q < 36463911 then (q == 36429242) else (if q < 36560293 then (q == 36463911) else (q == 36560293)))) else (if q < 36712832 then (if q < 36662103 then (q == 36635423) else (if q < 36703254 then (q == 36662103) else (q == 36703254))) else (if q < 36778218 then (q == 36712832) else (if q < 36802619 then (q == 36778218) else (q == 36802619))))))) else (if q < 37793508 then (if q < 37409638 then (if q < 37138205 then (if q < 36918206 then (if q < 36915596 then (q == 36896755) else (q == 36915596)) else (if q < 36967406 then (q == 36918206) else (if q < 37068050 then (q == 36967406) else (q == 37068050)))) else (if q < 37310636 then (if q < 37213169 then (q == 37138205) else (if q < 37242442 then (q == 37213169) else (q == 37242442))) else (if q < 37332349 then (q == 37310636) else (if q < 37382958 then (q == 37332349) else (q == 37382958))))) else (if q < 37563426 then (if q < 37460367 then (if q < 37441630 then (q == 37409638) else (if q < 37449167 then (q == 37441630) else (q == 37449167))) else (if q < 37476299 then (q == 37460367) else (if q < 37497311 then (q == 37476299) else (q == 37497311)))) else (if q < 37646397 then (if q < 37572879 then (q == 37563426) else (if q < 37593078 then (q == 37572879) else (q == 37593078))) else (if q < 37675069 then (q == 37646397) else (if q < 37742779 then (q == 37675069) else (q == 37742779)))))) else (if q < 38250536 then (if q < 37960704 then (if q < 37868729 then (if q < 37815585 then (q == 37793508) else (q == 37815585)) else (if q < 37885740 then (q == 37868729) else (if q < 37909143 then (q == 37885740) else (q == 37909143)))) else (if q < 38226135 then (if q < 38079241 then (q == 37960704) else (if q < 38151171 then (q == 38079241) else (q == 38151171))) else (if q < 38233672 then (q == 38226135) else (if q < 38244846 then (q == 38233672) else (q == 38244846))))) else (if q < 38495915 then (if q < 38323024 then (if q < 38310961 then (q == 38250536) else (if q < 38320414 then (q == 38310961) else (q == 38320414))) else (if q < 38362614 then (q == 38323024) else (if q < 38363513 then (q == 38362614) else (q == 38363513)))) else (if q < 38745912 then (if q < 38575814 then (q == 38495915) else (if q < 38658785 then (q == 38575814) else (q == 38658785))) else (if q < 38796641 then (q == 38745912) else (if q < 38830875 then (q == 38796641) else (q == 38830875))))))))) else (if q < 42881218 then (if q < 40848108 then (if q < 39767432 then (if q < 39326251 then (if q < 39051215 then (if q < 38908284 then (if q < 38881117 then (q == 38857555) else (q == 38881117)) else (if q < 38915821 then (q == 38908284) else (if q < 38998071 then (q == 38915821) else (q == 38998071)))) else (if q < 39243450 then (if q < 39091629 then (q == 39051215) else (if q < 39110149 then (q == 39091629) else (q == 39110149))) else (if q < 39246060 then (q == 39243450) else (if q < 39323349 then (q == 39246060) else (q == 39323349))))) else (if q < 39493447 then (if q < 39408621 then (if q < 39333657 then (q == 39326251) else (q == 39333657)) else (if q < 39416158 then (q == 39408621) else (if q < 39443290 then (q == 39416158) else (q == 39443290)))) else (if q < 39678401 then (if q < 39544176 then (q == 39493447) else (if q < 39545100 then (q == 39544176) else (q == 39545100))) else (if q < 39758300 then (q == 39678401) else (if q < 39758878 then (q == 39758300) else (q == 39758878)))))) else (if q < 40425936 then (if q < 39992952 then (if q < 39809029 then (if q < 39768331 then (q == 39767432) else (q == 39768331)) else (if q < 39876134 then (q == 39809029) else (if q < 39928209 then (q == 39876134) else (q == 39928209)))) else (if q < 40258740 then (if q < 40063603 then (q == 39992952) else (if q < 40125439 then (q == 40063603) else (q == 40125439))) else (if q < 40292635 then (q == 40258740) else (if q < 40338639 then (q == 40292635) else (q == 40338639))))) else (if q < 40556564 then (if q < 40505835 then (if q < 40428546 then (q == 40425936) else (if q < 40446423 then (q == 40428546) else (q == 40446423))) else (if q < 40514967 then (q == 40505835) else (if q < 40542805 then (q == 40514967) else (q == 40542805)))) else (if q < 40685766 then (if q < 40558066 then (q == 40556564) else (if q < 40625776 then (q == 40558066) else (q == 40625776))) else (if q < 40691367 then (q == 40685766) else (if q < 40771266 then (q == 40691367) else (q == 40771266))))))) else (if q < 41959943 then (if q < 41530257 then (if q < 41175438 then (if q < 40949918 then (if q < 40941364 then (q == 40848108) else (q == 40941364)) else (if q < 40992093 then (q == 40949918) else (if q < 41058620 then (q == 40992093) else (q == 41058620)))) else (if q < 41290340 then (if q < 41193958 then (q == 41175438) else (if q < 41224954 then (q == 41193958) else (q == 41224954))) else (if q < 41365470 then (q == 41290340) else (if q < 41458811 then (q == 41365470) else (q == 41458811))))) else (if q < 41776020 then (if q < 41701056 then (if q < 41628909 then (q == 41530257) else (if q < 41697453 then (q == 41628909) else (q == 41697453))) else (if q < 41725291 then (q == 41701056) else (if q < 41740552 then (q == 41725291) else (q == 41740552)))) else (if q < 41873853 then (if q < 41851241 then (q == 41776020) else (if q < 41868252 then (q == 41851241) else (q == 41868252))) else (if q < 41895200 then (q == 41873853) else (if q < 41953752 then (q == 41895200) else (q == 41953752)))))) else (if q < 42376444 then (if q < 42030594 then (if q < 41972489 then (if q < 41962884 then (q == 41959943) else (q == 41962884)) else (if q < 42004481 then (q == 41972489) else (if q < 42012018 then (q == 42004481) else (q == 42012018)))) else (if q < 42209248 then (if q < 42133683 then (q == 42030594) else (if q < 42206346 then (q == 42133683) else (q == 42206346))) else (if q < 42305630 then (q == 42209248) else (if q < 42334113 then (q == 42305630) else (q == 42334113))))) else (if q < 42641297 then (if q < 42472826 then (if q < 42448591 then (q == 42376444) else (if q < 42453293 then (q == 42448591) else (q == 42453293))) else (if q < 42523555 then (q == 42472826) else (if q < 42598776 then (q == 42523555) else (q == 42598776)))) else (if q < 42738257 then (if q < 42641875 then (q == 42641297) else (if q < 42642092 then (q == 42641875) else (q == 42642092))) else (if q < 42813387 then (q == 42738257) else (if q < 42863629 then (q == 42813387) else (q == 42863629)))))))) else (if q < 45068686 then (if q < 43971472 then (if q < 43425802 then (if q < 43145370 then (if q < 43033727 then (if q < 42972331 then (q == 42881218) else (q == 42972331)) else (if q < 43081648 then (q == 43033727) else (if q < 43142429 then (q == 43081648) else (q == 43142429)))) else (if q < 43316169 then (if q < 43221636 then (q == 43145370) else (if q < 43308763 then (q == 43221636) else (q == 43308763))) else (if q < 43388832 then (q == 43316169) else (if q < 43420406 then (q == 43388832) else (q == 43420406))))) else (if q < 43654263 then (if q < 43611164 then (if q < 43516599 then (q == 43425802) else (if q < 43560922 then (q == 43516599) else (q == 43560922))) else (if q < 43614066 then (q == 43611164) else (if q < 43635779 then (q == 43614066) else (q == 43635779)))) else (if q < 43824361 then (if q < 43654480 then (q == 43654263) else (if q < 43781262 then (q == 43654480) else (q == 43781262))) else (if q < 43896508 then (q == 43824361) else (if q < 43920743 then (q == 43896508) else (q == 43920743)))))) else (if q < 44321151 then (if q < 44063704 then (if q < 44046115 then (if q < 43979009 then (q == 43971472) else (q == 43979009)) else (if q < 44046693 then (q == 44046115) else (if q < 44056298 then (q == 44046693) else (q == 44056298)))) else (if q < 44173337 then (if q < 44107951 then (q == 44063704) else (if q < 44154817 then (q == 44107951) else (q == 44154817))) else (if q < 44241252 then (q == 44173337) else (if q < 44264134 then (q == 44241252) else (q == 44264134))))) else (if q < 44830620 then (if q < 44608288 then (if q < 44529565 then (q == 44321151) else (if q < 44537102 then (q == 44529565) else (q == 44537102))) else (if q < 44626454 then (q == 44608288) else (if q < 44793650 then (q == 44626454) else (q == 44793650)))) else (if q < 44988787 then (if q < 44836749 then (q == 44830620) else (if q < 44855486 then (q == 44836749) else (q == 44855486))) else (if q < 44991397 then (q == 44988787) else (if q < 45059081 then (q == 44991397) else (q == 45059081))))))) else (if q < 46516603 then (if q < 45719588 then (if q < 45512769 then (if q < 45229179 then (if q < 45188627 then (q == 45068686) else (q == 45188627)) else (if q < 45355823 then (q == 45229179) else (if q < 45504215 then (q == 45355823) else (q == 45504215)))) else (if q < 45621254 then (if q < 45549490 then (q == 45512769) else (if q < 45578155 then (q == 45549490) else (q == 45578155))) else (if q < 45621471 then (q == 45621254) else (if q < 45712051 then (q == 45621471) else (q == 45712051))))) else (if q < 46260304 then (if q < 46179564 then (if q < 45738289 then (q == 45719588) else (if q < 46013106 then (q == 45738289) else (q == 46013106))) else (if q < 46191760 then (q == 46179564) else (if q < 46241567 then (q == 46191760) else (q == 46241567)))) else (if q < 46431103 then (if q < 46288142 then (q == 46260304) else (if q < 46303403 then (q == 46288142) else (q == 46303403))) else (if q < 46435805 then (q == 46431103) else (if q < 46436704 then (q == 46435805) else (q == 46436704)))))) else (if q < 47204148 then (if q < 46846235 then (if q < 46731976 then (if q < 46593445 then (q == 46516603) else (q == 46593445)) else (if q < 46760641 then (q == 46731976) else (if q < 46803740 then (q == 46760641) else (q == 46803740)))) else (if q < 47035677 then (if q < 46939295 then (q == 46846235) else (if q < 47026072 then (q == 46939295) else (q == 47026072))) else (if q < 47064160 then (q == 47035677) else (if q < 47183340 then (q == 47064160) else (q == 47183340))))) else (if q < 47705280 then (if q < 47593770 then (if q < 47362050 then (q == 47204148) else (if q < 47516481 then (q == 47362050) else (q == 47516481))) else (if q < 47596578 then (q == 47593770) else (if q < 47618291 then (q == 47596578) else (q == 47618291)))) else (if q < 47932842 then (if q < 47708221 then (q == 47705280) else (if q < 47879020 then (q == 47708221) else (q == 47879020))) else (if q < 47951683 then (q == 47932842) else (if q < 48028721 then (q == 47951683) else (q == 48028721)))))))))) else (if q < 61199062 then (if q < 53428371 then (if q < 50714488 then (if q < 49267149 then (if q < 48608966 then (if q < 48344113 then (if q < 48208558 then (if q < 48198630 then (q == 48079450) else (q == 48198630)) else (if q < 48246646 then (q == 48208558) else (if q < 48263373 then (q == 48246646) else (q == 48263373)))) else (if q < 48483594 then (if q < 48365826 then (q == 48344113) else (if q < 48387212 then (q == 48365826) else (q == 48387212))) else (if q < 48512077 then (q == 48483594) else (if q < 48519614 then (q == 48512077) else (q == 48519614))))) else (if q < 48776256 then (if q < 48631257 then (if q < 48626555 then (q == 48608966) else (q == 48626555)) else (if q < 48698967 then (q == 48631257) else (if q < 48717668 then (q == 48698967) else (q == 48717668)))) else (if q < 49115328 then (if q < 48826985 then (q == 48776256) else (if q < 49041687 then (q == 48826985) else (q == 49041687))) else (if q < 49171139 then (q == 49115328) else (if q < 49259612 then (q == 49171139) else (q == 49259612)))))) else (if q < 49899833 then (if q < 49532002 then (if q < 49356501 then (if q < 49275761 then (q == 49267149) else (q == 49275761)) else (if q < 49399600 then (q == 49356501) else (if q < 49445859 then (q == 49399600) else (q == 49445859)))) else (if q < 49729232 then (if q < 49694563 then (q == 49532002) else (if q < 49702100 then (q == 49694563) else (q == 49702100))) else (if q < 49792030 then (q == 49729232) else (if q < 49813743 then (q == 49792030) else (q == 49813743))))) else (if q < 50282439 then (if q < 50224173 then (if q < 49918674 then (q == 49899833) else (if q < 50162076 then (q == 49918674) else (q == 50162076))) else (if q < 50274902 then (q == 50224173) else (if q < 50279537 then (q == 50274902) else (q == 50279537)))) else (if q < 50458247 then (if q < 50442098 then (q == 50282439) else (if q < 50449635 then (q == 50442098) else (q == 50449635))) else (if q < 50476767 then (q == 50458247) else (if q < 50575957 then (q == 50476767) else (q == 50575957))))))) else (if q < 52094707 then (if q < 51344562 then (if q < 50912221 then (if q < 50804418 then (if q < 50715066 then (q == 50714488) else (q == 50715066)) else (if q < 50909611 then (q == 50804418) else (if q < 50911718 then (q == 50909611) else (q == 50911718)))) else (if q < 51242752 then (if q < 51082319 then (q == 50912221) else (if q < 51134050 then (q == 51082319) else (q == 51134050))) else (if q < 51294827 then (q == 51242752) else (if q < 51323492 then (q == 51294827) else (q == 51323492))))) else (if q < 51727454 then (if q < 51498993 then (if q < 51366591 then (q == 51344562) else (if q < 51462023 then (q == 51366591) else (q == 51462023))) else (if q < 51576282 then (q == 51498993) else (if q < 51659253 then (q == 51576282) else (q == 51659253)))) else (if q < 51924684 then (if q < 51881585 then (q == 51727454) else (if q < 51897552 then (q == 51881585) else (q == 51897552))) else (if q < 51924901 then (q == 51924684) else (if q < 52092097 then (q == 51924901) else (q == 52092097)))))) else (if q < 52809497 then (if q < 52357528 then (if q < 52245885 then (if q < 52181142 then (q == 52094707) else (q == 52181142)) else (if q < 52246528 then (q == 52245885) else (if q < 52316536 then (q == 52246528) else (q == 52316536)))) else (if q < 52681479 then (if q < 52425238 then (q == 52357528) else (if q < 52591572 then (q == 52425238) else (q == 52591572))) else (if q < 52758768 then (q == 52681479) else (if q < 52771409 then (q == 52758768) else (q == 52771409))))) else (if q < 53064071 then (if q < 52993420 then (if q < 52909940 then (q == 52809497) else (if q < 52928677 then (q == 52909940) else (q == 52928677))) else (if q < 52996030 then (q == 52993420) else (if q < 53024199 then (q == 52996030) else (q == 53024199)))) else (if q < 53261818 then (if q < 53107170 then (q == 53064071) else (if q < 53258273 then (q == 53107170) else (q == 53258273))) else (if q < 53329502 then (q == 53261818) else (if q < 53339107 then (q == 53329502) else (q == 53339107)))))))) else (if q < 56988089 then (if q < 55021098 then (if q < 54257414 then (if q < 53771734 then (if q < 53540014 then (if q < 53429014 then (q == 53428371) else (q == 53429014)) else (if q < 53678179 then (q == 53540014) else (if q < 53694445 then (q == 53678179) else (q == 53694445)))) else (if q < 54175906 then (if q < 54005808 then (q == 53771734) else (if q < 54008710 then (q == 54005808) else (q == 54008710))) else (if q < 54178516 then (q == 54175906) else (if q < 54206685 then (q == 54178516) else (q == 54206685))))) else (if q < 54511988 then (if q < 54440759 then (if q < 54264951 then (q == 54257414) else (if q < 54376594 then (q == 54264951) else (q == 54376594))) else (if q < 54441337 then (q == 54440759) else (if q < 54459279 then (q == 54441337) else (q == 54459279)))) else (if q < 54954220 then (if q < 54787024 then (q == 54511988) else (if q < 54876931 then (q == 54787024) else (q == 54876931))) else (if q < 55004949 then (q == 54954220) else (if q < 55012486 then (q == 55004949) else (q == 55012486)))))) else (if q < 55907413 then (if q < 55474569 then (if q < 55225264 then (if q < 55188294 then (q == 55021098) else (q == 55188294)) else (if q < 55277339 then (q == 55225264) else (if q < 55453725 then (q == 55277339) else (q == 55453725)))) else (if q < 55645170 then (if q < 55623823 then (q == 55474569) else (if q < 55641765 then (q == 55623823) else (q == 55641765))) else (if q < 55864097 then (q == 55645170) else (if q < 55907196 then (q == 55864097) else (q == 55907196))))) else (if q < 56460403 then (if q < 56203263 then (if q < 55972799 then (q == 55907413) else (if q < 56024874 then (q == 55972799) else (q == 56024874))) else (if q < 56222104 then (q == 56203263) else (if q < 56407750 then (q == 56222104) else (q == 56407750)))) else (if q < 56654948 then (if q < 56636211 then (q == 56460403) else (if q < 56654731 then (q == 56636211) else (q == 56654731))) else (if q < 56657558 then (q == 56654948) else (if q < 56879387 then (q == 56657558) else (q == 56879387))))))) else (if q < 58738757 then (if q < 57626922 then (if q < 57244330 then (if q < 57089682 then (if q < 57046583 then (q == 56988089) else (q == 57046583)) else (if q < 57155285 then (q == 57089682) else (if q < 57215651 then (q == 57155285) else (q == 57215651)))) else (if q < 57385749 then (if q < 57312014 then (q == 57244330) else (if q < 57321619 then (q == 57312014) else (q == 57321619))) else (if q < 57420716 then (q == 57385749) else (if q < 57472791 then (q == 57420716) else (q == 57472791))))) else (if q < 58059549 then (if q < 57837217 then (if q < 57670021 then (q == 57626922) else (if q < 57802423 then (q == 57670021) else (q == 57802423))) else (if q < 57991222 then (q == 57837217) else (if q < 57991865 then (q == 57991222) else (q == 57991865)))) else (if q < 58494500 then (if q < 58102865 then (q == 58059549) else (if q < 58398137 then (q == 58102865) else (q == 58398137))) else (if q < 58549958 then (q == 58494500) else (if q < 58603202 then (q == 58549958) else (q == 58603202)))))) else (if q < 59732444 then (if q < 59074839 then (if q < 58769536 then (if q < 58741367 then (q == 58738757) else (q == 58741367)) else (if q < 58984909 then (q == 58769536) else (if q < 59003610 then (q == 58984909) else (q == 59003610)))) else (if q < 59299460 then (if q < 59182642 then (q == 59074839) else (if q < 59242035 then (q == 59182642) else (q == 59242035))) else (if q < 59439782 then (q == 59299460) else (if q < 59517071 then (q == 59439782) else (q == 59517071))))) else (if q < 60365128 then (if q < 60185775 then (if q < 59751145 then (q == 59732444) else (if q < 59997875 then (q == 59751145) else (q == 59997875))) else (if q < 60186674 then (q == 60185775) else (if q < 60204616 then (q == 60186674) else (q == 60204616)))) else (if q < 60970601 then (if q < 60481946 then (q == 60365128) else (if q < 60933310 then (q == 60481946) else (q == 60933310))) else (if q < 61180361 then (q == 60970601) else (if q < 61198163 then (q == 61180361) else (q == 61198163))))))))) else (if q < 70994300 then (if q < 65211993 then (if q < 63166053 then (if q < 62278839 then (if q < 61652533 then (if q < 61368261 then (if q < 61266451 then (q == 61199062) else (q == 61266451)) else (if q < 61528694 then (q == 61368261) else (if q < 61609434 then (q == 61528694) else (q == 61609434)))) else (if q < 61948600 then (if q < 61718136 then (q == 61652533) else (if q < 61945698 then (q == 61718136) else (q == 61945698))) else (if q < 62115796 then (q == 61948600) else (if q < 62276229 then (q == 62115796) else (q == 62276229))))) else (if q < 62532470 then (if q < 62381227 then (if q < 62380649 then (q == 62278839) else (q == 62380649)) else (if q < 62400068 then (q == 62381227) else (if q < 62448937 then (q == 62400068) else (q == 62448937)))) else (if q < 63057351 then (if q < 62711180 then (q == 62532470) else (if q < 62960988 then (q == 62711180) else (q == 62960988))) else (if q < 63128184 then (q == 63057351) else (if q < 63165154 then (q == 63128184) else (q == 63165154)))))) else (if q < 63980387 then (if q < 63547760 then (if q < 63393615 then (if q < 63281972 then (q == 63166053) else (q == 63281972)) else (if q < 63458715 then (q == 63393615) else (if q < 63461325 then (q == 63458715) else (q == 63461325)))) else (if q < 63724146 then (if q < 63563713 then (q == 63547760) else (if q < 63714956 then (q == 63563713) else (q == 63714956))) else (if q < 63804886 then (q == 63724146) else (if q < 63912689 then (q == 63804886) else (q == 63912689))))) else (if q < 64727922 then (if q < 64347640 then (if q < 64029507 then (q == 63980387) else (if q < 64295295 then (q == 64029507) else (q == 64295295))) else (if q < 64464458 then (q == 64347640) else (if q < 64576101 then (q == 64464458) else (q == 64576101)))) else (if q < 65044797 then (if q < 64906632 then (q == 64727922) else (if q < 64927979 then (q == 64906632) else (q == 64927979))) else (if q < 65095175 then (q == 65044797) else (if q < 65162873 then (q == 65095175) else (q == 65162873))))))) else (if q < 67706658 then (if q < 66543092 then (if q < 65910408 then (if q < 65360606 then (if q < 65248963 then (q == 65211993) else (q == 65248963)) else (if q < 65477424 then (q == 65360606) else (if q < 65743212 then (q == 65477424) else (q == 65743212)))) else (if q < 66258741 then (if q < 65931112 then (q == 65910408) else (if q < 65996498 then (q == 65931112) else (q == 65996498))) else (if q < 66261351 then (q == 66258741) else (if q < 66431449 then (q == 66261351) else (q == 66431449))))) else (if q < 67178984 then (if q < 66943500 then (if q < 66659910 then (q == 66543092) else (if q < 66678647 then (q == 66659910) else (q == 66678647))) else (if q < 67008886 then (q == 66943500) else (if q < 67011788 then (q == 67008886) else (q == 67011788)))) else (if q < 67443837 then (if q < 67274031 then (q == 67178984) else (if q < 67441227 then (q == 67274031) else (q == 67441227))) else (if q < 67444415 then (q == 67443837) else (if q < 67691035 then (q == 67444415) else (q == 67691035)))))) else (if q < 69027309 then (if q < 68277807 then (if q < 68024176 then (if q < 68021566 then (q == 67706658) else (q == 68021566)) else (if q < 68126564 then (q == 68024176) else (if q < 68191372 then (q == 68126564) else (q == 68191372)))) else (if q < 68626901 then (if q < 68454193 then (q == 68277807) else (if q < 68456803 then (q == 68454193) else (q == 68456803))) else (if q < 68889144 then (q == 68626901) else (if q < 68910491 then (q == 68889144) else (q == 68910491))))) else (if q < 69658026 then (if q < 69469483 then (if q < 69138952 then (q == 69027309) else (if q < 69468584 then (q == 69138952) else (q == 69468584))) else (if q < 69636679 then (q == 69469483) else (if q < 69639289 then (q == 69636679) else (q == 69639289)))) else (if q < 70216119 then (if q < 69725724 then (q == 69658026) else (if q < 69774844 then (q == 69725724) else (q == 69774844))) else (if q < 70473259 then (q == 70216119) else (if q < 70651070 then (q == 70473259) else (q == 70651070)))))))) else (if q < 78045265 then (if q < 74494802 then (if q < 72734879 then (if q < 71664036 then (if q < 71222761 then (if q < 71105943 then (q == 70994300) else (q == 71105943)) else (if q < 71398605 then (q == 71222761) else (if q < 71552393 then (q == 71398605) else (q == 71552393)))) else (if q < 72006688 then (if q < 71741835 then (q == 71664036) else (if q < 72004078 then (q == 71741835) else (q == 72004078))) else (if q < 72299928 then (q == 72006688) else (if q < 72564781 then (q == 72299928) else (q == 72564781))))) else (if q < 73482414 then (if q < 73189752 then (if q < 72754223 then (q == 72734879) else (if q < 72846522 then (q == 72754223) else (q == 72846522))) else (if q < 73312316 then (q == 73189752) else (if q < 73451995 then (q == 73312316) else (q == 73451995)))) else (if q < 74198631 then (if q < 73747267 then (q == 73482414) else (if q < 73747845 then (q == 73747267) else (q == 73747845))) else (if q < 74199530 then (q == 74198631) else (if q < 74202140 then (q == 74199530) else (q == 74202140)))))) else (if q < 76282440 then (if q < 75279307 then (if q < 74760233 then (if q < 74531772 then (q == 74494802) else (q == 74531772)) else (if q < 74930331 then (q == 74760233) else (if q < 75213921 then (q == 74930331) else (q == 75213921)))) else (if q < 75714258 then (if q < 75381117 then (q == 75279307) else (if q < 75646548 then (q == 75381117) else (q == 75646548))) else (if q < 75942719 then (q == 75714258) else (if q < 75961456 then (q == 75942719) else (q == 75961456))))) else (if q < 77297730 then (if q < 76727224 then (if q < 76394083 then (q == 76282440) else (if q < 76461793 then (q == 76394083) else (q == 76461793))) else (if q < 76829034 then (q == 76727224) else (if q < 77294828 then (q == 76829034) else (q == 77294828)))) else (if q < 77576569 then (if q < 77409373 then (q == 77297730) else (if q < 77464926 then (q == 77409373) else (q == 77464926))) else (if q < 77730357 then (q == 77576569) else (if q < 77909710 then (q == 77730357) else (q == 77909710))))))) else (if q < 82139420 then (if q < 79925231 then (if q < 78912843 then (if q < 78477314 then (if q < 78310118 then (q == 78045265) else (q == 78310118)) else (if q < 78477892 then (q == 78477314) else (if q < 78742745 then (q == 78477892) else (q == 78742745)))) else (if q < 79490280 then (if q < 79057653 then (q == 78912843) else (if q < 79261819 then (q == 79057653) else (q == 79261819))) else (if q < 79493182 then (q == 79490280) else (if q < 79660378 then (q == 79493182) else (q == 79660378))))) else (if q < 80709736 then (if q < 80444305 then (if q < 79943968 then (q == 79925231) else (if q < 80277109 then (q == 79943968) else (q == 80277109))) else (if q < 80505570 then (q == 80444305) else (if q < 80672766 then (q == 80505570) else (q == 80672766)))) else (if q < 81457271 then (if q < 81024644 then (q == 80709736) else (if q < 81391885 then (q == 81024644) else (q == 81391885))) else (if q < 81892222 then (q == 81457271) else (if q < 82027777 then (q == 81892222) else (q == 82027777)))))) else (if q < 86747735 then (if q < 84223229 then (if q < 82639757 then (if q < 82472561 then (q == 82139420) else (q == 82472561)) else (if q < 83040165 then (q == 82639757) else (if q < 83475694 then (q == 83040165) else (q == 83475694)))) else (if q < 85235617 then (if q < 84488082 then (q == 84223229) else (if q < 85007156 then (q == 84488082) else (q == 85007156))) else (if q < 85565249 then (q == 85235617) else (if q < 86455073 then (q == 85565249) else (q == 86455073))))) else (if q < 91310586 then (if q < 87760701 then (if q < 87013166 then (q == 86747735) else (if q < 87202608 then (q == 87013166) else (q == 87202608))) else (if q < 88195652 then (q == 87760701) else (if q < 88943187 then (q == 88195652) else (q == 88943187)))) else (if q < 92925699 then (if q < 91743213 then (q == 91310586) else (if q < 92758503 then (q == 91743213) else (q == 92758503))) else (if q < 93506038 then (q == 92925699) else (if q < 97488550 then (q == 93506038) else (q == 97488550))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up3 : scan (rejectedDemand queries 239717577 6834750 hit3) (upCost.drop 0) 3 100469156 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk0 : scan (hit3) (downCost.drop 19) 2 97488550 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk1 : scan (hit3) (downCost.drop 19) 1 77956597 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk2 : scan (hit3) (downCost.drop 18) 2 97488550 0 = false := by
  change scan (hit3) (19531953 :: downCost.drop 19) 2 97488550 0 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 19) 2 97488550 0
    (by decide) (by decide) down3Chunk0 down3Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk3 : scan (hit3) (downCost.drop 18) 1 78256116 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk4 : scan (hit3) (downCost.drop 17) 2 97488550 0 = false := by
  change scan (hit3) (19232434 :: downCost.drop 18) 2 97488550 0 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 18) 2 97488550 0
    (by decide) (by decide) down3Chunk2 down3Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk5 : scan (hit3) (downCost.drop 17) 1 78747569 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk6 : scan (hit3) (downCost.drop 16) 2 97488550 0 = false := by
  change scan (hit3) (18740981 :: downCost.drop 17) 2 97488550 0 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 17) 2 97488550 0
    (by decide) (by decide) down3Chunk4 down3Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk7 : scan (hit3) (downCost.drop 16) 1 79292905 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk8 : scan (hit3) (downCost.drop 15) 2 97488550 0 = false := by
  change scan (hit3) (18195645 :: downCost.drop 16) 2 97488550 0 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 16) 2 97488550 0
    (by decide) (by decide) down3Chunk6 down3Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk9 : scan (hit3) (downCost.drop 15) 1 79487311 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk10 : scan (hit3) (downCost.drop 14) 2 97488550 0 = false := by
  change scan (hit3) (18001239 :: downCost.drop 15) 2 97488550 0 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 15) 2 97488550 0
    (by decide) (by decide) down3Chunk8 down3Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk11 : scan (hit3) (downCost.drop 14) 1 80560562 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk12 : scan (hit3) (downCost.drop 13) 2 97488550 0 = false := by
  change scan (hit3) (16927988 :: downCost.drop 14) 2 97488550 0 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 14) 2 97488550 0
    (by decide) (by decide) down3Chunk10 down3Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk13 : scan (hit3) (downCost.drop 13) 1 80796498 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk14 : scan (hit3) (downCost.drop 12) 2 97488550 0 = false := by
  change scan (hit3) (16692052 :: downCost.drop 13) 2 97488550 0 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 13) 2 97488550 0
    (by decide) (by decide) down3Chunk12 down3Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk15 : scan (hit3) (downCost.drop 12) 1 81290875 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk16 : scan (hit3) (downCost.drop 11) 2 97488550 0 = false := by
  change scan (hit3) (16197675 :: downCost.drop 12) 2 97488550 0 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 12) 2 97488550 0
    (by decide) (by decide) down3Chunk14 down3Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk17 : scan (hit3) (downCost.drop 11) 1 81549628 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk18 : scan (hit3) (downCost.drop 10) 2 97488550 0 = false := by
  change scan (hit3) (15938922 :: downCost.drop 11) 2 97488550 0 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 11) 2 97488550 0
    (by decide) (by decide) down3Chunk16 down3Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk19 : scan (hit3) (downCost.drop 10) 1 83274129 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk20 : scan (hit3) (downCost.drop 9) 2 97488550 0 = false := by
  change scan (hit3) (14214421 :: downCost.drop 10) 2 97488550 0 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 10) 2 97488550 0
    (by decide) (by decide) down3Chunk18 down3Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk21 : scan (hit3) (downCost.drop 9) 1 85319354 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk22 : scan (hit3) (downCost.drop 8) 2 97488550 0 = false := by
  change scan (hit3) (12169196 :: downCost.drop 9) 2 97488550 0 = false
  exact scan_reassemble (hit3) 12169196 (downCost.drop 9) 2 97488550 0
    (by decide) (by decide) down3Chunk20 down3Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk23 : scan (hit3) (downCost.drop 8) 1 86078789 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk24 : scan (hit3) (downCost.drop 7) 2 97488550 0 = false := by
  change scan (hit3) (11409761 :: downCost.drop 8) 2 97488550 0 = false
  exact scan_reassemble (hit3) 11409761 (downCost.drop 8) 2 97488550 0
    (by decide) (by decide) down3Chunk22 down3Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk25 : scan (hit3) (downCost.drop 7) 1 86473875 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk26 : scan (hit3) (downCost.drop 6) 2 97488550 0 = false := by
  change scan (hit3) (11014675 :: downCost.drop 7) 2 97488550 0 = false
  exact scan_reassemble (hit3) 11014675 (downCost.drop 7) 2 97488550 0
    (by decide) (by decide) down3Chunk24 down3Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk27 : scan (hit3) (downCost.drop 6) 1 87295696 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk28 : scan (hit3) (downCost.drop 5) 2 97488550 0 = false := by
  change scan (hit3) (10192854 :: downCost.drop 6) 2 97488550 0 = false
  exact scan_reassemble (hit3) 10192854 (downCost.drop 6) 2 97488550 0
    (by decide) (by decide) down3Chunk26 down3Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk29 : scan (hit3) (downCost.drop 5) 1 88610334 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk30 : scan (hit3) (downCost.drop 4) 2 97488550 0 = false := by
  change scan (hit3) (8878216 :: downCost.drop 5) 2 97488550 0 = false
  exact scan_reassemble (hit3) 8878216 (downCost.drop 5) 2 97488550 0
    (by decide) (by decide) down3Chunk28 down3Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk31 : scan (hit3) (downCost.drop 4) 1 89071142 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk32 : scan (hit3) (downCost.drop 3) 2 97488550 0 = false := by
  change scan (hit3) (8417408 :: downCost.drop 4) 2 97488550 0 = false
  exact scan_reassemble (hit3) 8417408 (downCost.drop 4) 2 97488550 0
    (by decide) (by decide) down3Chunk30 down3Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk33 : scan (hit3) (downCost.drop 3) 1 91553323 5935227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk34 : scan (hit3) (downCost.drop 2) 2 97488550 0 = false := by
  change scan (hit3) (5935227 :: downCost.drop 3) 2 97488550 0 = false
  exact scan_reassemble (hit3) 5935227 (downCost.drop 3) 2 97488550 0
    (by decide) (by decide) down3Chunk32 down3Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk35 : scan (hit3) (downCost.drop 2) 1 93192258 4296292 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk36 : scan (hit3) (downCost.drop 1) 2 97488550 0 = false := by
  change scan (hit3) (4296292 :: downCost.drop 2) 2 97488550 0 = false
  exact scan_reassemble (hit3) 4296292 (downCost.drop 2) 2 97488550 0
    (by decide) (by decide) down3Chunk34 down3Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk37 : scan (hit3) (downCost.drop 1) 1 94950092 2538458 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3 : scan (hit3) (downCost.drop 0) 2 97488550 0 = false := by
  change scan (hit3) (2538458 :: downCost.drop 1) 2 97488550 0 = false
  exact scan_reassemble (hit3) 2538458 (downCost.drop 1) 2 97488550 0
    (by decide) (by decide) down3Chunk36 down3Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=3) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239717577 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239717577 107303906 2 3 6834750 9815356 downCost upCost queries hit3 downOrder upOrder qBound
  · exact floor ([2538458,4296292] : List ℕ).toFinset downCost.toFinset 2 4296292 6834750
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2057329,3505246,4252781] : List ℕ).toFinset upCost.toFinset 3 4252781 9815356
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up3
  · simpa only [List.drop_zero] using down3
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=3 := by omega
  exact row3 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := SparseExchangePoints.answer
