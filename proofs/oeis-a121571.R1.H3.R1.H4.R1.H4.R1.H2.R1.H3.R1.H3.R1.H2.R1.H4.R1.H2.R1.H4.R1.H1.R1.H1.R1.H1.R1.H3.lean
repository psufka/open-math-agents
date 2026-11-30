import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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



private def downCost : List ℕ := [8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 245652804+101368679 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 27315631 then (if q < 21851392 then (if q < 19558028 then (if q < 18473454 then (if q < 17804750 then (if q < 17570990 then (if q < 17474219 then (if q < 17394320 then (if q < 17362576 then (q == 17352971) else (if q < 17369982 then (q == 17362576) else (q == 17369982))) else (if q < 17396930 then (q == 17394320) else (if q < 17461673 then (q == 17396930) else (q == 17461673)))) else (if q < 17529714 then (if q < 17479615 then (q == 17474219) else (if q < 17482517 then (q == 17479615) else (q == 17482517))) else (if q < 17551061 then (if q < 17532324 then (q == 17529714) else (q == 17532324)) else (if q < 17570412 then (q == 17551061) else (q == 17570412))))) else (if q < 17710978 then (if q < 17649713 then (if q < 17594160 then (q == 17570990) else (if q < 17618759 then (q == 17594160) else (q == 17618759))) else (if q < 17667879 then (q == 17649713) else (if q < 17689592 then (q == 17667879) else (q == 17689592)))) else (if q < 17727461 then (if q < 17721860 then (q == 17710978) else (if q < 17726562 then (q == 17721860) else (q == 17726562))) else (if q < 17785955 then (if q < 17761356 then (q == 17727461) else (q == 17761356)) else (if q < 17803851 then (q == 17785955) else (q == 17803851)))))) else (if q < 18005941 then (if q < 17894657 then (if q < 17843380 then (if q < 17807360 then (q == 17804750) else (if q < 17835843 then (q == 17807360) else (q == 17835843))) else (if q < 17872045 then (q == 17843380) else (if q < 17878174 then (q == 17872045) else (q == 17878174)))) else (if q < 17950321 then (if q < 17915144 then (q == 17894657) else (if q < 17915361 then (q == 17915144) else (q == 17915361))) else (if q < 17974556 then (if q < 17955023 then (q == 17950321) else (q == 17955023)) else (if q < 17983688 then (q == 17974556) else (q == 17983688))))) else (if q < 18154487 then (if q < 18060991 then (if q < 18025285 then (q == 18005941) else (if q < 18032822 then (q == 18025285) else (q == 18032822))) else (if q < 18125121 then (if q < 18100506 then (q == 18060991) else (q == 18100506)) else (if q < 18143822 then (q == 18125121) else (q == 18143822)))) else (if q < 18295065 then (if q < 18161764 then (q == 18154487) else (if q < 18230052 then (q == 18161764) else (q == 18230052))) else (if q < 18366294 then (if q < 18354917 then (q == 18295065) else (q == 18354917)) else (if q < 18418639 then (q == 18366294) else (q == 18418639))))))) else (if q < 18998978 then (if q < 18693675 then (if q < 18583378 then (if q < 18494905 then (if q < 18474097 then (q == 18473454) else (if q < 18492295 then (q == 18474097) else (q == 18492295))) else (if q < 18535457 then (q == 18494905) else (if q < 18554194 then (q == 18535457) else (q == 18554194)))) else (if q < 18644159 then (if q < 18590915 then (q == 18583378) else (if q < 18597293 then (q == 18590915) else (q == 18597293))) else (if q < 18662679 then (if q < 18662101 then (q == 18644159) else (q == 18662101)) else (if q < 18662896 then (q == 18662679) else (q == 18662896))))) else (if q < 18884433 then (if q < 18810493 then (if q < 18730594 then (q == 18693675) else (if q < 18753476 then (q == 18730594) else (q == 18753476))) else (if q < 18834191 then (q == 18810493) else (if q < 18836636 then (q == 18834191) else (q == 18836636)))) else (if q < 18924922 then (if q < 18887335 then (q == 18884433) else (if q < 18909048 then (q == 18887335) else (q == 18909048))) else (if q < 18927749 then (if q < 18927532 then (q == 18924922) else (q == 18927532)) else (if q < 18986337 then (q == 18927749) else (q == 18986337)))))) else (if q < 19251768 then (if q < 19115796 then (if q < 19037066 then (if q < 19018329 then (q == 18998978) else (if q < 19025866 then (q == 19018329) else (q == 19025866))) else (if q < 19054531 then (q == 19037066) else (if q < 19097630 then (q == 19054531) else (q == 19097630)))) else (if q < 19169777 then (if q < 19137509 then (q == 19115796) else (if q < 19166174 then (q == 19137509) else (q == 19166174))) else (if q < 19223599 then (if q < 19220989 then (q == 19169777) else (q == 19220989)) else (if q < 19242440 then (q == 19223599) else (q == 19242440))))) else (if q < 19441210 then (if q < 19329567 then (if q < 19282992 then (q == 19251768) else (if q < 19319962 then (q == 19282992) else (q == 19319962))) else (if q < 19344828 then (if q < 19336973 then (q == 19329567) else (q == 19336973)) else (if q < 19392284 then (q == 19344828) else (q == 19392284)))) else (if q < 19478129 then (if q < 19469693 then (q == 19441210) else (if q < 19477230 then (q == 19469693) else (q == 19477230))) else (if q < 19485842 then (if q < 19480739 then (q == 19478129) else (q == 19480739)) else (if q < 19537403 then (q == 19485842) else (q == 19537403)))))))) else (if q < 20668906 then (if q < 20067497 then (if q < 19810371 then (if q < 19675067 then (if q < 19634870 then (if q < 19566582 then (q == 19558028) else (if q < 19609681 then (q == 19566582) else (q == 19609681))) else (if q < 19655940 then (q == 19634870) else (if q < 19656583 then (q == 19655940) else (q == 19656583)))) else (if q < 19742982 then (if q < 19675284 then (q == 19675067) else (if q < 19677969 then (q == 19675284) else (q == 19677969))) else (if q < 19773401 then (if q < 19765864 then (q == 19742982) else (q == 19765864)) else (if q < 19802834 then (q == 19773401) else (q == 19802834))))) else (if q < 19917312 then (if q < 19887660 then (if q < 19821545 then (q == 19810371) else (if q < 19845165 then (q == 19821545) else (q == 19845165))) else (if q < 19897113 then (q == 19887660) else (if q < 19899723 then (q == 19897113) else (q == 19899723)))) else (if q < 19999303 then (if q < 19922014 then (q == 19917312) else (if q < 19940212 then (q == 19922014) else (q == 19940212))) else (if q < 20038832 then (if q < 20002111 then (q == 19999303) else (q == 20002111)) else (if q < 20066919 then (q == 20038832) else (q == 20066919)))))) else (if q < 20406085 then (if q < 20245573 then (if q < 20110813 then (if q < 20107408 then (q == 20067497) else (if q < 20110018 then (q == 20107408) else (q == 20110018))) else (if q < 20128755 then (q == 20110813) else (if q < 20233377 then (q == 20128755) else (q == 20233377)))) else (if q < 20332350 then (if q < 20262056 then (q == 20245573) else (if q < 20329740 then (q == 20262056) else (q == 20329740))) else (if q < 20357216 then (if q < 20341955 then (q == 20332350) else (q == 20341955)) else (if q < 20403475 then (q == 20357216) else (q == 20403475))))) else (if q < 20550369 then (if q < 20489618 then (if q < 20434254 then (q == 20406085) else (if q < 20484983 then (q == 20434254) else (q == 20484983))) else (if q < 20492520 then (if q < 20490517 then (q == 20489618) else (q == 20490517)) else (if q < 20502448 then (q == 20492520) else (q == 20502448)))) else (if q < 20647258 then (if q < 20557906 then (q == 20550369) else (if q < 20574770 then (q == 20557906) else (q == 20574770))) else (if q < 20659716 then (if q < 20652179 then (q == 20647258) else (q == 20652179)) else (if q < 20668328 then (q == 20659716) else (q == 20668328))))))) else (if q < 21240055 then (if q < 20985320 then (if q < 20820149 then (if q < 20690357 then (if q < 20686848 then (q == 20668906) else (if q < 20687747 then (q == 20686848) else (q == 20687747))) else (if q < 20749646 then (q == 20690357) else (if q < 20777484 then (q == 20749646) else (q == 20777484)))) else (if q < 20900048 then (if q < 20822759 then (q == 20820149) else (if q < 20857553 then (q == 20822759) else (q == 20857553))) else (if q < 20925147 then (if q < 20920445 then (q == 20900048) else (q == 20920445)) else (if q < 20943988 then (q == 20925147) else (q == 20943988))))) else (if q < 21082787 then (if q < 21014499 then (if q < 20992857 then (q == 20985320) else (if q < 21011558 then (q == 20992857) else (q == 21011558))) else (if q < 21070146 then (q == 21014499) else (if q < 21079885 then (q == 21070146) else (q == 21079885)))) else (if q < 21123201 then (if q < 21104500 then (q == 21082787) else (if q < 21120875 then (q == 21104500) else (q == 21120875))) else (if q < 21221318 then (if q < 21181789 then (q == 21123201) else (q == 21181789)) else (if q < 21232518 then (q == 21221318) else (q == 21232518)))))) else (if q < 21570294 then (if q < 21504908 then (if q < 21345030 then (if q < 21249983 then (q == 21240055) else (if q < 21335577 then (q == 21249983) else (q == 21335577))) else (if q < 21415863 then (q == 21345030) else (if q < 21452833 then (q == 21415863) else (q == 21452833)))) else (if q < 21525019 then (if q < 21512226 then (q == 21504908) else (if q < 21514836 then (q == 21512226) else (q == 21514836))) else (if q < 21553502 then (if q < 21533573 then (q == 21525019) else (q == 21533573)) else (if q < 21569651 then (q == 21553502) else (q == 21569651))))) else (if q < 21709973 then (if q < 21672104 then (if q < 21576672 then (q == 21570294) else (if q < 21650391 then (q == 21576672) else (q == 21650391))) else (if q < 21681294 then (if q < 21672682 then (q == 21672104) else (q == 21672682)) else (if q < 21693490 then (q == 21681294) else (q == 21693490)))) else (if q < 21759093 then (if q < 21732855 then (q == 21709973) else (if q < 21740392 then (q == 21732855) else (q == 21740392))) else (if q < 21787262 then (if q < 21762034 then (q == 21759093) else (q == 21762034)) else (if q < 21789872 then (q == 21787262) else (q == 21789872))))))))) else (if q < 24532881 then (if q < 23224952 then (if q < 22457508 then (if q < 22133263 then (if q < 22005823 then (if q < 21937535 then (if q < 21869334 then (q == 21851392) else (if q < 21932833 then (q == 21869334) else (q == 21932833))) else (if q < 22002635 then (q == 21937535) else (if q < 22005245 then (q == 22002635) else (q == 22005245)))) else (if q < 22091666 then (if q < 22082534 then (q == 22005823) else (if q < 22083112 then (q == 22082534) else (q == 22083112))) else (if q < 22095175 then (if q < 22092565 then (q == 22091666) else (q == 22092565)) else (if q < 22107633 then (q == 22095175) else (q == 22107633))))) else (if q < 22268066 then (if q < 22212564 then (if q < 22134765 then (q == 22133263) else (if q < 22200368 then (q == 22134765) else (q == 22200368))) else (if q < 22252443 then (q == 22212564) else (if q < 22262371 then (q == 22252443) else (q == 22262371)))) else (if q < 22347965 then (if q < 22317186 then (q == 22268066) else (if q < 22324207 then (q == 22317186) else (q == 22324207))) else (if q < 22441025 then (if q < 22348806 then (q == 22347965) else (q == 22348806)) else (if q < 22456609 then (q == 22441025) else (q == 22456609)))))) else (if q < 22855168 then (if q < 22635319 then (if q < 22565890 then (if q < 22518063 then (q == 22457508) else (if q < 22537407 then (q == 22518063) else (q == 22537407))) else (if q < 22568792 then (q == 22565890) else (if q < 22573427 then (q == 22568792) else (q == 22573427)))) else (if q < 22735988 then (if q < 22685070 then (q == 22635319) else (if q < 22687972 then (q == 22685070) else (q == 22687972))) else (if q < 22752780 then (if q < 22752137 then (q == 22735988) else (q == 22752137)) else (if q < 22770657 then (q == 22752780) else (q == 22770657))))) else (if q < 23095500 then (if q < 22882300 then (if q < 22863780 then (q == 22855168) else (if q < 22867039 then (q == 22863780) else (q == 22867039))) else (if q < 23015601 then (if q < 22981490 then (q == 22882300) else (q == 22981490)) else (if q < 23018211 then (q == 23015601) else (q == 23018211)))) else (if q < 23188309 then (if q < 23098308 then (q == 23095500) else (if q < 23120021 then (q == 23098308) else (q == 23120021))) else (if q < 23206111 then (if q < 23203501 then (q == 23188309) else (q == 23203501)) else (if q < 23207010 then (q == 23206111) else (q == 23207010))))))) else (if q < 23867556 then (if q < 23581180 then (if q < 23450552 then (if q < 23316327 then (if q < 23265598 then (q == 23224952) else (if q < 23274152 then (q == 23265598) else (q == 23274152))) else (if q < 23317251 then (q == 23316327) else (if q < 23382854 then (q == 23317251) else (q == 23382854)))) else (if q < 23530451 then (if q < 23471899 then (q == 23450552) else (if q < 23499672 then (q == 23471899) else (q == 23499672))) else (if q < 23539583 then (if q < 23536642 then (q == 23530451) else (q == 23536642)) else (if q < 23549188 then (q == 23539583) else (q == 23549188))))) else (if q < 23700360 then (if q < 23639095 then (if q < 23588717 then (q == 23581180) else (if q < 23617382 then (q == 23588717) else (q == 23617382))) else (if q < 23648285 then (q == 23639095) else (if q < 23660481 then (q == 23648285) else (q == 23660481)))) else (if q < 23755913 then (if q < 23729025 then (q == 23700360) else (if q < 23748376 then (q == 23729025) else (q == 23748376))) else (if q < 23783045 then (if q < 23765103 then (q == 23755913) else (q == 23765103)) else (if q < 23845843 then (q == 23783045) else (q == 23845843)))))) else (if q < 24215889 then (if q < 24021344 then (if q < 23953143 then (if q < 23899824 then (q == 23867556) else (if q < 23904526 then (q == 23899824) else (q == 23904526))) else (if q < 23953646 then (q == 23953143) else (if q < 23981815 then (q == 23953646) else (q == 23981815)))) else (if q < 24100254 then (if q < 24049525 then (q == 24021344) else (if q < 24064786 then (q == 24049525) else (q == 24064786))) else (if q < 24198087 then (if q < 24175475 then (q == 24100254) else (q == 24175475)) else (if q < 24200697 then (q == 24198087) else (q == 24200697))))) else (if q < 24314956 then (if q < 24219434 then (if q < 24218574 then (q == 24215889) else (if q < 24218791 then (q == 24218574) else (q == 24218791))) else (if q < 24284177 then (if q < 24277986 then (q == 24219434) else (q == 24277986)) else (if q < 24287118 then (q == 24284177) else (q == 24287118)))) else (if q < 24385987 then (if q < 24328715 then (q == 24314956) else (if q < 24336252 then (q == 24328715) else (q == 24336252))) else (if q < 24408016 then (if q < 24388597 then (q == 24385987) else (q == 24388597)) else (if q < 24457917 then (q == 24408016) else (q == 24457917)))))))) else (if q < 25750036 then (if q < 25215030 then (if q < 24965531 then (if q < 24670259 then (if q < 24629770 then (if q < 24540418 then (q == 24532881) else (if q < 24549030 then (q == 24540418) else (q == 24549030))) else (if q < 24651418 then (q == 24629770) else (if q < 24652061 then (q == 24651418) else (q == 24652061)))) else (if q < 24722069 then (if q < 24672869 then (q == 24670259) else (if q < 24719128 then (q == 24672869) else (q == 24719128))) else (if q < 24830771 then (if q < 24768879 then (q == 24722069) else (q == 24768879)) else (if q < 24947589 then (q == 24830771) else (q == 24947589))))) else (if q < 25065299 then (if q < 24968936 then (if q < 24966109 then (q == 24965531) else (if q < 24966326 then (q == 24966109) else (q == 24966326))) else (if q < 24997105 then (q == 24968936) else (if q < 25062491 then (q == 24997105) else (q == 25062491)))) else (if q < 25137621 then (if q < 25087012 then (q == 25065299) else (if q < 25136132 then (q == 25087012) else (q == 25136132))) else (if q < 25187863 then (if q < 25164301 then (q == 25137621) else (q == 25164301)) else (if q < 25203830 then (q == 25187863) else (q == 25203830)))))) else (if q < 25497442 then (if q < 25398375 then (if q < 25231179 then (if q < 25222567 then (q == 25215030) else (if q < 25230962 then (q == 25222567) else (q == 25230962))) else (if q < 25296565 then (q == 25231179) else (if q < 25357961 then (q == 25296565) else (q == 25357961)))) else (if q < 25401563 then (if q < 25398953 then (q == 25398375) else (if q < 25401060 then (q == 25398953) else (q == 25401060))) else (if q < 25466663 then (if q < 25420404 then (q == 25401563) else (q == 25420404)) else (if q < 25469604 then (q == 25466663) else (q == 25469604))))) else (if q < 25663806 then (if q < 25555708 then (if q < 25548171 then (q == 25497442) else (if q < 25552806 then (q == 25548171) else (q == 25552806))) else (if q < 25632997 then (if q < 25623392 then (q == 25555708) else (q == 25623392)) else (if q < 25640403 then (q == 25632997) else (q == 25640403)))) else (if q < 25722904 then (if q < 25667351 then (q == 25663806) else (if q < 25715367 then (q == 25667351) else (q == 25715367))) else (if q < 25732094 then (if q < 25731516 then (q == 25722904) else (q == 25731516)) else (if q < 25744640 then (q == 25732094) else (q == 25744640))))))) else (if q < 26568096 then (if q < 26182880 then (if q < 25978497 then (if q < 25833904 then (if q < 25784169 then (q == 25750036) else (if q < 25812834 then (q == 25784169) else (q == 25812834))) else (if q < 25834547 then (q == 25833904) else (if q < 25951365 then (q == 25834547) else (q == 25951365)))) else (if q < 26065624 then (if q < 25978714 then (q == 25978497) else (if q < 25988335 then (q == 25978714) else (q == 25988335))) else (if q < 26077687 then (if q < 26075077 then (q == 26065624) else (q == 26075077)) else (if q < 26148595 then (q == 26077687) else (q == 26148595))))) else (if q < 26370927 then (if q < 26295706 then (if q < 26234955 then (q == 26182880) else (if q < 26244977 then (q == 26234955) else (q == 26244977))) else (if q < 26303243 then (if q < 26299698 then (q == 26295706) else (q == 26299698)) else (if q < 26370349 then (q == 26303243) else (q == 26370349)))) else (if q < 26414243 then (if q < 26411341 then (q == 26370927) else (if q < 26413448 then (q == 26411341) else (q == 26413448))) else (if q < 26479051 then (if q < 26432185 then (q == 26414243) else (q == 26432185)) else (if q < 26565486 then (q == 26479051) else (q == 26565486)))))) else (if q < 26914580 then (if q < 26735292 then (if q < 26635780 then (if q < 26581439 then (q == 26568096) else (if q < 26584049 then (q == 26581439) else (q == 26584049))) else (if q < 26645385 then (q == 26635780) else (if q < 26670484 then (q == 26645385) else (q == 26670484)))) else (if q < 26805878 then (if q < 26735870 then (q == 26735292) else (if q < 26744482 then (q == 26735870) else (q == 26744482))) else (if q < 26846292 then (if q < 26825222 then (q == 26805878) else (q == 26825222)) else (if q < 26864812 then (q == 26846292) else (q == 26864812))))) else (if q < 27160983 then (if q < 27000723 then (if q < 26932522 then (q == 26914580) else (if q < 26998113 then (q == 26932522) else (q == 26998113))) else (if q < 27080914 then (if q < 27078012 then (q == 27000723) else (q == 27078012)) else (if q < 27154854 then (q == 27080914) else (q == 27154854)))) else (if q < 27198170 then (if q < 27170821 then (q == 27160983) else (if q < 27197953 then (q == 27170821) else (q == 27197953))) else (if q < 27298839 then (if q < 27248110 then (q == 27198170) else (q == 27248110)) else (if q < 27314988 then (q == 27298839) else (q == 27314988)))))))))) else (if q < 36098776 then (if q < 31041902 then (if q < 29045003 then (if q < 28183209 then (if q < 27818266 then (if q < 27553413 then (if q < 27418019 then (if q < 27365366 then (q == 27315631) else (if q < 27383315 then (q == 27365366) else (q == 27383315))) else (if q < 27426631 then (q == 27418019) else (if q < 27482184 then (q == 27426631) else (q == 27482184)))) else (if q < 27682872 then (if q < 27593827 then (q == 27553413) else (if q < 27630797 then (q == 27593827) else (q == 27630797))) else (if q < 27748258 then (if q < 27747615 then (q == 27682872) else (q == 27747615)) else (if q < 27751160 then (q == 27748258) else (q == 27751160))))) else (if q < 27945488 then (if q < 27880102 then (if q < 27828449 then (q == 27818266) else (if q < 27837003 then (q == 27828449) else (q == 27837003))) else (if q < 27918356 then (q == 27880102) else (if q < 27926968 then (q == 27918356) else (q == 27926968)))) else (if q < 28047298 then (if q < 27945705 then (q == 27945488) else (if q < 28013403 then (q == 27945705) else (q == 28013403))) else (if q < 28093302 then (if q < 28062523 then (q == 28047298) else (q == 28062523)) else (if q < 28180599 then (q == 28093302) else (q == 28180599)))))) else (if q < 28565801 then (if q < 28318764 then (if q < 28266689 then (if q < 28201946 then (q == 28183209) else (if q < 28260498 then (q == 28201946) else (q == 28260498))) else (if q < 28269630 then (q == 28266689) else (if q < 28311227 then (q == 28269630) else (q == 28311227)))) else (if q < 28380439 then (if q < 28337340 then (q == 28318764) else (if q < 28378332 then (q == 28337340) else (q == 28378332))) else (if q < 28495150 then (if q < 28430407 then (q == 28380439) else (q == 28430407)) else (if q < 28515994 then (q == 28495150) else (q == 28515994))))) else (if q < 28813283 then (if q < 28627637 then (if q < 28602771 then (q == 28565801) else (if q < 28612376 then (q == 28602771) else (q == 28612376))) else (if q < 28760938 then (if q < 28760039 then (q == 28627637) else (q == 28760039)) else (if q < 28763548 then (q == 28760938) else (q == 28763548)))) else (if q < 28930744 then (if q < 28840837 then (q == 28813283) else (if q < 28930101 then (q == 28840837) else (q == 28930101))) else (if q < 28948838 then (if q < 28948621 then (q == 28930744) else (q == 28948621)) else (if q < 28951448 then (q == 28948838) else (q == 28951448))))))) else (if q < 30032455 then (if q < 29649863 then (if q < 29393622 then (if q < 29281979 then (if q < 29127974 then (q == 29045003) else (if q < 29279077 then (q == 29127974) else (q == 29279077))) else (if q < 29284920 then (q == 29281979) else (if q < 29350306 then (q == 29284920) else (q == 29350306)))) else (if q < 29509541 then (if q < 29449175 then (q == 29393622) else (if q < 29452116 then (q == 29449175) else (q == 29452116))) else (if q < 29528382 then (if q < 29510440 then (q == 29509541) else (q == 29510440)) else (if q < 29560818 then (q == 29528382) else (q == 29560818))))) else (if q < 29785257 then (if q < 29714606 then (if q < 29677636 then (q == 29649863) else (if q < 29698983 then (q == 29677636) else (q == 29698983))) else (if q < 29727152 then (q == 29714606) else (if q < 29766681 then (q == 29727152) else (q == 29766681)))) else (if q < 29961009 then (if q < 29920812 then (q == 29785257) else (if q < 29942525 then (q == 29920812) else (q == 29942525))) else (if q < 29963911 then (if q < 29961226 then (q == 29961009) else (q == 29961226)) else (if q < 30029514 then (q == 29963911) else (q == 30029514)))))) else (if q < 30461563 then (if q < 30257076 then (if q < 30203254 then (if q < 30060293 then (q == 30032455) else (if q < 30131107 then (q == 30060293) else (q == 30131107))) else (if q < 30207956 then (q == 30203254) else (if q < 30227489 then (q == 30207956) else (q == 30227489)))) else (if q < 30294367 then (if q < 30278218 then (q == 30257076) else (if q < 30285755 then (q == 30278218) else (q == 30285755))) else (if q < 30396755 then (if q < 30353439 then (q == 30294367) else (q == 30353439)) else (if q < 30397398 then (q == 30396755) else (q == 30397398))))) else (if q < 30807828 then (if q < 30532792 then (if q < 30462141 then (q == 30461563) else (if q < 30514216 then (q == 30462141) else (q == 30514216))) else (if q < 30711446 then (if q < 30692027 then (q == 30532792) else (q == 30692027)) else (if q < 30726994 then (q == 30711446) else (q == 30726994)))) else (if q < 30897092 then (if q < 30836311 then (q == 30807828) else (if q < 30843848 then (q == 30836311) else (q == 30843848))) else (if q < 30955491 then (if q < 30933200 then (q == 30897092) else (q == 30933200)) else (if q < 30976299 then (q == 30955491) else (q == 30976299)))))))) else (if q < 33332818 then (if q < 32045035 then (if q < 31495373 then (if q < 31368729 then (if q < 31146900 then (if q < 31143495 then (q == 31041902) else (if q < 31144290 then (q == 31143495) else (q == 31144290))) else (if q < 31298143 then (q == 31146900) else (if q < 31365827 then (q == 31298143) else (q == 31365827)))) else (if q < 31439562 then (if q < 31390442 then (q == 31368729) else (if q < 31409143 then (q == 31390442) else (q == 31409143))) else (if q < 31476532 then (if q < 31474529 then (q == 31439562) else (q == 31474529)) else (if q < 31477431 then (q == 31476532) else (q == 31477431))))) else (if q < 31810961 then (if q < 31704993 then (if q < 31535925 then (q == 31495373) else (if q < 31644627 then (q == 31535925) else (q == 31644627))) else (if q < 31723834 then (q == 31704993) else (if q < 31733672 then (q == 31723834) else (q == 31733672)))) else (if q < 31928000 then (if q < 31856236 then (q == 31810961) else (if q < 31909480 then (q == 31856236) else (q == 31909480))) else (if q < 32018797 then (if q < 31928217 then (q == 31928000) else (q == 31928217)) else (if q < 32026334 then (q == 32018797) else (q == 32026334)))))) else (if q < 32657015 then (if q < 32381117 then (if q < 32156678 then (if q < 32116264 then (q == 32045035) else (if q < 32137977 then (q == 32116264) else (q == 32137977))) else (if q < 32224067 then (q == 32156678) else (if q < 32291765 then (q == 32224067) else (q == 32291765)))) else (if q < 32488920 then (if q < 32481207 then (q == 32381117) else (if q < 32486310 then (q == 32481207) else (q == 32486310))) else (if q < 32548313 then (if q < 32489819 then (q == 32488920) else (q == 32489819)) else (if q < 32610149 then (q == 32548313) else (q == 32610149))))) else (if q < 32943290 then (if q < 32746060 then (if q < 32659018 then (q == 32657015) else (if q < 32743450 then (q == 32659018) else (q == 32743450))) else (if q < 32887479 then (if q < 32823349 then (q == 32746060) else (q == 32823349)) else (if q < 32900191 then (q == 32887479) else (q == 32900191)))) else (if q < 33110486 then (if q < 33038722 then (q == 32943290) else (if q < 33039300 then (q == 33038722) else (q == 33039300))) else (if q < 33236455 then (if q < 33128652 then (q == 33110486) else (q == 33128652)) else (if q < 33304153 then (q == 33236455) else (q == 33304153))))))) else (if q < 34684372 then (if q < 34014967 then (if q < 33668796 then (if q < 33474251 then (if q < 33376134 then (q == 33332818) else (if q < 33406553 then (q == 33376134) else (q == 33406553))) else (if q < 33492952 then (q == 33474251) else (if q < 33493595 then (q == 33492952) else (q == 33493595)))) else (if q < 33690825 then (if q < 33671406 then (q == 33668796) else (if q < 33671984 then (q == 33671406) else (q == 33671984))) else (if q < 33934227 then (if q < 33823227 then (q == 33690825) else (q == 33823227)) else (if q < 34012026 then (q == 33934227) else (q == 34012026))))) else (if q < 34418941 then (if q < 34221786 then (if q < 34051688 then (q == 34014967) else (if q < 34123669 then (q == 34051688) else (q == 34123669))) else (if q < 34240487 then (if q < 34239588 then (q == 34221786) else (q == 34239588)) else (if q < 34348108 then (q == 34240487) else (q == 34348108)))) else (if q < 34515304 then (if q < 34486639 then (q == 34418941) else (if q < 34505376 then (q == 34486639) else (q == 34505376))) else (if q < 34572729 then (if q < 34570119 then (q == 34515304) else (q == 34570119)) else (if q < 34681762 then (q == 34572729) else (q == 34681762)))))) else (if q < 35348433 then (if q < 35024414 then (if q < 34854470 then (if q < 34693958 then (q == 34684372) else (if q < 34790340 then (q == 34693958) else (q == 34790340))) else (if q < 34938003 then (q == 34854470) else (if q < 35005713 then (q == 34938003) else (q == 35005713)))) else (if q < 35234174 then (if q < 35095643 then (q == 35024414) else (if q < 35116713 then (q == 35095643) else (q == 35116713))) else (if q < 35271144 then (if q < 35254878 then (q == 35234174) else (q == 35254878)) else (if q < 35320264 then (q == 35271144) else (q == 35320264))))) else (if q < 35755215 then (if q < 35582507 then (if q < 35422074 then (q == 35348433) else (if q < 35459943 then (q == 35422074) else (q == 35459943))) else (if q < 35706346 then (if q < 35687505 then (q == 35582507) else (q == 35687505)) else (if q < 35752605 then (q == 35706346) else (q == 35752605)))) else (if q < 35953293 then (if q < 35864248 then (q == 35755215) else (if q < 35866858 then (q == 35864248) else (q == 35866858))) else (if q < 36018036 then (if q < 36002413 then (q == 35953293) else (q == 36002413)) else (if q < 36018679 then (q == 36018036) else (q == 36018679))))))))) else (if q < 43523296 then (if q < 39078155 then (if q < 37549498 then (if q < 36765571 then (if q < 36472331 then (if q < 36207478 then (if q < 36120489 then (q == 36098776) else (if q < 36206579 then (q == 36120489) else (q == 36206579))) else (if q < 36435040 then (q == 36207478) else (if q < 36453630 then (q == 36435040) else (q == 36453630)))) else (if q < 36581648 then (if q < 36502750 then (q == 36472331) else (if q < 36530919 then (q == 36502750) else (q == 36530919))) else (if q < 36700828 then (if q < 36589185 then (q == 36581648) else (q == 36589185)) else (if q < 36764993 then (q == 36700828) else (q == 36764993))))) else (if q < 37200522 then (if q < 37021812 then (if q < 36768181 then (q == 36765571) else (if q < 36869991 then (q == 36768181) else (q == 36869991))) else (if q < 37030424 then (q == 37021812) else (if q < 37111164 then (q == 37030424) else (q == 37111164)))) else (if q < 37219866 then (if q < 37201165 then (q == 37200522) else (if q < 37218967 then (q == 37201165) else (q == 37218967))) else (if q < 37389065 then (if q < 37221869 then (q == 37219866) else (q == 37221869)) else (if q < 37450330 then (q == 37389065) else (q == 37450330)))))) else (if q < 38231430 then (if q < 37948057 then (if q < 37654496 then (if q < 37601573 then (q == 37549498) else (if q < 37617526 then (q == 37601573) else (q == 37617526))) else (if q < 37673337 then (q == 37654496) else (if q < 37777959 then (q == 37673337) else (q == 37777959)))) else (if q < 38034200 then (if q < 37950667 then (q == 37948057) else (if q < 37969404 then (q == 37950667) else (q == 37969404))) else (if q < 38204298 then (if q < 38037102 then (q == 38034200) else (q == 38037102)) else (if q < 38212910 then (q == 38204298) else (q == 38212910))))) else (if q < 38731984 then (if q < 38401453 then (if q < 38231647 then (q == 38231430) else (if q < 38234257 then (q == 38231647) else (q == 38234257))) else (if q < 38664274 then (if q < 38402031 then (q == 38401453) else (q == 38402031)) else (if q < 38666884 then (q == 38664274) else (q == 38666884)))) else (if q < 38960445 then (if q < 38784637 then (q == 38731984) else (if q < 38836982 then (q == 38784637) else (q == 38836982))) else (if q < 38997415 then (if q < 38981792 then (q == 38960445) else (q == 38981792)) else (if q < 39049490 then (q == 38997415) else (q == 39049490))))))) else (if q < 40818734 then (if q < 39849370 then (if q < 39568564 then (if q < 39413916 then (if q < 39216686 then (q == 39078155) else (if q < 39302776 then (q == 39216686) else (q == 39302776))) else (if q < 39414419 then (q == 39413916) else (if q < 39417321 then (q == 39414419) else (q == 39417321)))) else (if q < 39679564 then (if q < 39584517 then (q == 39568564) else (if q < 39636248 then (q == 39584517) else (q == 39636248))) else (if q < 39797025 then (if q < 39744950 then (q == 39679564) else (q == 39744950)) else (if q < 39846760 then (q == 39797025) else (q == 39846760))))) else (if q < 40427099 then (if q < 40179901 then (if q < 39984925 then (q == 39849370) else (if q < 40001191 then (q == 39984925) else (q == 40001191))) else (if q < 40315456 then (q == 40179901) else (if q < 40318066 then (q == 40315456) else (q == 40318066)))) else (if q < 40596905 then (if q < 40429709 then (q == 40427099) else (if q < 40485262 then (q == 40429709) else (q == 40485262))) else (if q < 40748083 then (if q < 40683340 then (q == 40596905) else (q == 40683340)) else (if q < 40750693 then (q == 40748083) else (q == 40750693)))))) else (if q < 41933179 then (if q < 41327844 then (if q < 41065601 then (if q < 40927436 then (q == 40818734) else (if q < 41016481 then (q == 40927436) else (q == 41016481))) else (if q < 41093770 then (q == 41065601) else (if q < 41183677 then (q == 41093770) else (q == 41183677)))) else (if q < 41760471 then (if q < 41432842 then (q == 41327844) else (if q < 41498228 then (q == 41432842) else (q == 41498228))) else (if q < 41764016 then (if q < 41763373 then (q == 41760471) else (q == 41763373)) else (if q < 41930569 then (q == 41764016) else (q == 41930569))))) else (if q < 42767149 then (if q < 42510009 then (if q < 41951916 then (q == 41933179) else (if q < 42180377 then (q == 41951916) else (q == 42180377))) else (if q < 42513518 then (if q < 42510908 then (q == 42510009) else (q == 42510908)) else (if q < 42680714 then (q == 42513518) else (q == 42680714)))) else (if q < 42964304 then (if q < 42775761 then (q == 42767149) else (if q < 42942957 then (q == 42775761) else (q == 42942957))) else (if q < 43399833 then (if q < 43294835 then (q == 42964304) else (q == 43294835)) else (if q < 43522397 then (q == 43399833) else (q == 43522397)))))))) else (if q < 49768649 then (if q < 46493420 then (if q < 44970314 then (if q < 44147368 then (if q < 43779537 then (if q < 43692495 then (q == 43523296) else (if q < 43727462 then (q == 43692495) else (q == 43727462))) else (if q < 43957926 then (q == 43779537) else (if q < 43976767 then (q == 43957926) else (q == 43976767)))) else (if q < 44704883 then (if q < 44409611 then (q == 44147368) else (if q < 44412221 then (q == 44409611) else (q == 44412221))) else (if q < 44742752 then (if q < 44705461 then (q == 44704883) else (q == 44705461)) else (if q < 44909948 then (q == 44742752) else (q == 44909948))))) else (if q < 45490287 then (if q < 45159756 then (if q < 45048113 then (q == 44970314) else (if q < 45140412 then (q == 45048113) else (q == 45140412))) else (if q < 45381585 then (q == 45159756) else (if q < 45489388 then (q == 45381585) else (q == 45489388)))) else (if q < 45746528 then (if q < 45606206 then (q == 45490287) else (if q < 45717849 then (q == 45606206) else (q == 45717849))) else (if q < 46152800 then (if q < 45887947 then (q == 45746528) else (q == 45887947)) else (if q < 46304621 then (q == 46152800) else (q == 46304621)))))) else (if q < 48119791 then (if q < 47054123 then (if q < 46788692 then (if q < 46496030 then (q == 46493420) else (if q < 46671874 then (q == 46496030) else (q == 46671874))) else (if q < 46900335 then (q == 46788692) else (if q < 46937305 then (q == 46900335) else (q == 46937305)))) else (if q < 47505808 then (if q < 47243565 then (q == 47054123) else (if q < 47487107 then (q == 47243565) else (q == 47487107))) else (if q < 47684840 then (if q < 47573197 then (q == 47505808) else (q == 47573197)) else (if q < 47801658 then (q == 47684840) else (q == 47801658))))) else (if q < 48984144 then (if q < 48585585 then (if q < 48236609 then (q == 48119791) else (if q < 48255346 then (q == 48236609) else (q == 48255346))) else (if q < 48755683 then (if q < 48687973 then (q == 48585585) else (q == 48687973)) else (if q < 48867326 then (q == 48755683) else (q == 48867326)))) else (if q < 49472799 then (if q < 49021114 then (q == 48984144) else (if q < 49267734 then (q == 49021114) else (q == 49267734))) else (if q < 49703263 then (if q < 49700361 then (q == 49472799) else (q == 49700361)) else (if q < 49768071 then (q == 49703263) else (q == 49768071))))))) else (if q < 54330922 then (if q < 51351543 then (if q < 50715651 then (if q < 50033502 then (if q < 49870459 then (q == 49768649) else (if q < 50030892 then (q == 49870459) else (q == 50030892))) else (if q < 50203600 then (q == 50033502) else (if q < 50450798 then (q == 50203600) else (q == 50450798)))) else (if q < 50951135 then (if q < 50781037 then (q == 50715651) else (if q < 50882847 then (q == 50781037) else (q == 50882847))) else (if q < 51215988 then (if q < 51213378 then (q == 50951135) else (q == 51213378)) else (if q < 51234725 then (q == 51215988) else (q == 51234725))))) else (if q < 52799460 then (if q < 51784170 then (if q < 51463186 then (q == 51351543) else (if q < 51667352 then (q == 51463186) else (q == 51667352))) else (if q < 52049958 then (if q < 51963523 then (q == 51784170) else (q == 51963523)) else (if q < 52682642 then (q == 52049958) else (q == 52682642)))) else (if q < 53318534 then (if q < 52849838 then (q == 52799460) else (if q < 52966656 then (q == 52849838) else (q == 52966656))) else (if q < 53546995 then (if q < 53430177 then (q == 53318534) else (q == 53430177)) else (if q < 53751161 then (q == 53546995) else (q == 53751161)))))) else (if q < 57970782 then (if q < 55513986 then (if q < 54766451 then (if q < 54433310 then (q == 54330922) else (if q < 54763549 then (q == 54433310) else (q == 54763549))) else (if q < 54933647 then (q == 54766451) else (if q < 55445698 then (q == 54933647) else (q == 55445698)))) else (if q < 55946035 then (if q < 55776229 then (q == 55513986) else (if q < 55778839 then (q == 55776229) else (q == 55778839))) else (if q < 57412689 then (if q < 56526374 then (q == 55946035) else (q == 56526374)) else (if q < 57529507 then (q == 57412689) else (q == 57529507))))) else (if q < 62249465 then (if q < 60054591 then (if q < 59153268 then (q == 57970782) else (if q < 59496498 then (q == 59153268) else (q == 59496498))) else (if q < 61066979 then (if q < 60508886 then (q == 60054591) else (q == 60508886)) else (if q < 61237077 then (q == 61066979) else (q == 61237077)))) else (if q < 64216456 then (if q < 63033970 then (q == 62249465) else (if q < 63716119 then (q == 63033970) else (q == 63716119))) else (if q < 66812316 then (if q < 65799928 then (q == 64216456) else (q == 65799928)) else (if q < 68779307 then (q == 66812316) else (q == 68779307)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 245652804 17295624 hit5) (upCost.drop 0) 5 84073055 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 16) 2 68779307 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 16) 1 49247354 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 15) 2 68779307 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 68779307 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 68779307 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 15) 1 49546873 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 14) 2 68779307 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 68779307 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 68779307 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 14) 1 50038326 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 13) 2 68779307 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 2 68779307 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 2 68779307 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 13) 1 50583662 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 12) 2 68779307 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 13) 2 68779307 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 13) 2 68779307 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 12) 1 50778068 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 11) 2 68779307 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 12) 2 68779307 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 12) 2 68779307 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 11) 1 51851319 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 10) 2 68779307 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 11) 2 68779307 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 11) 2 68779307 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 10) 1 52087255 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 9) 2 68779307 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 10) 2 68779307 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 10) 2 68779307 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 9) 1 52581632 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 8) 2 68779307 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 9) 2 68779307 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 9) 2 68779307 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 8) 1 52840385 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 7) 2 68779307 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 8) 2 68779307 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 8) 2 68779307 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 7) 1 54564886 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 6) 2 68779307 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 7) 2 68779307 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 7) 2 68779307 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 6) 1 56610111 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 5) 2 68779307 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 6) 2 68779307 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 6) 2 68779307 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 5) 1 57369546 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 4) 2 68779307 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 5) 2 68779307 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 5) 2 68779307 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 4) 1 57764632 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 3) 2 68779307 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 4) 2 68779307 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 4) 2 68779307 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 3) 1 58586453 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 2) 2 68779307 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 3) 2 68779307 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 3) 2 68779307 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 2) 1 59901091 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 1) 2 68779307 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 2) 2 68779307 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 2) 2 68779307 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 1) 1 60361899 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 2 68779307 0 = false := by
  change scan (hit5) (8417408 :: downCost.drop 1) 2 68779307 0 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 1) 2 68779307 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 245652804 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 245652804 101368679 2 5 17295624 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([8417408,8878216] : List ℕ).toFinset downCost.toFinset 2 8878216 17295624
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := SparseExchangePoints.answer
