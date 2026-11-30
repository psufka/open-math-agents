import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 253874911+93146572 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 32502106 then (if q < 25951486 then (if q < 23543637 then (if q < 22215661 then (if q < 21671077 then (if q < 21431734 then (if q < 21261853 then (if q < 21245704 then (if q < 21234504 then (q == 21218537) else (q == 21234504)) else (if q < 21253241 then (q == 21245704) else (if q < 21261636 then (q == 21253241) else (q == 21261636)))) else (if q < 21358216 then (if q < 21348763 then (q == 21261853) else (q == 21348763)) else (if q < 21388635 then (q == 21358216) else (if q < 21429049 then (q == 21388635) else (q == 21429049))))) else (if q < 21582837 then (if q < 21518094 then (if q < 21466019 then (q == 21431734) else (q == 21466019)) else (if q < 21528116 then (q == 21518094) else (if q < 21578845 then (q == 21528116) else (q == 21578845)))) else (if q < 21653488 then (if q < 21583480 then (q == 21582837) else (if q < 21586382 then (q == 21583480) else (q == 21586382))) else (if q < 21654066 then (q == 21653488) else (if q < 21663671 then (q == 21654066) else (q == 21663671)))))) else (if q < 22015821 then (if q < 21762190 then (if q < 21715324 then (if q < 21694480 then (q == 21671077) else (q == 21694480)) else (if q < 21746041 then (q == 21715324) else (if q < 21753578 then (q == 21746041) else (q == 21753578)))) else (if q < 21864578 then (if q < 21780710 then (q == 21762190) else (if q < 21848625 then (q == 21780710) else (q == 21848625))) else (if q < 21882520 then (q == 21864578) else (if q < 21928524 then (q == 21882520) else (q == 21928524))))) else (if q < 22104852 then (if q < 22019009 then (if q < 22018431 then (q == 22015821) else (q == 22018431)) else (if q < 22095720 then (q == 22019009) else (if q < 22096298 then (q == 22095720) else (q == 22096298)))) else (if q < 22146449 then (if q < 22105751 then (q == 22104852) else (if q < 22108361 then (q == 22105751) else (q == 22108361))) else (if q < 22147951 then (q == 22146449) else (if q < 22213554 then (q == 22147951) else (q == 22213554))))))) else (if q < 22876966 then (if q < 22581978 then (if q < 22401023 then (if q < 22281252 then (if q < 22265629 then (q == 22215661) else (q == 22265629)) else (if q < 22330372 then (q == 22281252) else (if q < 22361151 then (q == 22330372) else (q == 22361151)))) else (if q < 22444122 then (if q < 22437993 then (q == 22401023) else (q == 22437993)) else (if q < 22462859 then (q == 22444122) else (if q < 22531249 then (q == 22462859) else (q == 22531249))))) else (if q < 22676059 then (if q < 22598770 then (if q < 22596160 then (q == 22581978) else (q == 22596160)) else (if q < 22648505 then (q == 22598770) else (if q < 22666454 then (q == 22648505) else (q == 22666454)))) else (if q < 22765966 then (if q < 22701158 then (q == 22676059) else (if q < 22765323 then (q == 22701158) else (q == 22765323))) else (if q < 22783843 then (q == 22765966) else (if q < 22836552 then (q == 22783843) else (q == 22836552)))))) else (if q < 23228627 then (if q < 23031397 then (if q < 22895486 then (if q < 22880225 then (q == 22876966) else (q == 22880225)) else (if q < 22963196 then (q == 22895486) else (if q < 23028787 then (q == 22963196) else (q == 23028787)))) else (if q < 23120142 then (if q < 23108686 then (q == 23031397) else (if q < 23111588 then (q == 23108686) else (q == 23111588))) else (if q < 23185528 then (q == 23120142) else (if q < 23201495 then (q == 23185528) else (q == 23201495))))) else (if q < 23330437 then (if q < 23278784 then (if q < 23228844 then (q == 23228627) else (q == 23228844)) else (if q < 23287338 then (q == 23278784) else (if q < 23329513 then (q == 23287338) else (q == 23329513)))) else (if q < 23463738 then (if q < 23345662 then (q == 23330437) else (if q < 23396040 then (q == 23345662) else (q == 23396040))) else (if q < 23485085 then (q == 23463738) else (if q < 23512858 then (q == 23485085) else (q == 23512858)))))))) else (if q < 24671533 then (if q < 24077972 then (if q < 23796231 then (if q < 23601903 then (if q < 23552769 then (if q < 23549828 then (q == 23543637) else (q == 23549828)) else (if q < 23562374 then (q == 23552769) else (if q < 23594366 then (q == 23562374) else (q == 23594366)))) else (if q < 23661471 then (if q < 23620479 then (q == 23601903) else (q == 23620479)) else (if q < 23713546 then (q == 23661471) else (if q < 23778289 then (q == 23713546) else (q == 23778289))))) else (if q < 23910776 then (if q < 23848940 then (if q < 23799133 then (q == 23796231) else (q == 23799133)) else (if q < 23867677 then (q == 23848940) else (if q < 23895515 then (q == 23867677) else (q == 23895515)))) else (if q < 24043178 then (if q < 23966329 then (q == 23910776) else (if q < 24038476 then (q == 23966329) else (q == 24038476))) else (if q < 24044077 then (q == 24043178) else (if q < 24062711 then (q == 24044077) else (q == 24062711)))))) else (if q < 24300304 then (if q < 24213883 then (if q < 24123976 then (if q < 24113440 then (q == 24077972) else (q == 24113440)) else (if q < 24188661 then (q == 24123976) else (if q < 24211273 then (q == 24188661) else (q == 24211273)))) else (if q < 24232620 then (if q < 24231760 then (q == 24213883) else (if q < 24231977 then (q == 24231760) else (q == 24231977))) else (if q < 24291172 then (q == 24232620) else (if q < 24297363 then (q == 24291172) else (q == 24297363))))) else (if q < 24411113 then (if q < 24341901 then (if q < 24328142 then (q == 24300304) else (q == 24328142)) else (if q < 24349438 then (q == 24341901) else (if q < 24368014 then (q == 24349438) else (q == 24368014)))) else (if q < 24562216 then (if q < 24471103 then (q == 24411113) else (if q < 24546668 then (q == 24471103) else (q == 24546668))) else (if q < 24633445 then (q == 24562216) else (if q < 24643050 then (q == 24633445) else (q == 24643050))))))) else (if q < 25315594 then (if q < 24982122 then (if q < 24843957 then (if q < 24735255 then (if q < 24732314 then (q == 24671533) else (q == 24732314)) else (if q < 24790713 then (q == 24735255) else (if q < 24811521 then (q == 24790713) else (q == 24811521)))) else (if q < 24978717 then (if q < 24960775 then (q == 24843957) else (q == 24960775)) else (if q < 24979295 then (q == 24978717) else (if q < 24979512 then (q == 24979295) else (q == 24979512))))) else (if q < 25203951 then (if q < 25075677 then (if q < 25010291 then (q == 24982122) else (q == 25010291)) else (if q < 25150807 then (q == 25075677) else (if q < 25201049 then (q == 25150807) else (q == 25201049)))) else (if q < 25244365 then (if q < 25225664 then (q == 25203951) else (if q < 25244148 then (q == 25225664) else (q == 25244148))) else (if q < 25309751 then (q == 25244365) else (if q < 25312653 then (q == 25309751) else (q == 25312653)))))) else (if q < 25636578 then (if q < 25486393 then (if q < 25414246 then (if q < 25371147 then (q == 25315594) else (q == 25371147)) else (if q < 25479849 then (q == 25414246) else (if q < 25482790 then (q == 25479849) else (q == 25482790)))) else (if q < 25559056 then (if q < 25510628 then (q == 25486393) else (if q < 25540215 then (q == 25510628) else (q == 25540215))) else (if q < 25561357 then (q == 25559056) else (if q < 25568894 then (q == 25561357) else (q == 25568894))))) else (if q < 25745280 then (if q < 25653589 then (if q < 25646183 then (q == 25636578) else (q == 25646183)) else (if q < 25680537 then (q == 25653589) else (if q < 25744702 then (q == 25680537) else (q == 25744702)))) else (if q < 25797355 then (if q < 25757826 then (q == 25745280) else (if q < 25763222 then (q == 25757826) else (q == 25763222))) else (if q < 25815931 then (q == 25797355) else (if q < 25854019 then (q == 25815931) else (q == 25854019))))))))) else (if q < 28930865 then (if q < 27309473 then (if q < 26492237 then (if q < 26233928 then (if q < 26090967 then (if q < 25991683 then (if q < 25973199 then (q == 25951486) else (q == 25973199)) else (if q < 25991900 then (q == 25991683) else (if q < 25994585 then (q == 25991900) else (q == 25994585)))) else (if q < 26126987 then (if q < 26119450 then (q == 26090967) else (q == 26119450)) else (if q < 26161781 then (q == 26126987) else (if q < 26216339 then (q == 26161781) else (q == 26216339))))) else (if q < 26325041 then (if q < 26258163 then (if q < 26238630 then (q == 26233928) else (q == 26238630)) else (if q < 26308892 then (q == 26258163) else (if q < 26316429 then (q == 26308892) else (q == 26316429)))) else (if q < 26426634 then (if q < 26383535 then (q == 26325041) else (if q < 26384113 then (q == 26383535) else (q == 26384113))) else (if q < 26427429 then (q == 26426634) else (if q < 26445371 then (q == 26427429) else (q == 26445371)))))) else (if q < 26927766 then (if q < 26722701 then (if q < 26581282 then (if q < 26578672 then (q == 26492237) else (q == 26578672)) else (if q < 26648966 then (q == 26581282) else (if q < 26658571 then (q == 26648966) else (q == 26658571)))) else (if q < 26819064 then (if q < 26757668 then (q == 26722701) else (if q < 26778512 then (q == 26757668) else (q == 26778512))) else (if q < 26866985 then (q == 26819064) else (if q < 26874522 then (q == 26866985) else (q == 26874522))))) else (if q < 27139375 then (if q < 26963874 then (if q < 26945708 then (q == 26927766) else (q == 26945708)) else (if q < 27006973 then (q == 26963874) else (if q < 27094100 then (q == 27006973) else (q == 27094100)))) else (if q < 27211139 then (if q < 27168040 then (q == 27139375) else (if q < 27174169 then (q == 27168040) else (q == 27174169))) else (if q < 27211356 then (q == 27211139) else (if q < 27301936 then (q == 27211356) else (q == 27301936))))))) else (if q < 28049471 then (if q < 27764346 then (if q < 27421116 then (if q < 27328817 then (if q < 27328174 then (q == 27309473) else (q == 27328174)) else (if q < 27396501 then (q == 27328817) else (if q < 27399403 then (q == 27396501) else (q == 27399403)))) else (if q < 27507206 then (if q < 27439817 then (q == 27421116) else (q == 27439817)) else (if q < 27526047 then (q == 27507206) else (if q < 27566599 then (q == 27526047) else (q == 27566599))))) else (if q < 27886910 then (if q < 27831452 then (if q < 27769449 then (q == 27764346) else (q == 27769449)) else (if q < 27841635 then (q == 27831452) else (if q < 27850189 then (q == 27841635) else (q == 27850189)))) else (if q < 27958674 then (if q < 27893288 then (q == 27886910) else (if q < 27940154 then (q == 27893288) else (q == 27940154))) else (if q < 27958891 then (q == 27958674) else (if q < 28026589 then (q == 27958891) else (q == 28026589)))))) else (if q < 28519594 then (if q < 28321861 then (if q < 28075709 then (if q < 28057008 then (q == 28049471) else (q == 28057008)) else (if q < 28106488 then (q == 28075709) else (if q < 28183330 then (q == 28106488) else (q == 28183330)))) else (if q < 28393625 then (if q < 28322439 then (q == 28321861) else (if q < 28350526 then (q == 28322439) else (q == 28350526))) else (if q < 28411791 then (q == 28393625) else (if q < 28516984 then (q == 28411791) else (q == 28516984))))) else (if q < 28640823 then (if q < 28578987 then (if q < 28529180 then (q == 28519594) else (q == 28529180)) else (if q < 28615957 then (q == 28578987) else (if q < 28625562 then (q == 28615957) else (q == 28625562)))) else (if q < 28774124 then (if q < 28689692 then (q == 28640823) else (if q < 28773225 then (q == 28689692) else (q == 28773225))) else (if q < 28776734 then (q == 28774124) else (if q < 28854023 then (q == 28776734) else (q == 28854023)))))))) else (if q < 30705213 then (if q < 29853901 then (if q < 29363492 then (if q < 29141160 then (if q < 28973964 then (if q < 28951935 then (q == 28930865) else (q == 28951935)) else (if q < 29069396 then (q == 28973964) else (if q < 29106366 then (q == 29069396) else (q == 29106366)))) else (if q < 29295165 then (if q < 29183655 then (q == 29141160) else (q == 29183655)) else (if q < 29298106 then (q == 29295165) else (if q < 29334827 then (q == 29298106) else (q == 29334827))))) else (if q < 29541568 then (if q < 29504925 then (if q < 29406808 then (q == 29363492) else (q == 29406808)) else (if q < 29522727 then (q == 29504925) else (if q < 29523626 then (q == 29522727) else (q == 29523626)))) else (if q < 29788515 then (if q < 29699470 then (q == 29541568) else (if q < 29702080 then (q == 29699470) else (q == 29702080))) else (if q < 29798443 then (q == 29788515) else (if q < 29853258 then (q == 29798443) else (q == 29853258)))))) else (if q < 30288852 then (if q < 30042700 then (if q < 29955711 then (if q < 29933998 then (q == 29853901) else (q == 29933998)) else (if q < 29964901 then (q == 29955711) else (if q < 29977097 then (q == 29964901) else (q == 29977097)))) else (if q < 30216440 then (if q < 30045641 then (q == 30042700) else (if q < 30073479 then (q == 30045641) else (q == 30073479))) else (if q < 30221142 then (q == 30216440) else (if q < 30270262 then (q == 30221142) else (q == 30270262))))) else (if q < 30517313 then (if q < 30366141 then (if q < 30307553 then (q == 30288852) else (q == 30307553)) else (if q < 30378782 then (q == 30366141) else (if q < 30416870 then (q == 30378782) else (q == 30416870)))) else (if q < 30600793 then (if q < 30536050 then (q == 30517313) else (if q < 30545978 then (q == 30536050) else (q == 30545978))) else (if q < 30603403 then (q == 30600793) else (if q < 30631572 then (q == 30603403) else (q == 30631572))))))) else (if q < 31613181 then (if q < 31055088 then (if q < 30865646 then (if q < 30821014 then (if q < 30724632 then (q == 30705213) else (q == 30724632)) else (if q < 30849497 then (q == 30821014) else (if q < 30857034 then (q == 30849497) else (q == 30857034)))) else (if q < 30989485 then (if q < 30946386 then (q == 30865646) else (if q < 30968677 then (q == 30946386) else (q == 30968677))) else (if q < 31035744 then (q == 30989485) else (if q < 31036387 then (q == 31035744) else (q == 31036387))))) else (if q < 31381915 then (if q < 31285552 then (if q < 31147387 then (q == 31055088) else (q == 31147387)) else (if q < 31301818 then (q == 31285552) else (if q < 31379107 then (q == 31301818) else (q == 31379107)))) else (if q < 31489718 then (if q < 31403628 then (q == 31381915) else (if q < 31452748 then (q == 31403628) else (q == 31452748))) else (if q < 31490617 then (q == 31489718) else (if q < 31508559 then (q == 31490617) else (q == 31508559)))))) else (if q < 32039520 then (if q < 31814058 then (if q < 31737020 then (if q < 31718179 then (q == 31613181) else (q == 31718179)) else (if q < 31783279 then (q == 31737020) else (if q < 31785889 then (q == 31783279) else (q == 31785889)))) else (if q < 31872324 then (if q < 31864787 then (q == 31814058) else (if q < 31869422 then (q == 31864787) else (q == 31869422))) else (if q < 31983967 then (q == 31872324) else (if q < 32031983 then (q == 31983967) else (q == 32031983))))) else (if q < 32151163 then (if q < 32048710 then (if q < 32048132 then (q == 32039520) else (q == 32048132)) else (if q < 32066652 then (q == 32048710) else (if q < 32129450 then (q == 32066652) else (q == 32129450)))) else (if q < 32394303 then (if q < 32237253 then (q == 32151163) else (if q < 32304951 then (q == 32237253) else (q == 32304951))) else (if q < 32484304 then (q == 32394303) else (if q < 32499496 then (q == 32484304) else (q == 32499496)))))))))) else (if q < 42071831 then (if q < 36466816 then (if q < 34432127 then (if q < 33419739 then (if q < 32913377 then (if q < 32672204 then (if q < 32561593 then (if q < 32503005 then (q == 32502106) else (q == 32503005)) else (if q < 32612322 then (q == 32561593) else (if q < 32619859 then (q == 32612322) else (q == 32619859)))) else (if q < 32832637 then (if q < 32795667 then (q == 32672204) else (q == 32795667)) else (if q < 32884712 then (q == 32832637) else (if q < 32900665 then (q == 32884712) else (q == 32900665))))) else (if q < 33141838 then (if q < 33051908 then (if q < 32956476 then (q == 32913377) else (q == 32956476)) else (if q < 33052486 then (q == 33051908) else (if q < 33061098 then (q == 33052486) else (q == 33061098)))) else (if q < 33249641 then (if q < 33231196 then (q == 33141838) else (if q < 33249138 then (q == 33231196) else (q == 33249138))) else (if q < 33252543 then (q == 33249641) else (if q < 33317339 then (q == 33252543) else (q == 33317339)))))) else (if q < 33836413 then (if q < 33580172 then (if q < 33487437 then (if q < 33471470 then (q == 33419739) else (q == 33471470)) else (if q < 33514569 then (q == 33487437) else (if q < 33514786 then (q == 33514569) else (q == 33514786)))) else (if q < 33684592 then (if q < 33632247 then (q == 33580172) else (if q < 33681982 then (q == 33632247) else (q == 33681982))) else (if q < 33685170 then (q == 33684592) else (if q < 33704011 then (q == 33685170) else (q == 33704011))))) else (if q < 34234972 then (if q < 34015123 then (if q < 33947413 then (q == 33836413) else (q == 33947413)) else (if q < 34064874 then (q == 34015123) else (if q < 34067776 then (q == 34064874) else (q == 34067776)))) else (if q < 34262321 then (if q < 34243584 then (q == 34234972) else (if q < 34262104 then (q == 34243584) else (q == 34262104))) else (if q < 34264931 then (q == 34262321) else (if q < 34361294 then (q == 34264931) else (q == 34361294))))))) else (if q < 35284330 then (if q < 34851703 then (if q < 34653956 then (if q < 34518562 then (if q < 34499825 then (q == 34432127) else (q == 34499825)) else (if q < 34583305 then (q == 34518562) else (if q < 34585915 then (q == 34583305) else (q == 34585915)))) else (if q < 34697055 then (if q < 34694948 then (q == 34653956) else (q == 34694948)) else (if q < 34697558 then (q == 34697055) else (if q < 34762658 then (q == 34697558) else (q == 34762658))))) else (if q < 35028089 then (if q < 34919387 then (if q < 34867656 then (q == 34851703) else (q == 34867656)) else (if q < 34928992 then (q == 34919387) else (if q < 35018899 then (q == 34928992) else (q == 35018899)))) else (if q < 35129899 then (if q < 35080164 then (q == 35028089) else (if q < 35108829 then (q == 35080164) else (q == 35108829))) else (if q < 35247360 then (q == 35129899) else (if q < 35268064 then (q == 35247360) else (q == 35268064)))))) else (if q < 35877434 then (if q < 35598595 then (if q < 35361619 then (if q < 35333450 then (q == 35284330) else (q == 35333450)) else (if q < 35444590 then (q == 35361619) else (if q < 35595693 then (q == 35444590) else (q == 35595693)))) else (if q < 35710238 then (if q < 35599238 then (q == 35598595) else (if q < 35666922 then (q == 35599238) else (q == 35666922))) else (if q < 35765791 then (q == 35710238) else (if q < 35768401 then (q == 35765791) else (q == 35768401))))) else (if q < 36031865 then (if q < 35966479 then (if q < 35880044 then (q == 35877434) else (q == 35880044)) else (if q < 36015599 then (q == 35966479) else (if q < 36031222 then (q == 36015599) else (q == 36031222)))) else (if q < 36346130 then (if q < 36101873 then (q == 36031865) else (if q < 36210575 then (q == 36101873) else (q == 36210575))) else (if q < 36348740 then (q == 36346130) else (if q < 36376909 then (q == 36348740) else (q == 36376909)))))))) else (if q < 39062676 then (if q < 37791145 then (if q < 36849408 then (if q < 36610983 then (if q < 36544105 then (if q < 36515936 then (q == 36466816) else (q == 36515936)) else (if q < 36594834 then (q == 36544105) else (if q < 36602371 then (q == 36594834) else (q == 36602371)))) else (if q < 36778179 then (if q < 36714014 then (q == 36610983) else (q == 36714014)) else (if q < 36778757 then (q == 36778179) else (if q < 36781367 then (q == 36778757) else (q == 36781367))))) else (if q < 37214351 then (if q < 37047155 then (if q < 37043610 then (q == 36849408) else (q == 37043610)) else (if q < 37124444 then (q == 37047155) else (if q < 37213708 then (q == 37124444) else (q == 37213708)))) else (if q < 37463516 then (if q < 37235055 then (q == 37214351) else (if q < 37358518 then (q == 37235055) else (q == 37358518))) else (if q < 37562684 then (q == 37463516) else (if q < 37614759 then (q == 37562684) else (q == 37614759)))))) else (if q < 38247443 then (if q < 37963853 then (if q < 37794047 then (if q < 37793148 then (q == 37791145) else (q == 37793148)) else (if q < 37811989 then (q == 37794047) else (if q < 37961243 then (q == 37811989) else (q == 37961243)))) else (if q < 38226096 then (if q < 37982590 then (q == 37963853) else (if q < 38050288 then (q == 37982590) else (q == 38050288))) else (if q < 38244616 then (q == 38226096) else (if q < 38244833 then (q == 38244616) else (q == 38244833))))) else (if q < 38805536 then (if q < 38577974 then (if q < 38540683 then (q == 38247443) else (q == 38540683)) else (if q < 38745170 then (q == 38577974) else (if q < 38797823 then (q == 38745170) else (q == 38797823)))) else (if q < 38975634 then (if q < 38806435 then (q == 38805536) else (if q < 38973631 then (q == 38806435) else (q == 38973631))) else (if q < 38994978 then (q == 38975634) else (if q < 39010601 then (q == 38994978) else (q == 39010601))))))) else (if q < 40442895 then (if q < 39723169 then (if q < 39430507 then (if q < 39259906 then (if q < 39216807 then (q == 39062676) else (q == 39216807)) else (if q < 39325509 then (q == 39259906) else (if q < 39427102 then (q == 39325509) else (q == 39427102)))) else (if q < 39581750 then (if q < 39553071 then (q == 39430507) else (q == 39553071)) else (if q < 39649434 then (q == 39581750) else (if q < 39692750 then (q == 39649434) else (q == 39692750))))) else (if q < 40007441 then (if q < 39810211 then (if q < 39758136 then (q == 39723169) else (q == 39758136)) else (if q < 39988022 then (q == 39810211) else (if q < 39988600 then (q == 39988022) else (q == 39988600)))) else (if q < 40328642 then (if q < 40139843 then (q == 40007441) else (if q < 40193087 then (q == 40139843) else (q == 40193087))) else (if q < 40331252 then (q == 40328642) else (if q < 40440285 then (q == 40331252) else (q == 40440285)))))) else (if q < 41106956 then (if q < 40831920 then (if q < 40735557 then (if q < 40664724 then (q == 40442895) else (q == 40664724)) else (if q < 40772527 then (q == 40735557) else (if q < 40773426 then (q == 40772527) else (q == 40773426)))) else (if q < 41000988 then (if q < 40889345 then (q == 40831920) else (if q < 40940622 then (q == 40889345) else (q == 40940622))) else (if q < 41029667 then (q == 41000988) else (if q < 41078787 then (q == 41029667) else (q == 41078787))))) else (if q < 41520062 then (if q < 41322329 then (if q < 41171086 then (q == 41106956) else (q == 41171086)) else (if q < 41341030 then (q == 41322329) else (if q < 41412259 then (q == 41341030) else (q == 41412259)))) else (if q < 41776559 then (if q < 41587760 then (q == 41520062) else (if q < 41636880 then (q == 41587760) else (q == 41636880))) else (if q < 41777202 then (q == 41776559) else (if q < 41955013 then (q == 41777202) else (q == 41955013))))))))) else (if q < 49349208 then (if q < 45503473 then (if q < 43868724 then (if q < 42856336 then (if q < 42526704 then (if q < 42335295 then (if q < 42183474 then (q == 42071831) else (q == 42183474)) else (if q < 42523195 then (q == 42335295) else (if q < 42524094 then (q == 42523195) else (q == 42524094)))) else (if q < 42770246 then (if q < 42702548 then (q == 42526704) else (q == 42702548)) else (if q < 42788947 then (q == 42770246) else (if q < 42819366 then (q == 42788947) else (q == 42819366))))) else (if q < 43535583 then (if q < 43084797 then (if q < 42967979 then (q == 42856336) else (q == 42967979)) else (if q < 43308021 then (q == 43084797) else (if q < 43517781 then (q == 43308021) else (q == 43517781)))) else (if q < 43603871 then (if q < 43536482 then (q == 43535583) else (if q < 43538485 then (q == 43536482) else (q == 43538485))) else (if q < 43705681 then (q == 43603871) else (if q < 43866114 then (q == 43705681) else (q == 43866114)))))) else (if q < 44755938 then (if q < 44267283 then (if q < 43989953 then (if q < 43971112 then (q == 43868724) else (q == 43971112)) else (if q < 44038822 then (q == 43989953) else (if q < 44150465 then (q == 44038822) else (q == 44150465)))) else (if q < 44616259 then (if q < 44286020 then (q == 44267283) else (if q < 44550873 then (q == 44286020) else (q == 44550873))) else (if q < 44718069 then (q == 44616259) else (if q < 44718647 then (q == 44718069) else (q == 44718647))))) else (if q < 45051788 then (if q < 44983500 then (if q < 44786357 then (q == 44755938) else (q == 44786357)) else (if q < 45048600 then (q == 44983500) else (if q < 45051210 then (q == 45048600) else (q == 45051210)))) else (if q < 45314031 then (if q < 45153598 then (q == 45051788) else (if q < 45298408 then (q == 45153598) else (q == 45298408))) else (if q < 45394771 then (q == 45314031) else (if q < 45502574 then (q == 45394771) else (q == 45502574))))))) else (if q < 47244052 then (if q < 46234274 then (if q < 45885180 then (if q < 45731035 then (if q < 45619392 then (q == 45503473) else (q == 45619392)) else (if q < 45733937 then (q == 45731035) else (if q < 45798745 then (q == 45733937) else (q == 45798745)))) else (if q < 46061566 then (if q < 45901133 then (q == 45885180) else (q == 45901133)) else (if q < 46064176 then (q == 46061566) else (if q < 46165986 then (q == 46064176) else (q == 46165986))))) else (if q < 46685060 then (if q < 46496517 then (if q < 46317807 then (q == 46234274) else (q == 46317807)) else (if q < 46517864 then (q == 46496517) else (if q < 46634682 then (q == 46517864) else (q == 46634682)))) else (if q < 46913521 then (if q < 46746325 then (q == 46685060) else (if q < 46801878 then (q == 46746325) else (q == 46801878))) else (if q < 46950491 then (q == 46913521) else (if q < 47067309 then (q == 46950491) else (q == 47067309)))))) else (if q < 48249795 then (if q < 47500293 then (if q < 47265399 then (if q < 47246662 then (q == 47244052) else (q == 47246662)) else (if q < 47333097 then (q == 47265399) else (if q < 47382217 then (q == 47333097) else (q == 47382217)))) else (if q < 47814844 then (if q < 47586383 then (q == 47500293) else (if q < 47698026 then (q == 47586383) else (q == 47698026))) else (if q < 48080632 then (q == 47814844) else (if q < 48132977 then (q == 48080632) else (q == 48132977))))) else (if q < 48768869 then (if q < 48598771 then (if q < 48268532 then (q == 48249795) else (q == 48268532)) else (if q < 48601673 then (q == 48598771) else (if q < 48713316 then (q == 48601673) else (q == 48713316)))) else (if q < 48997330 then (if q < 48830134 then (q == 48768869) else (if q < 48880512 then (q == 48830134) else (q == 48880512))) else (if q < 49034300 then (q == 48997330) else (if q < 49280920 then (q == 49034300) else (q == 49280920)))))))) else (if q < 55789415 then (if q < 51806004 then (if q < 50463984 then (if q < 49781835 then (if q < 49614061 then (if q < 49611451 then (q == 49349208) else (q == 49611451)) else (if q < 49716449 then (q == 49614061) else (if q < 49781257 then (q == 49716449) else (q == 49781257)))) else (if q < 50046688 then (if q < 50044078 then (q == 49781835) else (q == 50044078)) else (if q < 50216786 then (q == 50046688) else (if q < 50361596 then (q == 50216786) else (q == 50361596))))) else (if q < 51059368 then (if q < 50794223 then (if q < 50728837 then (q == 50463984) else (q == 50728837)) else (if q < 50797125 then (q == 50794223) else (if q < 50964321 then (q == 50797125) else (q == 50964321)))) else (if q < 51247911 then (if q < 51226564 then (q == 51059368) else (if q < 51229174 then (q == 51226564) else (q == 51229174))) else (if q < 51364729 then (q == 51247911) else (if q < 51476372 then (q == 51364729) else (q == 51476372)))))) else (if q < 53560181 then (if q < 52695828 then (if q < 51809513 then (if q < 51806903 then (q == 51806004) else (q == 51806903)) else (if q < 51976709 then (q == 51809513) else (if q < 52063144 then (q == 51976709) else (q == 52063144)))) else (if q < 53253921 then (if q < 52812646 then (q == 52695828) else (if q < 52988490 then (q == 52812646) else (q == 52988490))) else (if q < 53331720 then (q == 53253921) else (if q < 53443363 then (q == 53331720) else (q == 53443363))))) else (if q < 54779637 then (if q < 54001456 then (if q < 53889813 then (q == 53560181) else (q == 53889813)) else (if q < 54344108 then (q == 54001456) else (if q < 54436407 then (q == 54344108) else (q == 54436407)))) else (if q < 55183942 then (if q < 54902201 then (q == 54779637) else (if q < 55072299 then (q == 54902201) else (q == 55072299))) else (if q < 55337730 then (q == 55183942) else (if q < 55527172 then (q == 55337730) else (q == 55527172))))))) else (if q < 60067777 then (if q < 57551341 then (if q < 56520216 then (if q < 56084687 then (if q < 55792025 then (q == 55789415) else (q == 55792025)) else (if q < 56085265 then (q == 56084687) else (if q < 56350118 then (q == 56085265) else (q == 56350118)))) else (if q < 57097653 then (if q < 56539560 then (q == 56520216) else (if q < 56869192 then (q == 56539560) else (q == 56869192))) else (if q < 57267751 then (q == 57097653) else (if q < 57532604 then (q == 57267751) else (q == 57532604))))) else (if q < 58999258 then (if q < 58051678 then (if q < 57983968 then (q == 57551341) else (q == 57983968)) else (if q < 58280139 then (q == 58051678) else (if q < 58317109 then (q == 58280139) else (q == 58317109)))) else (if q < 59499595 then (if q < 59064644 then (q == 58999258) else (if q < 59166454 then (q == 59064644) else (q == 59166454))) else (if q < 59635150 then (q == 59499595) else (if q < 59746793 then (q == 59635150) else (q == 59746793)))))) else (if q < 63047156 then (if q < 61250263 then (if q < 60647538 then (if q < 60247130 then (q == 60067777) else (q == 60247130)) else (if q < 61080165 then (q == 60647538) else (if q < 61083067 then (q == 61080165) else (q == 61083067)))) else (if q < 62262651 then (if q < 61830602 then (q == 61250263) else (if q < 62095455 then (q == 61830602) else (q == 62095455))) else (if q < 62614529 then (q == 62262651) else (if q < 62842990 then (q == 62614529) else (q == 62842990))))) else (if q < 65813114 then (if q < 64062446 then (if q < 63729305 then (q == 63047156) else (q == 63729305)) else (if q < 64229642 then (q == 64062446) else (if q < 64809981 then (q == 64229642) else (q == 64809981)))) else (if q < 69350586 then (if q < 66825502 then (q == 65813114) else (if q < 68792493 then (q == 66825502) else (q == 68792493))) else (if q < 70533072 then (q == 69350586) else (if q < 75095923 then (q == 70533072) else (q == 75095923)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 253874911 21207529 hit4) (upCost.drop 0) 4 71939043 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 14) 2 75095923 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 14) 1 55563970 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 13) 2 75095923 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 75095923 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 75095923 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 13) 1 55863489 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 12) 2 75095923 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 75095923 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 75095923 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 12) 1 56354942 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 11) 2 75095923 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 75095923 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 75095923 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 11) 1 56900278 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 10) 2 75095923 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 75095923 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 75095923 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 10) 1 57094684 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 9) 2 75095923 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 75095923 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 75095923 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 9) 1 58167935 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 8) 2 75095923 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 75095923 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 75095923 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 8) 1 58403871 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 7) 2 75095923 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 75095923 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 75095923 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 7) 1 58898248 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 6) 2 75095923 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 75095923 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 75095923 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 6) 1 59157001 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 5) 2 75095923 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 75095923 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 75095923 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 5) 1 60881502 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 4) 2 75095923 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 2 75095923 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 2 75095923 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 4) 1 62926727 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 3) 2 75095923 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 4) 2 75095923 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 4) 2 75095923 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 3) 1 63686162 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 2) 2 75095923 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 3) 2 75095923 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 3) 2 75095923 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 2) 1 64081248 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 1) 2 75095923 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 2) 2 75095923 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 2) 2 75095923 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 1) 1 64903069 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 2 75095923 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 1) 2 75095923 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 1) 2 75095923 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 253874911 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 253874911 93146572 2 4 21207529 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([10192854,11014675] : List ℕ).toFinset downCost.toFinset 2 11014675 21207529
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := SparseExchangePoints.answer
