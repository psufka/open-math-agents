import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 250017334+97004149 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 27859537 then (if q < 22716384 then (if q < 20839300 then (if q < 19854904 then (if q < 19418515 then (if q < 19252852 then (if q < 19172112 then (if q < 19135142 then (if q < 19107369 then (q == 19086022) else (q == 19107369)) else (if q < 19165921 then (q == 19135142) else (q == 19165921))) else (if q < 19184658 then (if q < 19175053 then (q == 19172112) else (q == 19175053)) else (if q < 19216650 then (q == 19184658) else (if q < 19224187 then (q == 19216650) else (q == 19224187))))) else (if q < 19335830 then (if q < 19283755 then (if q < 19274565 then (q == 19252852) else (q == 19274565)) else (if q < 19295951 then (q == 19283755) else (q == 19295951))) else (if q < 19383846 then (if q < 19364495 then (q == 19335830) else (q == 19364495)) else (if q < 19391383 then (q == 19383846) else (if q < 19400573 then (q == 19391383) else (q == 19400573)))))) else (if q < 19684995 then (if q < 19539996 then (if q < 19503026 then (if q < 19481313 then (q == 19418515) else (q == 19481313)) else (if q < 19535294 then (q == 19503026) else (q == 19535294))) else (if q < 19589116 then (if q < 19588613 then (q == 19539996) else (q == 19588613)) else (if q < 19617285 then (q == 19589116) else (if q < 19656814 then (q == 19617285) else (q == 19656814))))) else (if q < 19833557 then (if q < 19735724 then (if q < 19700256 then (q == 19684995) else (q == 19700256)) else (if q < 19810945 then (q == 19735724) else (q == 19810945))) else (if q < 19851359 then (if q < 19836167 then (q == 19833557) else (q == 19836167)) else (if q < 19854044 then (q == 19851359) else (if q < 19854261 then (q == 19854044) else (q == 19854261))))))) else (if q < 20308339 then (if q < 20043486 then (if q < 19950426 then (if q < 19919647 then (if q < 19913456 then (q == 19854904) else (q == 19913456)) else (if q < 19922588 then (q == 19919647) else (q == 19922588))) else (if q < 19971722 then (if q < 19964185 then (q == 19950426) else (q == 19964185)) else (if q < 20021457 then (q == 19971722) else (if q < 20024067 then (q == 20021457) else (q == 20024067))))) else (if q < 20184500 then (if q < 20168351 then (if q < 20093387 then (q == 20043486) else (q == 20093387)) else (if q < 20175888 then (q == 20168351) else (q == 20175888))) else (if q < 20286888 then (if q < 20265240 then (q == 20184500) else (q == 20265240)) else (if q < 20287531 then (q == 20286888) else (if q < 20305729 then (q == 20287531) else (q == 20305729)))))) else (if q < 20604406 then (if q < 20466241 then (if q < 20357539 then (if q < 20354598 then (q == 20308339) else (q == 20354598)) else (if q < 20404349 then (q == 20357539) else (q == 20404349))) else (if q < 20601001 then (if q < 20583059 then (q == 20466241) else (q == 20583059)) else (if q < 20601579 then (q == 20601001) else (if q < 20601796 then (q == 20601579) else (q == 20601796))))) else (if q < 20722482 then (if q < 20697961 then (if q < 20632575 then (q == 20604406) else (q == 20632575)) else (if q < 20700769 then (q == 20697961) else (q == 20700769))) else (if q < 20773091 then (if q < 20771602 then (q == 20722482) else (q == 20771602)) else (if q < 20799771 then (q == 20773091) else (if q < 20823333 then (q == 20799771) else (q == 20823333)))))))) else (if q < 21623805 then (if q < 21258862 then (if q < 21036530 then (if q < 20866649 then (if q < 20858037 then (if q < 20850500 then (q == 20839300) else (q == 20850500)) else (if q < 20866432 then (q == 20858037) else (q == 20866432))) else (if q < 20993431 then (if q < 20932035 then (q == 20866649) else (q == 20932035)) else (if q < 21033845 then (q == 20993431) else (if q < 21034423 then (q == 21033845) else (q == 21034423))))) else (if q < 21105074 then (if q < 21055874 then (if q < 21037033 then (q == 21036530) else (q == 21037033)) else (if q < 21102133 then (q == 21055874) else (q == 21102133))) else (if q < 21183641 then (if q < 21132912 then (q == 21105074) else (q == 21132912)) else (if q < 21188276 then (q == 21183641) else (if q < 21191178 then (q == 21188276) else (q == 21191178)))))) else (if q < 21380110 then (if q < 21302821 then (if q < 21275873 then (if q < 21268467 then (q == 21258862) else (q == 21268467)) else (if q < 21299276 then (q == 21275873) else (q == 21299276))) else (if q < 21358374 then (if q < 21350837 then (q == 21302821) else (q == 21350837)) else (if q < 21366986 then (q == 21358374) else (if q < 21367564 then (q == 21366986) else (q == 21367564))))) else (if q < 21469374 then (if q < 21419639 then (if q < 21385506 then (q == 21380110) else (q == 21385506)) else (if q < 21448304 then (q == 21419639) else (q == 21448304))) else (if q < 21586835 then (if q < 21470017 then (q == 21469374) else (q == 21470017)) else (if q < 21613967 then (q == 21586835) else (if q < 21614184 then (q == 21613967) else (q == 21614184))))))) else (if q < 22200956 then (if q < 21935168 then (if q < 21784065 then (if q < 21710547 then (if q < 21701094 then (q == 21623805) else (q == 21701094)) else (if q < 21713157 then (q == 21710547) else (q == 21713157))) else (if q < 21870425 then (if q < 21818350 then (q == 21784065) else (q == 21818350)) else (if q < 21880447 then (q == 21870425) else (if q < 21931176 then (q == 21880447) else (q == 21931176))))) else (if q < 22046811 then (if q < 22005819 then (if q < 21938713 then (q == 21935168) else (q == 21938713)) else (if q < 22006397 then (q == 22005819) else (q == 22006397))) else (if q < 22049713 then (if q < 22048918 then (q == 22046811) else (q == 22048918)) else (if q < 22067655 then (q == 22049713) else (if q < 22114521 then (q == 22067655) else (q == 22114521)))))) else (if q < 22379952 then (if q < 22271250 then (if q < 22216909 then (if q < 22203566 then (q == 22200956) else (q == 22203566)) else (if q < 22219519 then (q == 22216909) else (q == 22219519))) else (if q < 22305954 then (if q < 22280855 then (q == 22271250) else (q == 22280855)) else (if q < 22370762 then (q == 22305954) else (if q < 22371340 then (q == 22370762) else (q == 22371340))))) else (if q < 22550050 then (if q < 22460692 then (if q < 22441348 then (q == 22379952) else (q == 22441348)) else (if q < 22481762 then (q == 22460692) else (if q < 22500282 then (q == 22481762) else (q == 22500282)))) else (if q < 22633583 then (if q < 22567992 then (q == 22550050) else (q == 22567992)) else (if q < 22636193 then (q == 22633583) else (if q < 22713482 then (q == 22636193) else (q == 22713482))))))))) else (if q < 25145910 then (if q < 23837416 then (if q < 23318342 then (if q < 22951101 then (if q < 22833423 then (if q < 22796453 then (if q < 22790324 then (q == 22716384) else (q == 22790324)) else (if q < 22806291 then (q == 22796453) else (q == 22806291))) else (if q < 22883580 then (if q < 22833640 then (q == 22833423) else (q == 22833640)) else (if q < 22934309 then (q == 22883580) else (if q < 22950458 then (q == 22934309) else (q == 22950458))))) else (if q < 23062101 then (if q < 23018785 then (if q < 23000836 then (q == 22951101) else (q == 23000836)) else (if q < 23053489 then (q == 23018785) else (q == 23053489))) else (if q < 23188883 then (if q < 23117654 then (q == 23062101) else (q == 23117654)) else (if q < 23229297 then (q == 23188883) else (if q < 23266267 then (q == 23229297) else (q == 23266267)))))) else (if q < 23562438 then (if q < 23453736 then (if q < 23383728 then (if q < 23383085 then (q == 23318342) else (q == 23383085)) else (if q < 23386630 then (q == 23383728) else (q == 23386630))) else (if q < 23472473 then (if q < 23463919 then (q == 23453736) else (q == 23463919)) else (if q < 23515572 then (q == 23472473) else (if q < 23553826 then (q == 23515572) else (q == 23553826))))) else (if q < 23682768 then (if q < 23581175 then (if q < 23580958 then (q == 23562438) else (q == 23580958)) else (if q < 23648873 then (q == 23581175) else (q == 23648873))) else (if q < 23728772 then (if q < 23697993 then (q == 23682768) else (q == 23697993)) else (if q < 23816069 then (q == 23728772) else (if q < 23818679 then (q == 23816069) else (q == 23818679))))))) else (if q < 24399018 then (if q < 24065877 then (if q < 23946697 then (if q < 23902159 then (if q < 23895968 then (q == 23837416) else (q == 23895968)) else (if q < 23905100 then (q == 23902159) else (q == 23905100))) else (if q < 23972810 then (if q < 23954234 then (q == 23946697) else (q == 23954234)) else (if q < 24013802 then (q == 23972810) else (if q < 24015909 then (q == 24013802) else (q == 24015909))))) else (if q < 24238241 then (if q < 24151464 then (if q < 24130620 then (q == 24065877) else (q == 24130620)) else (if q < 24201271 then (q == 24151464) else (q == 24201271))) else (if q < 24263107 then (if q < 24247846 then (q == 24238241) else (q == 24247846)) else (if q < 24395509 then (q == 24263107) else (if q < 24396408 then (q == 24395509) else (q == 24396408)))))) else (if q < 24763444 then (if q < 24566214 then (if q < 24476307 then (if q < 24448753 then (q == 24399018) else (q == 24448753)) else (if q < 24565571 then (q == 24476307) else (q == 24565571))) else (if q < 24584308 then (if q < 24584091 then (q == 24566214) else (q == 24584091)) else (if q < 24586918 then (q == 24584308) else (if q < 24680473 then (q == 24586918) else (q == 24680473))))) else (if q < 24985776 then (if q < 24917449 then (if q < 24914547 then (q == 24763444) else (q == 24914547)) else (if q < 24920390 then (q == 24917449) else (q == 24920390))) else (if q < 25084645 then (if q < 25029092 then (q == 24985776) else (q == 25029092)) else (if q < 25087586 then (q == 25084645) else (if q < 25145011 then (q == 25087586) else (q == 25145011)))))))) else (if q < 26443298 then (if q < 25766577 then (if q < 25420727 then (if q < 25313106 then (if q < 25196288 then (if q < 25163852 then (q == 25145910) else (q == 25163852)) else (if q < 25285333 then (q == 25196288) else (q == 25285333))) else (if q < 25350076 then (if q < 25334453 then (q == 25313106) else (q == 25334453)) else (if q < 25362622 then (q == 25350076) else (if q < 25402151 then (q == 25362622) else (q == 25402151))))) else (if q < 25596696 then (if q < 25577995 then (if q < 25556282 then (q == 25420727) else (q == 25556282)) else (if q < 25596479 then (q == 25577995) else (q == 25596479))) else (if q < 25664984 then (if q < 25599381 then (q == 25596696) else (q == 25599381)) else (if q < 25667925 then (q == 25664984) else (if q < 25695763 then (q == 25667925) else (q == 25695763)))))) else (if q < 26032225 then (if q < 25892546 then (if q < 25843426 then (if q < 25838724 then (q == 25766577) else (q == 25838724)) else (if q < 25862959 then (q == 25843426) else (q == 25862959))) else (if q < 25921225 then (if q < 25913688 then (q == 25892546) else (q == 25913688)) else (if q < 25929837 then (q == 25921225) else (if q < 25988909 then (q == 25929837) else (q == 25988909))))) else (if q < 26149686 then (if q < 26097033 then (if q < 26032868 then (q == 26032225) else (q == 26032868)) else (if q < 26097611 then (q == 26097033) else (q == 26097611))) else (if q < 26327497 then (if q < 26168262 then (q == 26149686) else (q == 26168262)) else (if q < 26346916 then (q == 26327497) else (if q < 26362464 then (q == 26346916) else (q == 26362464))))))) else (if q < 27112002 then (if q < 26779760 then (if q < 26568670 then (if q < 26479318 then (if q < 26471781 then (q == 26443298) else (q == 26471781)) else (if q < 26532562 then (q == 26479318) else (q == 26532562))) else (if q < 26611769 then (if q < 26590961 then (q == 26568670) else (q == 26590961)) else (if q < 26677372 then (q == 26611769) else (if q < 26778965 then (q == 26677372) else (q == 26778965))))) else (if q < 27004199 then (if q < 26933613 then (if q < 26782370 then (q == 26779760) else (q == 26782370)) else (if q < 27001297 then (q == 26933613) else (q == 27001297))) else (if q < 27044613 then (if q < 27025912 then (q == 27004199) else (q == 27025912)) else (if q < 27075032 then (q == 27044613) else (if q < 27109999 then (q == 27075032) else (q == 27109999)))))) else (if q < 27491706 then (if q < 27280097 then (if q < 27130843 then (if q < 27112901 then (q == 27112002) else (q == 27112901)) else (if q < 27171395 then (q == 27130843) else (q == 27171395))) else (if q < 27359304 then (if q < 27340463 then (q == 27280097) else (q == 27340463)) else (if q < 27369142 then (q == 27359304) else (if q < 27446431 then (q == 27369142) else (q == 27446431))))) else (if q < 27661804 then (if q < 27563470 then (if q < 27544950 then (q == 27491706) else (q == 27544950)) else (if q < 27563687 then (q == 27563470) else (if q < 27654267 then (q == 27563687) else (q == 27654267)))) else (if q < 27751734 then (if q < 27680505 then (q == 27661804) else (q == 27680505)) else (if q < 27773447 then (q == 27751734) else (if q < 27792148 then (q == 27773447) else (q == 27792148)))))))))) else (if q < 35636661 then (if q < 31502328 then (if q < 29650437 then (if q < 28674770 then (if q < 28292485 then (if q < 28121780 then (if q < 28016587 then (if q < 27927235 then (q == 27859537) else (q == 27927235)) else (if q < 28116677 then (q == 28016587) else (q == 28116677))) else (if q < 28125289 then (if q < 28124390 then (q == 28121780) else (q == 28124390)) else (if q < 28183783 then (q == 28125289) else (if q < 28245619 then (q == 28183783) else (q == 28245619))))) else (if q < 28458819 then (if q < 28378920 then (if q < 28294488 then (q == 28292485) else (q == 28294488)) else (if q < 28381530 then (q == 28378920) else (q == 28381530))) else (if q < 28535661 then (if q < 28522949 then (q == 28458819) else (q == 28522949)) else (if q < 28578760 then (q == 28535661) else (if q < 28674192 then (q == 28578760) else (q == 28674192)))))) else (if q < 29128422 then (if q < 28939623 then (if q < 28764122 then (if q < 28745956 then (q == 28674770) else (q == 28745956)) else (if q < 28871925 then (q == 28764122) else (q == 28871925))) else (if q < 29011604 then (if q < 28968288 then (q == 28939623) else (q == 28968288)) else (if q < 29042023 then (q == 29011604) else (if q < 29109721 then (q == 29042023) else (q == 29109721))))) else (if q < 29307454 then (if q < 29304266 then (if q < 29129065 then (q == 29128422) else (q == 29129065)) else (if q < 29306876 then (q == 29304266) else (q == 29306876))) else (if q < 29458697 then (if q < 29326295 then (q == 29307454) else (q == 29326295)) else (if q < 29569697 then (q == 29458697) else (if q < 29647496 then (q == 29569697) else (q == 29647496))))))) else (if q < 30573473 then (if q < 30140846 then (if q < 29875058 then (if q < 29759139 then (if q < 29687158 then (q == 29650437) else (q == 29687158)) else (if q < 29857256 then (q == 29759139) else (q == 29857256))) else (if q < 29983578 then (if q < 29875957 then (q == 29875058) else (q == 29875957)) else (if q < 30054411 then (q == 29983578) else (if q < 30122109 then (q == 30054411) else (q == 30122109))))) else (if q < 30317232 then (if q < 30205589 then (if q < 30150774 then (q == 30140846) else (q == 30150774)) else (if q < 30208199 then (q == 30205589) else (q == 30208199))) else (if q < 30329428 then (if q < 30319842 then (q == 30317232) else (q == 30319842)) else (if q < 30425810 then (q == 30329428) else (if q < 30489940 then (q == 30425810) else (q == 30489940)))))) else (if q < 30983903 then (if q < 30752183 then (if q < 30659884 then (if q < 30641183 then (q == 30573473) else (q == 30641183)) else (if q < 30731113 then (q == 30659884) else (q == 30731113))) else (if q < 30890348 then (if q < 30869644 then (q == 30752183) else (q == 30869644)) else (if q < 30906614 then (q == 30890348) else (if q < 30955734 then (q == 30906614) else (q == 30955734))))) else (if q < 31322975 then (if q < 31095413 then (if q < 31057544 then (q == 30983903) else (q == 31057544)) else (if q < 31217977 then (q == 31095413) else (q == 31217977))) else (if q < 31388075 then (if q < 31341816 then (q == 31322975) else (q == 31341816)) else (if q < 31390685 then (q == 31388075) else (if q < 31499718 then (q == 31390685) else (q == 31499718)))))))) else (if q < 33413429 then (if q < 32401041 then (if q < 32070510 then (if q < 31654149 then (if q < 31637883 then (if q < 31588763 then (q == 31502328) else (q == 31588763)) else (if q < 31653506 then (q == 31637883) else (q == 31653506))) else (if q < 31755959 then (if q < 31734246 then (q == 31654149) else (q == 31734246)) else (if q < 31842049 then (q == 31755959) else (if q < 31842948 then (q == 31842049) else (q == 31842948))))) else (if q < 32166389 then (if q < 32107801 then (if q < 32089100 then (q == 32070510) else (q == 32089100)) else (if q < 32138220 then (q == 32107801) else (q == 32138220))) else (if q < 32224655 then (if q < 32217118 then (q == 32166389) else (q == 32217118)) else (if q < 32336298 then (q == 32224655) else (if q < 32400463 then (q == 32336298) else (q == 32400463)))))) else (if q < 32855336 then (if q < 32665894 then (if q < 32505461 then (if q < 32403651 then (q == 32401041) else (q == 32403651)) else (if q < 32657282 then (q == 32505461) else (q == 32657282))) else (if q < 32835992 then (if q < 32746634 then (q == 32665894) else (q == 32746634)) else (if q < 32836635 then (q == 32835992) else (if q < 32854437 then (q == 32836635) else (q == 32854437))))) else (if q < 33184968 then (if q < 33024535 then (if q < 32857339 then (q == 32855336) else (q == 32857339)) else (if q < 33085800 then (q == 33024535) else (q == 33085800))) else (if q < 33252996 then (if q < 33237043 then (q == 33184968) else (q == 33237043)) else (if q < 33289966 then (q == 33252996) else (if q < 33308807 then (q == 33289966) else (q == 33308807))))))) else (if q < 34595915 then (if q < 33867117 then (if q < 33669670 then (if q < 33586137 then (if q < 33583527 then (q == 33413429) else (q == 33583527)) else (if q < 33604874 then (q == 33586137) else (q == 33604874))) else (if q < 33839768 then (if q < 33672572 then (q == 33669670) else (q == 33672572)) else (if q < 33848380 then (q == 33839768) else (if q < 33866900 then (q == 33848380) else (q == 33866900))))) else (if q < 34299744 then (if q < 34036923 then (if q < 33869727 then (q == 33867117) else (q == 33869727)) else (if q < 34037501 then (q == 34036923) else (q == 34037501))) else (if q < 34367454 then (if q < 34302354 then (q == 34299744) else (q == 34302354)) else (if q < 34420107 then (q == 34367454) else (if q < 34472452 then (q == 34420107) else (q == 34472452)))))) else (if q < 35052791 then (if q < 34713625 then (if q < 34632885 then (if q < 34617262 then (q == 34595915) else (q == 34617262)) else (if q < 34684960 then (q == 34632885) else (q == 34684960))) else (if q < 34938246 then (if q < 34852156 then (q == 34713625) else (q == 34852156)) else (if q < 35049386 then (q == 34938246) else (if q < 35049889 then (q == 35049386) else (q == 35049889))))) else (if q < 35380420 then (if q < 35219987 then (if q < 35204034 then (q == 35052791) else (q == 35204034)) else (if q < 35271718 then (q == 35219987) else (if q < 35315034 then (q == 35271718) else (q == 35315034)))) else (if q < 35482230 then (if q < 35432495 then (q == 35380420) else (q == 35432495)) else (if q < 35484840 then (q == 35482230) else (if q < 35620395 then (q == 35484840) else (q == 35620395))))))))) else (if q < 43122577 then (if q < 39035303 then (if q < 37068312 then (if q < 36383553 then (if q < 36062569 then (if q < 35950926 then (if q < 35815371 then (q == 35636661) else (q == 35815371)) else (if q < 35953536 then (q == 35950926) else (q == 35953536))) else (if q < 36120732 then (if q < 36065179 then (q == 36062569) else (q == 36065179)) else (if q < 36232375 then (q == 36120732) else (if q < 36318810 then (q == 36232375) else (q == 36318810))))) else (if q < 36651951 then (if q < 36454204 then (if q < 36386163 then (q == 36383553) else (q == 36386163)) else (if q < 36562906 then (q == 36454204) else (q == 36562906))) else (if q < 36729240 then (if q < 36701071 then (q == 36651951) else (q == 36701071)) else (if q < 36819147 then (q == 36729240) else (if q < 36963314 then (q == 36819147) else (q == 36963314)))))) else (if q < 38145479 then (if q < 37399486 then (if q < 37395941 then (if q < 37133698 then (q == 37068312) else (q == 37133698)) else (if q < 37398843 then (q == 37395941) else (q == 37398843))) else (if q < 37568649 then (if q < 37566039 then (q == 37399486) else (q == 37566039)) else (if q < 37587386 then (q == 37568649) else (if q < 37815847 then (q == 37587386) else (q == 37815847))))) else (if q < 38402619 then (if q < 38148988 then (if q < 38146378 then (q == 38145479) else (q == 38146378)) else (if q < 38316184 then (q == 38148988) else (q == 38316184))) else (if q < 38578427 then (if q < 38411231 then (q == 38402619) else (q == 38411231)) else (if q < 38599774 then (q == 38578427) else (if q < 38930305 then (q == 38599774) else (q == 38930305))))))) else (if q < 40795226 then (if q < 40045081 then (if q < 39362932 then (if q < 39158766 then (if q < 39157867 then (q == 39035303) else (q == 39157867)) else (if q < 39327965 then (q == 39158766) else (q == 39327965))) else (if q < 39593396 then (if q < 39415007 then (q == 39362932) else (q == 39415007)) else (if q < 39612237 then (q == 39593396) else (if q < 39782838 then (q == 39612237) else (q == 39782838))))) else (if q < 40378222 then (if q < 40340353 then (if q < 40047691 then (q == 40045081) else (q == 40047691)) else (if q < 40340931 then (q == 40340353) else (q == 40340931))) else (if q < 40605784 then (if q < 40545418 then (q == 40378222) else (q == 40545418)) else (if q < 40683583 then (q == 40605784) else (if q < 40775882 then (q == 40683583) else (q == 40775882)))))) else (if q < 41940091 then (if q < 41241676 then (if q < 41124858 then (if q < 41017055 then (q == 40795226) else (q == 41017055)) else (if q < 41125757 then (q == 41124858) else (q == 41125757))) else (if q < 41381998 then (if q < 41353319 then (q == 41241676) else (q == 41353319)) else (if q < 41523417 then (q == 41381998) else (if q < 41788270 then (q == 41523417) else (q == 41788270))))) else (if q < 42424162 then (if q < 42131500 then (if q < 42128890 then (q == 41940091) else (q == 42128890)) else (if q < 42307344 then (q == 42131500) else (q == 42307344))) else (if q < 42572775 then (if q < 42535805 then (q == 42424162) else (q == 42535805)) else (if q < 42689593 then (q == 42572775) else (if q < 42879035 then (q == 42689593) else (q == 42879035)))))))) else (if q < 47598993 then (if q < 45403541 then (if q < 44323443 then (if q < 43437128 then (if q < 43208667 then (if q < 43141278 then (q == 43122577) else (q == 43141278)) else (if q < 43320310 then (q == 43208667) else (q == 43320310))) else (if q < 43872079 then (if q < 43755261 then (q == 43437128) else (q == 43755261)) else (if q < 43890816 then (q == 43872079) else (if q < 44221055 then (q == 43890816) else (q == 44221055))))) else (if q < 44656584 then (if q < 44502796 then (if q < 44391153 then (q == 44323443) else (q == 44391153)) else (if q < 44619614 then (q == 44502796) else (q == 44619614))) else (if q < 45108269 then (if q < 44903204 then (q == 44656584) else (q == 44903204)) else (if q < 45335831 then (q == 45108269) else (if q < 45338733 then (q == 45335831) else (q == 45338733)))))) else (if q < 46518317 then (if q < 45668972 then (if q < 45505929 then (if q < 45404119 then (q == 45403541) else (q == 45404119)) else (if q < 45666362 then (q == 45505929) else (q == 45666362))) else (if q < 46086268 then (if q < 45839070 then (q == 45668972) else (q == 45839070)) else (if q < 46351121 then (q == 46086268) else (if q < 46416507 then (q == 46351121) else (q == 46416507))))) else (if q < 46870195 then (if q < 46848848 then (if q < 46586605 then (q == 46518317) else (q == 46586605)) else (if q < 46851458 then (q == 46848848) else (q == 46851458))) else (if q < 47098656 then (if q < 46987013 then (q == 46870195) else (q == 46987013)) else (if q < 47302822 then (q == 47098656) else (if q < 47419640 then (q == 47302822) else (q == 47419640))))))) else (if q < 51414309 then (if q < 49386631 then (if q < 48485308 then (if q < 48318112 then (if q < 47685428 then (q == 47598993) else (q == 47685428)) else (if q < 48434930 then (q == 48318112) else (q == 48434930))) else (if q < 48954004 then (if q < 48602126 then (q == 48485308) else (q == 48602126)) else (if q < 49065647 then (q == 48954004) else (if q < 49182465 then (q == 49065647) else (q == 49182465))))) else (if q < 50401921 then (if q < 50068780 then (if q < 49966392 then (q == 49386631) else (q == 49966392)) else (if q < 50399019 then (q == 50068780) else (q == 50399019))) else (if q < 51081168 then (if q < 50569117 then (q == 50401921) else (q == 50569117)) else (if q < 51149456 then (q == 51081168) else (if q < 51411699 then (q == 51149456) else (q == 51411699)))))) else (if q < 56144356 then (if q < 53164977 then (if q < 52161844 then (if q < 51581505 then (q == 51414309) else (q == 51581505)) else (if q < 53048159 then (q == 52161844) else (q == 53048159))) else (if q < 54788738 then (if q < 53606252 then (q == 53164977) else (q == 53606252)) else (if q < 55131968 then (q == 54788738) else (if q < 55690061 then (q == 55131968) else (q == 55690061))))) else (if q < 59351589 then (if q < 56872547 then (if q < 56702449 then (q == 56144356) else (q == 56702449)) else (if q < 57884935 then (q == 56872547) else (if q < 58669440 then (q == 57884935) else (q == 58669440)))) else (if q < 61435398 then (if q < 59851926 then (q == 59351589) else (q == 59851926)) else (if q < 62447786 then (q == 61435398) else (if q < 64414777 then (q == 62447786) else (q == 64414777)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 250017334 19071070 hit5) (upCost.drop 0) 5 77933079 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 15) 2 64414777 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 15) 1 44882824 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 14) 2 64414777 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 64414777 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 64414777 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 14) 1 45182343 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 13) 2 64414777 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 64414777 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 64414777 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 13) 1 45673796 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 12) 2 64414777 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 64414777 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 64414777 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 12) 1 46219132 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 11) 2 64414777 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 64414777 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 64414777 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 11) 1 46413538 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 10) 2 64414777 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 64414777 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 64414777 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 10) 1 47486789 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 9) 2 64414777 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 64414777 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 64414777 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 9) 1 47722725 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 8) 2 64414777 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 64414777 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 64414777 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 8) 1 48217102 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 7) 2 64414777 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 64414777 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 64414777 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 7) 1 48475855 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 6) 2 64414777 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 64414777 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 64414777 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 6) 1 50200356 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 5) 2 64414777 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 64414777 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 64414777 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 5) 1 52245581 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 4) 2 64414777 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 64414777 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 64414777 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 4) 1 53005016 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 3) 2 64414777 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 2 64414777 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 2 64414777 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 3) 1 53400102 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 2) 2 64414777 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 2 64414777 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 2 64414777 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 2) 1 54221923 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 1) 2 64414777 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 2) 2 64414777 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 2) 2 64414777 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 1) 1 55536561 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 2 64414777 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 1) 2 64414777 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 1) 2 64414777 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 250017334 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 250017334 97004149 2 5 19071070 32589372 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := SparseExchangePoints.answer
