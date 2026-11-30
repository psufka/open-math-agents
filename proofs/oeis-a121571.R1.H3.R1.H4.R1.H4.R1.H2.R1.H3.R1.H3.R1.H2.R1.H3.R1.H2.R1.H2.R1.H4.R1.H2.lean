import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def queries : List ℕ := [322421973,323544330,326724050,326833484,326864294,327126751,329594216,329747681]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 244996695+84750986 := by decide +kernel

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
private def hit3 (q : ℕ) : Bool := (if q < 31896240 then (if q < 23460479 then (if q < 20271172 then (if q < 18805159 then (if q < 18146949 then (if q < 17760332 then (if q < 17552355 then (if q < 17419054 then (if q < 17349705 then (if q < 17346270 then (q == 17325520) else (q == 17346270)) else (if q < 17375289 then (q == 17349705) else (if q < 17377080 then (q == 17375289) else (q == 17377080)))) else (if q < 17504033 then (if q < 17435489 then (q == 17419054) else (if q < 17468242 then (q == 17435489) else (q == 17468242))) else (if q < 17531871 then (q == 17504033) else (if q < 17547132 then (q == 17531871) else (q == 17547132))))) else (if q < 17674832 then (if q < 17632254 then (if q < 17572519 then (q == 17552355) else (q == 17572519)) else (if q < 17639537 then (q == 17632254) else (if q < 17645085 then (q == 17639537) else (q == 17645085)))) else (if q < 17717950 then (if q < 17680433 then (q == 17674832) else (if q < 17705820 then (q == 17680433) else (q == 17705820))) else (if q < 17732212 then (q == 17717950) else (if q < 17754519 then (q == 17732212) else (q == 17754519)))))) else (if q < 17984099 then (if q < 17837174 then (if q < 17785719 then (if q < 17785329 then (q == 17760332) else (q == 17785329)) else (if q < 17826652 then (q == 17785719) else (if q < 17829593 then (q == 17826652) else (q == 17829593)))) else (if q < 17850179 then (if q < 17841646 then (q == 17837174) else (if q < 17843855 then (q == 17841646) else (q == 17843855))) else (if q < 17872456 then (q == 17850179) else (if q < 17953289 then (q == 17872456) else (q == 17953289))))) else (if q < 18047786 then (if q < 18000392 then (if q < 17984371 then (q == 17984099) else (q == 17984371)) else (if q < 18003644 then (q == 18000392) else (if q < 18037515 then (q == 18003644) else (q == 18037515)))) else (if q < 18093805 then (if q < 18073055 then (q == 18047786) else (if q < 18077929 then (q == 18073055) else (q == 18077929))) else (if q < 18124615 then (q == 18093805) else (if q < 18134913 then (q == 18124615) else (q == 18134913))))))) else (if q < 18504355 then (if q < 18387072 then (if q < 18218173 then (if q < 18183024 then (if q < 18177759 then (q == 18146949) else (q == 18177759)) else (if q < 18187363 then (q == 18183024) else (if q < 18200822 then (q == 18187363) else (q == 18200822)))) else (if q < 18285708 then (if q < 18246556 then (q == 18218173) else (if q < 18279406 then (q == 18246556) else (q == 18279406))) else (if q < 18319957 then (q == 18285708) else (if q < 18320002 then (q == 18319957) else (q == 18320002))))) else (if q < 18440216 then (if q < 18402458 then (if q < 18394921 then (q == 18387072) else (q == 18394921)) else (if q < 18429391 then (q == 18402458) else (if q < 18439173 then (q == 18429391) else (q == 18439173)))) else (if q < 18465485 then (if q < 18447877 then (q == 18440216) else (if q < 18460201 then (q == 18447877) else (q == 18460201))) else (if q < 18479747 then (q == 18465485) else (if q < 18480630 then (q == 18479747) else (q == 18480630)))))) else (if q < 18659085 then (if q < 18535165 then (if q < 18511892 then (if q < 18508584 then (q == 18504355) else (q == 18508584)) else (if q < 18518569 then (q == 18511892) else (if q < 18531400 then (q == 18518569) else (q == 18531400)))) else (if q < 18604966 then (if q < 18542702 then (q == 18535165) else (if q < 18589181 then (q == 18542702) else (q == 18589181))) else (if q < 18619991 then (q == 18604966) else (if q < 18640834 then (q == 18619991) else (q == 18640834))))) else (if q < 18730338 then (if q < 18671644 then (if q < 18664701 then (q == 18659085) else (q == 18664701)) else (if q < 18672034 then (q == 18671644) else (if q < 18722658 then (q == 18672034) else (q == 18722658)))) else (if q < 18774135 then (if q < 18744600 then (q == 18730338) else (if q < 18747927 then (q == 18744600) else (q == 18747927))) else (if q < 18797622 then (q == 18774135) else (if q < 18804945 then (q == 18797622) else (q == 18804945)))))))) else (if q < 19520972 then (if q < 19190147 then (if q < 18951950 then (if q < 18854034 then (if q < 18823872 then (if q < 18812550 then (q == 18805159) else (q == 18812550)) else (if q < 18839040 then (q == 18823872) else (if q < 18840307 then (q == 18839040) else (q == 18840307)))) else (if q < 18934101 then (if q < 18882448 then (q == 18854034) else (if q < 18884844 then (q == 18882448) else (q == 18884844))) else (if q < 18948357 then (q == 18934101) else (if q < 18949009 then (q == 18948357) else (q == 18949009))))) else (if q < 19069635 then (if q < 18994671 then (if q < 18977337 then (q == 18951950) else (q == 18977337)) else (if q < 19049903 then (q == 18994671) else (if q < 19067402 then (q == 19049903) else (q == 19067402)))) else (if q < 19148136 then (if q < 19122749 then (q == 19069635) else (if q < 19147301 then (q == 19122749) else (q == 19147301))) else (if q < 19159337 then (q == 19148136) else (if q < 19188815 then (q == 19159337) else (q == 19188815)))))) else (if q < 19412236 then (if q < 19292511 then (if q < 19223100 then (if q < 19195412 then (q == 19190147) else (q == 19195412)) else (if q < 19266104 then (q == 19223100) else (if q < 19278935 then (q == 19266104) else (q == 19278935)))) else (if q < 19323179 then (if q < 19298096 then (q == 19292511) else (if q < 19305633 then (q == 19298096) else (q == 19305633))) else (if q < 19342280 then (q == 19323179) else (if q < 19388369 then (q == 19342280) else (q == 19388369))))) else (if q < 19451561 then (if q < 19419179 then (if q < 19414846 then (q == 19412236) else (q == 19414846)) else (if q < 19419569 then (q == 19419179) else (if q < 19442359 then (q == 19419569) else (q == 19442359)))) else (if q < 19477873 then (if q < 19452604 then (q == 19451561) else (if q < 19459098 then (q == 19452604) else (q == 19459098))) else (if q < 19492135 then (q == 19477873) else (if q < 19502863 then (q == 19492135) else (q == 19502863))))))) else (if q < 19870284 then (if q < 19656328 then (if q < 19587842 then (if q < 19524280 then (if q < 19521670 then (q == 19520972) else (q == 19521670)) else (if q < 19552480 then (q == 19524280) else (if q < 19555090 then (q == 19552480) else (q == 19555090)))) else (if q < 19612076 then (if q < 19599245 then (q == 19587842) else (if q < 19601569 then (q == 19599245) else (q == 19601569))) else (if q < 19630941 then (q == 19612076) else (if q < 19632379 then (q == 19630941) else (q == 19632379))))) else (if q < 19752320 then (if q < 19721510 then (if q < 19681636 then (q == 19656328) else (q == 19681636)) else (if q < 19727323 then (q == 19721510) else (if q < 19742206 then (q == 19727323) else (q == 19742206)))) else (if q < 19817170 then (if q < 19752710 then (q == 19752320) else (if q < 19814937 then (q == 19752710) else (q == 19814937))) else (if q < 19817547 then (q == 19817170) else (if q < 19852695 then (q == 19817547) else (q == 19852695)))))) else (if q < 20040046 then (if q < 19935707 then (if q < 19895671 then (if q < 19894836 then (q == 19870284) else (q == 19894836)) else (if q < 19913402 then (q == 19895671) else (if q < 19927664 then (q == 19913402) else (q == 19927664)))) else (if q < 19970635 then (if q < 19936218 then (q == 19935707) else (if q < 19961397 then (q == 19936218) else (q == 19961397))) else (if q < 20014777 then (q == 19970635) else (if q < 20037098 then (q == 20014777) else (q == 20037098))))) else (if q < 20089172 then (if q < 20067908 then (if q < 20044920 then (q == 20040046) else (if q < 20045652 then (q == 20044920) else (q == 20045652))) else (if q < 20070714 then (q == 20067908) else (if q < 20076462 then (q == 20070714) else (q == 20076462)))) else (if q < 20161738 then (if q < 20107002 then (q == 20089172) else (if q < 20154354 then (q == 20107002) else (q == 20154354))) else (if q < 20185164 then (q == 20161738) else (if q < 20260467 then (q == 20185164) else (q == 20260467))))))))) else (if q < 21861827 then (if q < 21035759 then (if q < 20755843 then (if q < 20602378 then (if q < 20403811 then (if q < 20330365 then (if q < 20301982 then (q == 20271172) else (q == 20301982)) else (if q < 20338919 then (q == 20330365) else (if q < 20396274 then (q == 20338919) else (q == 20396274)))) else (if q < 20515251 then (if q < 20414868 then (q == 20403811) else (if q < 20447621 then (q == 20414868) else (q == 20447621))) else (if q < 20564439 then (q == 20515251) else (if q < 20600230 then (q == 20564439) else (q == 20600230))))) else (if q < 20697329 then (if q < 20643329 then (if q < 20615209 then (q == 20602378) else (q == 20615209)) else (if q < 20668716 then (q == 20643329) else (if q < 20683753 then (q == 20668716) else (q == 20683753)))) else (if q < 20724643 then (if q < 20711591 then (q == 20697329) else (if q < 20714021 then (q == 20711591) else (q == 20714021))) else (if q < 20726852 then (q == 20724643) else (if q < 20755453 then (q == 20726852) else (q == 20755453)))))) else (if q < 20907681 then (if q < 20851835 then (if q < 20821025 then (if q < 20793187 then (q == 20755843) else (q == 20793187)) else (if q < 20823997 then (q == 20821025) else (if q < 20836286 then (q == 20823997) else (q == 20836286)))) else (if q < 20860153 then (if q < 20854537 then (q == 20851835) else (if q < 20854552 then (q == 20854537) else (q == 20854552))) else (if q < 20867096 then (q == 20860153) else (if q < 20867486 then (q == 20867096) else (q == 20867486))))) else (if q < 20969587 then (if q < 20940052 then (if q < 20925790 then (q == 20907681) else (q == 20925790)) else (if q < 20948095 then (q == 20940052) else (if q < 20963986 then (q == 20948095) else (q == 20963986)))) else (if q < 21008002 then (if q < 20994796 then (q == 20969587) else (if q < 21000397 then (q == 20994796) else (q == 21000397))) else (if q < 21016894 then (q == 21008002) else (if q < 21017910 then (q == 21016894) else (q == 21017910))))))) else (if q < 21418552 then (if q < 21190123 then (if q < 21101560 then (if q < 21061146 then (if q < 21049486 then (q == 21035759) else (q == 21049486)) else (if q < 21080296 then (q == 21061146) else (if q < 21086454 then (q == 21080296) else (q == 21086454)))) else (if q < 21129553 then (if q < 21114292 then (q == 21101560) else (if q < 21126328 then (q == 21114292) else (q == 21126328))) else (if q < 21157138 then (q == 21129553) else (if q < 21162403 then (q == 21157138) else (q == 21162403))))) else (if q < 21342753 then (if q < 21262854 then (if q < 21257253 then (q == 21190123) else (q == 21257253)) else (if q < 21265087 then (q == 21262854) else (if q < 21272624 then (q == 21265087) else (q == 21272624)))) else (if q < 21362744 then (if q < 21343588 then (q == 21342753) else (if q < 21349913 then (q == 21343588) else (q == 21349913))) else (if q < 21401566 then (q == 21362744) else (if q < 21416199 then (q == 21401566) else (q == 21416199)))))) else (if q < 21534867 then (if q < 21472178 then (if q < 21426089 then (if q < 21419595 then (q == 21418552) else (q == 21419595)) else (if q < 21444864 then (q == 21426089) else (if q < 21459126 then (q == 21444864) else (q == 21459126)))) else (if q < 21503378 then (if q < 21487963 then (q == 21472178) else (if q < 21502988 then (q == 21487963) else (q == 21502988))) else (if q < 21518631 then (q == 21503378) else (if q < 21526168 then (q == 21518631) else (q == 21526168))))) else (if q < 21688332 then (if q < 21599370 then (if q < 21555031 then (q == 21534867) else (if q < 21568560 then (q == 21555031) else (q == 21568560))) else (if q < 21614766 then (q == 21599370) else (if q < 21627597 then (q == 21614766) else (q == 21627597)))) else (if q < 21767841 then (if q < 21737031 then (q == 21688332) else (if q < 21765445 then (q == 21737031) else (q == 21765445))) else (if q < 21768231 then (q == 21767841) else (if q < 21819686 then (q == 21768231) else (q == 21819686)))))))) else (if q < 22731513 then (if q < 22375132 then (if q < 22160271 then (if q < 22048147 then (if q < 22020027 then (if q < 21920069 then (q == 21861827) else (q == 21920069)) else (if q < 22030298 then (q == 22020027) else (if q < 22046273 then (q == 22030298) else (q == 22046273)))) else (if q < 22129461 then (if q < 22073534 then (q == 22048147) else (if q < 22128729 then (q == 22073534) else (q == 22128729))) else (if q < 22131670 then (q == 22129461) else (if q < 22149101 then (q == 22131670) else (q == 22149101))))) else (if q < 22282402 then (if q < 22241104 then (if q < 22238163 then (q == 22160271) else (q == 22238163)) else (if q < 22268973 then (q == 22241104) else (if q < 22271914 then (q == 22268973) else (q == 22271914)))) else (if q < 22302514 then (if q < 22285012 then (q == 22282402) else (if q < 22302469 then (q == 22285012) else (q == 22302469))) else (if q < 22302566 then (q == 22302514) else (if q < 22362301 then (q == 22302566) else (q == 22362301)))))) else (if q < 22531430 then (if q < 22442713 then (if q < 22422728 then (if q < 22411903 then (q == 22375132) else (q == 22411903)) else (if q < 22435867 then (q == 22422728) else (if q < 22438477 then (q == 22435867) else (q == 22438477)))) else (if q < 22502899 then (if q < 22482242 then (q == 22442713) else (if q < 22484566 then (q == 22482242) else (q == 22484566))) else (if q < 22515376 then (q == 22502899) else (if q < 22515766 then (q == 22515376) else (q == 22515766))))) else (if q < 22612333 then (if q < 22538556 then (if q < 22534371 then (q == 22531430) else (q == 22534371)) else (if q < 22567221 then (q == 22538556) else (if q < 22610320 then (q == 22567221) else (q == 22610320)))) else (if q < 22643143 then (if q < 22622079 then (q == 22612333) else (if q < 22635707 then (q == 22622079) else (q == 22635707))) else (if q < 22705170 then (q == 22643143) else (if q < 22712944 then (q == 22705170) else (q == 22712944))))))) else (if q < 23047287 then (if q < 22907806 then (if q < 22806384 then (if q < 22767562 then (if q < 22762323 then (q == 22731513) else (q == 22762323)) else (if q < 22777833 then (q == 22767562) else (if q < 22797830 then (q == 22777833) else (q == 22797830)))) else (if q < 22892781 then (if q < 22810661 then (q == 22806384) else (if q < 22876996 then (q == 22810661) else (q == 22876996))) else (if q < 22905600 then (q == 22892781) else (if q < 22907043 then (q == 22905600) else (q == 22907043))))) else (if q < 22951295 then (if q < 22920095 then (if q < 22915086 then (q == 22907806) else (q == 22915086)) else (if q < 22930869 then (q == 22920095) else (if q < 22950905 then (q == 22930869) else (q == 22950905)))) else (if q < 23024780 then (if q < 22959849 then (q == 22951295) else (if q < 23016477 then (q == 22959849) else (q == 23016477))) else (if q < 23031904 then (q == 23024780) else (if q < 23032415 then (q == 23031904) else (q == 23032415)))))) else (if q < 23190248 then (if q < 23141849 then (if q < 23050049 then (if q < 23050004 then (q == 23047287) else (q == 23050004)) else (if q < 23068551 then (q == 23050049) else (if q < 23141117 then (q == 23068551) else (q == 23141117)))) else (if q < 23170263 then (if q < 23159438 then (q == 23141849) else (if q < 23168630 then (q == 23159438) else (q == 23168630))) else (if q < 23172659 then (q == 23170263) else (if q < 23185369 then (q == 23172659) else (q == 23185369))))) else (if q < 23359868 then (if q < 23250551 then (if q < 23213362 then (q == 23190248) else (if q < 23250434 then (q == 23213362) else (q == 23250434))) else (if q < 23281361 then (q == 23250551) else (if q < 23309744 then (q == 23281361) else (q == 23309744)))) else (if q < 23424871 then (if q < 23383190 then (q == 23359868) else (if q < 23390678 then (q == 23383190) else (q == 23390678))) else (if q < 23435116 then (q == 23424871) else (if q < 23452705 then (q == 23435116) else (q == 23452705)))))))))) else (if q < 27597559 then (if q < 25492245 then (if q < 24386323 then (if q < 23883784 then (if q < 23724718 then (if q < 23594588 then (if q < 23543818 then (if q < 23485375 then (q == 23460479) else (q == 23485375)) else (if q < 23553919 then (q == 23543818) else (if q < 23581757 then (q == 23553919) else (q == 23581757)))) else (if q < 23653135 then (if q < 23597018 then (q == 23594588) else (if q < 23638840 then (q == 23597018) else (q == 23638840))) else (if q < 23704022 then (q == 23653135) else (if q < 23707384 then (q == 23704022) else (q == 23707384))))) else (if q < 23779950 then (if q < 23734832 then (if q < 23730319 then (q == 23724718) else (q == 23730319)) else (if q < 23735222 then (q == 23734832) else (if q < 23750483 then (q == 23735222) else (q == 23750483)))) else (if q < 23823049 then (if q < 23799551 then (q == 23779950) else (if q < 23810218 then (q == 23799551) else (q == 23810218))) else (if q < 23835301 then (q == 23823049) else (if q < 23878183 then (q == 23835301) else (q == 23878183)))))) else (if q < 24130082 then (if q < 23963293 then (if q < 23889384 then (if q < 23887060 then (q == 23883784) else (q == 23887060)) else (if q < 23920194 then (q == 23889384) else (if q < 23932483 then (q == 23920194) else (q == 23932483)))) else (if q < 24015138 then (if q < 23963683 then (q == 23963293) else (if q < 23997289 then (q == 23963683) else (q == 23997289))) else (if q < 24040525 then (q == 24015138) else (if q < 24053226 then (q == 24040525) else (q == 24053226))))) else (if q < 24232910 then (if q < 24182651 then (if q < 24172406 then (q == 24130082) else (q == 24172406)) else (if q < 24215479 then (q == 24182651) else (if q < 24225750 then (q == 24215479) else (q == 24225750)))) else (if q < 24342123 then (if q < 24324913 then (q == 24232910) else (if q < 24329292 then (q == 24324913) else (q == 24329292))) else (if q < 24355723 then (q == 24342123) else (if q < 24378786 then (q == 24355723) else (q == 24378786))))))) else (if q < 24999406 then (if q < 24698351 then (if q < 24497763 then (if q < 24451557 then (if q < 24386375 then (q == 24386323) else (q == 24386375)) else (if q < 24482367 then (q == 24451557) else (if q < 24482757 then (q == 24482367) else (q == 24482757)))) else (if q < 24582836 then (if q < 24497966 then (q == 24497763) else (if q < 24505547 then (q == 24497966) else (q == 24505547))) else (if q < 24618180 then (q == 24582836) else (if q < 24651228 then (q == 24618180) else (q == 24651228))))) else (if q < 24838595 then (if q < 24744824 then (if q < 24705888 then (q == 24698351) else (q == 24705888)) else (if q < 24807785 then (q == 24744824) else (if q < 24815322 then (q == 24807785) else (q == 24815322)))) else (if q < 24908396 then (if q < 24846132 then (q == 24838595) else (if q < 24890193 then (q == 24846132) else (q == 24890193))) else (if q < 24921908 then (q == 24908396) else (if q < 24998895 then (q == 24921908) else (q == 24998895)))))) else (if q < 25155301 then (if q < 25108840 then (if q < 25043658 then (if q < 25001836 then (q == 24999406) else (q == 25001836)) else (if q < 25101052 then (q == 25043658) else (if q < 25108589 then (q == 25101052) else (q == 25108589)))) else (if q < 25139650 then (if q < 25126321 then (q == 25108840) else (if q < 25133858 then (q == 25126321) else (q == 25133858))) else (if q < 25142470 then (q == 25139650) else (if q < 25152360 then (q == 25142470) else (q == 25152360))))) else (if q < 25337301 then (if q < 25245298 then (if q < 25172635 then (q == 25155301) else (if q < 25227867 then (q == 25172635) else (q == 25227867))) else (if q < 25252439 then (q == 25245298) else (if q < 25326100 then (q == 25252439) else (q == 25326100)))) else (if q < 25398711 then (if q < 25368111 then (q == 25337301) else (if q < 25373065 then (q == 25368111) else (q == 25373065))) else (if q < 25398763 then (q == 25398711) else (if q < 25402107 then (q == 25398763) else (q == 25402107)))))))) else (if q < 26464754 then (if q < 25902581 then (if q < 25746941 then (if q < 25620323 then (if q < 25508680 then (if q < 25501143 then (q == 25492245) else (q == 25501143)) else (if q < 25526530 then (q == 25508680) else (if q < 25595941 then (q == 25526530) else (q == 25595941)))) else (if q < 25645710 then (if q < 25630568 then (q == 25620323) else (if q < 25637728 then (q == 25630568) else (q == 25637728))) else (if q < 25680827 then (q == 25645710) else (if q < 25718276 then (q == 25680827) else (q == 25718276))))) else (if q < 25827710 then (if q < 25777209 then (if q < 25766542 then (q == 25746941) else (q == 25766542)) else (if q < 25790040 then (q == 25777209) else (if q < 25791193 then (q == 25790040) else (q == 25791193)))) else (if q < 25858520 then (if q < 25834292 then (q == 25827710) else (if q < 25856375 then (q == 25834292) else (q == 25856375))) else (if q < 25887185 then (q == 25858520) else (if q < 25899474 then (q == 25887185) else (q == 25899474)))))) else (if q < 26146246 then (if q < 26028785 then (if q < 25930284 then (if q < 25920170 then (q == 25902581) else (q == 25920170)) else (if q < 25930674 then (q == 25930284) else (if q < 26011283 then (q == 25930674) else (q == 26011283)))) else (if q < 26073635 then (if q < 26030753 then (q == 26028785) else (if q < 26056046 then (q == 26030753) else (q == 26056046))) else (if q < 26120600 then (q == 26073635) else (if q < 26120977 then (q == 26120600) else (q == 26120977))))) else (if q < 26256215 then (if q < 26164748 then (if q < 26149642 then (q == 26146246) else (q == 26149642)) else (if q < 26192741 then (q == 26164748) else (if q < 26248678 then (q == 26192741) else (q == 26248678)))) else (if q < 26343476 then (if q < 26264827 then (q == 26256215) else (if q < 26274065 then (q == 26264827) else (q == 26274065))) else (if q < 26348350 then (q == 26343476) else (if q < 26457784 then (q == 26348350) else (q == 26457784))))))) else (if q < 27124455 then (if q < 26751051 then (if q < 26618219 then (if q < 26521068 then (if q < 26488594 then (q == 26464754) else (q == 26488594)) else (if q < 26581775 then (q == 26521068) else (if q < 26604591 then (q == 26581775) else (q == 26604591)))) else (if q < 26714025 then (if q < 26650116 then (q == 26618219) else (if q < 26693215 then (q == 26650116) else (q == 26693215))) else (if q < 26718298 then (q == 26714025) else (if q < 26744835 then (q == 26718298) else (q == 26744835))))) else (if q < 26888899 then (if q < 26778930 then (if q < 26776320 then (q == 26751051) else (q == 26776320)) else (if q < 26803581 then (q == 26778930) else (if q < 26846680 then (q == 26803581) else (q == 26846680)))) else (if q < 27015021 then (if q < 27000759 then (q == 26888899) else (if q < 27007292 then (q == 27000759) else (q == 27007292))) else (if q < 27085645 then (q == 27015021) else (if q < 27109461 then (q == 27085645) else (q == 27109461)))))) else (if q < 27352126 then (if q < 27232946 then (if q < 27155265 then (if q < 27151142 then (q == 27124455) else (q == 27151142)) else (if q < 27194858 then (q == 27155265) else (if q < 27212289 then (q == 27194858) else (q == 27212289)))) else (if q < 27304292 then (if q < 27239110 then (q == 27232946) else (if q < 27268603 then (q == 27239110) else (q == 27268603))) else (if q < 27335102 then (q == 27304292) else (if q < 27342380 then (q == 27335102) else (q == 27342380))))) else (if q < 27461560 then (if q < 27373190 then (if q < 27365702 then (q == 27352126) else (if q < 27365754 then (q == 27365702) else (q == 27365754))) else (if q < 27417722 then (q == 27373190) else (if q < 27442991 then (q == 27417722) else (q == 27442991)))) else (if q < 27568517 then (if q < 27465833 then (q == 27461560) else (if q < 27492370 then (q == 27465833) else (q == 27492370))) else (if q < 27576054 then (q == 27568517) else (if q < 27594163 then (q == 27576054) else (q == 27594163))))))))) else (if q < 29841032 then (if q < 28790297 then (if q < 28113237 then (if q < 27825511 then (if q < 27729519 then (if q < 27685267 then (if q < 27635647 then (q == 27597559) else (q == 27635647)) else (if q < 27704132 then (q == 27685267) else (if q < 27721982 then (q == 27704132) else (q == 27721982)))) else (if q < 27762556 then (if q < 27748294 then (q == 27729519) else (if q < 27754827 then (q == 27748294) else (q == 27754827))) else (if q < 27791393 then (q == 27762556) else (if q < 27794701 then (q == 27791393) else (q == 27794701))))) else (if q < 27902800 then (if q < 27871990 then (if q < 27869572 then (q == 27825511) else (q == 27869572)) else (if q < 27898677 then (q == 27871990) else (if q < 27901287 then (q == 27898677) else (q == 27901287)))) else (if q < 28098033 then (if q < 28023037 then (q == 27902800) else (if q < 28087968 then (q == 28023037) else (q == 28087968))) else (if q < 28101628 then (q == 28098033) else (if q < 28112594 then (q == 28101628) else (q == 28112594)))))) else (if q < 28541593 then (if q < 28231818 then (if q < 28165257 then (if q < 28123116 then (q == 28113237) else (q == 28123116)) else (if q < 28211062 then (q == 28165257) else (if q < 28224237 then (q == 28211062) else (q == 28224237)))) else (if q < 28432159 then (if q < 28241872 then (q == 28231818) else (if q < 28251498 then (q == 28241872) else (q == 28251498))) else (if q < 28488059 then (q == 28432159) else (if q < 28504329 then (q == 28488059) else (q == 28504329))))) else (if q < 28660206 then (if q < 28572403 then (if q < 28565348 then (q == 28541593) else (q == 28565348)) else (if q < 28588442 then (q == 28572403) else (if q < 28617107 then (q == 28588442) else (q == 28617107)))) else (if q < 28716520 then (if q < 28680863 then (q == 28660206) else (if q < 28688400 then (q == 28680863) else (q == 28688400))) else (if q < 28741907 then (q == 28716520) else (if q < 28770572 then (q == 28741907) else (q == 28770572))))))) else (if q < 29235594 then (if q < 28909477 then (if q < 28828644 then (if q < 28800043 then (if q < 28797834 then (q == 28790297) else (q == 28797834)) else (if q < 28813671 then (q == 28800043) else (if q < 28821107 then (q == 28813671) else (q == 28821107)))) else (if q < 28862739 then (if q < 28834860 then (q == 28828644) else (if q < 28860129 then (q == 28834860) else (q == 28860129))) else (if q < 28870651 then (q == 28862739) else (if q < 28890908 then (q == 28870651) else (q == 28890908))))) else (if q < 29124982 then (if q < 28940287 then (if q < 28913750 then (q == 28909477) else (q == 28913750)) else (if q < 29083564 then (q == 28940287) else (if q < 29091101 then (q == 29083564) else (q == 29091101)))) else (if q < 29210473 then (if q < 29196211 then (q == 29124982) else (if q < 29202744 then (q == 29196211) else (q == 29202744))) else (if q < 29218516 then (q == 29210473) else (if q < 29234951 then (q == 29218516) else (q == 29234951)))))) else (if q < 29553981 then (if q < 29428398 then (if q < 29346594 then (if q < 29319907 then (q == 29235594) else (q == 29319907)) else (if q < 29350717 then (q == 29346594) else (if q < 29371981 then (q == 29350717) else (q == 29371981)))) else (if q < 29474757 then (if q < 29435935 then (q == 29428398) else (if q < 29444547 then (q == 29435935) else (q == 29444547))) else (if q < 29537832 then (q == 29474757) else (if q < 29545369 then (q == 29537832) else (q == 29545369))))) else (if q < 29628222 then (if q < 29576179 then (if q < 29561154 then (q == 29553981) else (if q < 29568642 then (q == 29561154) else (q == 29568642))) else (if q < 29584791 then (q == 29576179) else (if q < 29613174 then (q == 29584791) else (q == 29613174)))) else (if q < 29810222 then (if q < 29638443 then (q == 29628222) else (if q < 29700788 then (q == 29638443) else (q == 29700788))) else (if q < 29831099 then (q == 29810222) else (if q < 29838636 then (q == 29831099) else (q == 29838636)))))))) else (if q < 30883852 then (if q < 30308046 then (if q < 30065024 then (if q < 29982486 then (if q < 29872517 then (if q < 29847248 then (q == 29841032) else (q == 29847248)) else (if q < 29885187 then (q == 29872517) else (if q < 29898018 then (q == 29885187) else (q == 29898018)))) else (if q < 30013265 then (if q < 29985096 then (q == 29982486) else (if q < 30007452 then (q == 29985096) else (q == 30007452))) else (if q < 30038262 then (q == 30013265) else (if q < 30038652 then (q == 30038262) else (q == 30038652))))) else (if q < 30208863 then (if q < 30103112 then (if q < 30068619 then (q == 30065024) else (q == 30068619)) else (if q < 30103489 then (q == 30103112) else (if q < 30178053 then (q == 30103489) else (q == 30178053)))) else (if q < 30247339 then (if q < 30218489 then (q == 30208863) else (if q < 30222292 then (q == 30218489) else (q == 30222292))) else (if q < 30256577 then (q == 30247339) else (if q < 30300719 then (q == 30256577) else (q == 30300719)))))) else (if q < 30588567 then (if q < 30440296 then (if q < 30325988 then (if q < 30318568 then (q == 30308046) else (q == 30318568)) else (if q < 30330862 then (q == 30325988) else (if q < 30375757 then (q == 30330862) else (q == 30375757)))) else (if q < 30471320 then (if q < 30448323 then (q == 30440296) else (if q < 30471106 then (q == 30448323) else (q == 30471106))) else (if q < 30555433 then (q == 30471320) else (if q < 30557757 then (q == 30555433) else (q == 30557757))))) else (if q < 30733563 then (if q < 30645553 then (if q < 30632722 then (q == 30588567) else (q == 30632722)) else (if q < 30683511 then (q == 30645553) else (if q < 30708898 then (q == 30683511) else (q == 30708898)))) else (if q < 30785797 then (if q < 30754987 then (q == 30733563) else (if q < 30760800 then (q == 30754987) else (q == 30760800))) else (if q < 30786187 then (q == 30785797) else (if q < 30851024 then (q == 30786187) else (q == 30851024))))))) else (if q < 31448345 then (if q < 31190441 then (if q < 31048254 then (if q < 30993286 then (if q < 30971794 then (q == 30883852) else (q == 30971794)) else (if q < 30994874 then (q == 30993286) else (if q < 31024096 then (q == 30994874) else (q == 31024096)))) else (if q < 31091973 then (if q < 31078397 then (q == 31048254) else (if q < 31081007 then (q == 31078397) else (q == 31081007))) else (if q < 31125259 then (q == 31091973) else (if q < 31187831 then (q == 31125259) else (q == 31187831))))) else (if q < 31302836 then (if q < 31221251 then (if q < 31218641 then (q == 31190441) else (q == 31218641)) else (if q < 31286553 then (q == 31221251) else (if q < 31302325 then (q == 31286553) else (q == 31302325)))) else (if q < 31412270 then (if q < 31320434 then (q == 31302836) else (if q < 31411538 then (q == 31320434) else (q == 31411538))) else (if q < 31430403 then (q == 31412270) else (if q < 31443080 then (q == 31430403) else (q == 31443080)))))) else (if q < 31705537 then (if q < 31551029 then (if q < 31481098 then (if q < 31455790 then (q == 31448345) else (q == 31455790)) else (if q < 31483708 then (q == 31481098) else (if q < 31520972 then (q == 31483708) else (q == 31520972)))) else (if q < 31667779 then (if q < 31551782 then (q == 31551029) else (if q < 31558566 then (q == 31551782) else (q == 31558566))) else (if q < 31670209 then (q == 31667779) else (if q < 31704494 then (q == 31670209) else (q == 31704494))))) else (if q < 31808023 then (if q < 31745068 then (if q < 31712031 then (q == 31705537) else (if q < 31730806 then (q == 31712031) else (q == 31730806))) else (if q < 31773905 then (q == 31745068) else (if q < 31777213 then (q == 31773905) else (q == 31777213)))) else (if q < 31839508 then (if q < 31814239 then (q == 31808023) else (if q < 31823674 then (q == 31814239) else (q == 31823674))) else (if q < 31854502 then (q == 31839508) else (if q < 31885312 then (q == 31854502) else (q == 31885312))))))))))) else (if q < 43671835 then (if q < 36886862 then (if q < 34049954 then (if q < 32938785 then (if q < 32452029 then (if q < 32202904 then (if q < 32070480 then (if q < 32036484 then (if q < 32005674 then (q == 31896240) else (q == 32005674)) else (if q < 32050371 then (q == 32036484) else (if q < 32069972 then (q == 32050371) else (q == 32069972)))) else (if q < 32147769 then (if q < 32080639 then (q == 32070480) else (if q < 32093470 then (q == 32080639) else (q == 32093470))) else (if q < 32159805 then (q == 32147769) else (if q < 32190615 then (q == 32159805) else (q == 32190615))))) else (if q < 32298941 then (if q < 32233714 then (if q < 32214330 then (q == 32202904) else (q == 32214330)) else (if q < 32234104 then (q == 32233714) else (if q < 32298564 then (q == 32234104) else (q == 32298564)))) else (if q < 32414671 then (if q < 32306101 then (q == 32298941) else (if q < 32314713 then (q == 32306101) else (q == 32314713))) else (if q < 32415314 then (q == 32414671) else (if q < 32442791 then (q == 32415314) else (q == 32442791)))))) else (if q < 32570954 then (if q < 32521440 then (if q < 32459566 then (if q < 32453072 then (q == 32452029) else (q == 32453072)) else (if q < 32468178 then (q == 32459566) else (if q < 32496171 then (q == 32468178) else (q == 32496171)))) else (if q < 32526314 then (if q < 32524105 then (q == 32521440) else (if q < 32524748 then (q == 32524105) else (q == 32524748))) else (if q < 32554915 then (q == 32526314) else (if q < 32555558 then (q == 32554915) else (q == 32555558))))) else (if q < 32817372 then (if q < 32666558 then (if q < 32635748 then (q == 32570954) else (q == 32635748)) else (if q < 32724419 then (q == 32666558) else (if q < 32768184 then (q == 32724419) else (q == 32768184)))) else (if q < 32896262 then (if q < 32818015 then (q == 32817372) else (if q < 32853163 then (q == 32818015) else (q == 32853163))) else (if q < 32921649 then (q == 32896262) else (if q < 32929015 then (q == 32921649) else (q == 32929015))))))) else (if q < 33515719 then (if q < 33274250 then (if q < 33164816 then (if q < 33082360 then (if q < 32961865 then (q == 32938785) else (q == 32961865)) else (if q < 33092250 then (q == 33082360) else (if q < 33162206 then (q == 33092250) else (q == 33162206)))) else (if q < 33192985 then (if q < 33178723 then (q == 33164816) else (if q < 33192329 then (q == 33178723) else (q == 33192329))) else (if q < 33201028 then (q == 33192985) else (if q < 33271640 then (q == 33201028) else (q == 33271640))))) else (if q < 33318489 then (if q < 33302419 then (if q < 33287425 then (q == 33274250) else (q == 33287425)) else (if q < 33302450 then (q == 33302419) else (if q < 33305060 then (q == 33302450) else (q == 33305060)))) else (if q < 33427059 then (if q < 33333229 then (q == 33318489) else (if q < 33354493 then (q == 33333229) else (q == 33354493))) else (if q < 33471954 then (q == 33427059) else (if q < 33498288 then (q == 33471954) else (q == 33498288)))))) else (if q < 33754018 then (if q < 33595686 then (if q < 33564907 then (if q < 33536493 then (q == 33515719) else (q == 33536493)) else (if q < 33567303 then (q == 33564907) else (if q < 33567517 then (q == 33567303) else (q == 33567517)))) else (if q < 33643797 then (if q < 33607722 then (q == 33595686) else (if q < 33638532 then (q == 33607722) else (q == 33638532))) else (if q < 33669132 then (q == 33643797) else (if q < 33669184 then (q == 33669132) else (q == 33669184))))) else (if q < 33926258 then (if q < 33863231 then (if q < 33829760 then (q == 33754018) else (q == 33829760)) else (if q < 33900989 then (q == 33863231) else (if q < 33907483 then (q == 33900989) else (q == 33907483)))) else (if q < 33951173 then (if q < 33940520 then (q == 33926258) else (if q < 33948563 then (q == 33940520) else (q == 33948563))) else (if q < 33972665 then (q == 33951173) else (if q < 34003475 then (q == 33972665) else (q == 34003475)))))))) else (if q < 35438302 then (if q < 34691410 then (if q < 34314838 then (if q < 34174594 then (if q < 34102028 then (if q < 34080764 then (q == 34049954) else (q == 34080764)) else (if q < 34104638 then (q == 34102028) else (if q < 34173002 then (q == 34104638) else (q == 34173002)))) else (if q < 34281704 then (if q < 34204717 then (q == 34174594) else (if q < 34265932 then (q == 34204717) else (q == 34265932))) else (if q < 34284028 then (q == 34281704) else (if q < 34301080 then (q == 34284028) else (q == 34301080))))) else (if q < 34435169 then (if q < 34343221 then (if q < 34326467 then (q == 34314838) else (q == 34326467)) else (if q < 34409782 then (q == 34343221) else (if q < 34416667 then (q == 34409782) else (q == 34416667)))) else (if q < 34610123 then (if q < 34537945 then (q == 34435169) else (if q < 34577295 then (q == 34537945) else (q == 34577295))) else (if q < 34615234 then (q == 34610123) else (if q < 34628065 then (q == 34615234) else (q == 34628065)))))) else (if q < 35012824 then (if q < 34768309 then (if q < 34737499 then (if q < 34719557 then (q == 34691410) else (q == 34719557)) else (if q < 34750367 then (q == 34737499) else (if q < 34766406 then (q == 34750367) else (q == 34766406)))) else (if q < 34919871 then (if q < 34768699 then (q == 34768309) else (if q < 34791489 then (q == 34768699) else (q == 34791489))) else (if q < 34920537 then (q == 34919871) else (if q < 34963636 then (q == 34920537) else (q == 34963636))))) else (if q < 35117101 then (if q < 35048615 then (if q < 35030766 then (q == 35012824) else (q == 35030766)) else (if q < 35049351 then (q == 35048615) else (if q < 35074002 then (q == 35049351) else (q == 35074002)))) else (if q < 35285480 then (if q < 35166169 then (q == 35117101) else (if q < 35284837 then (q == 35166169) else (q == 35284837))) else (if q < 35394050 then (q == 35285480) else (if q < 35396480 then (q == 35394050) else (q == 35396480))))))) else (if q < 36185416 then (if q < 36025212 then (if q < 35549945 then (if q < 35503484 then (if q < 35438945 then (q == 35438302) else (q == 35438945)) else (if q < 35534294 then (q == 35503484) else (if q < 35539024 then (q == 35534294) else (q == 35539024)))) else (if q < 35762755 then (if q < 35622511 then (q == 35549945) else (if q < 35731945 then (q == 35622511) else (q == 35731945))) else (if q < 35796751 then (q == 35762755) else (if q < 35864584 then (q == 35796751) else (q == 35864584))))) else (if q < 36063151 then (if q < 36032883 then (if q < 36032372 then (q == 36025212) else (q == 36032372)) else (if q < 36034982 then (q == 36032883) else (if q < 36052484 then (q == 36034982) else (q == 36052484)))) else (if q < 36142317 then (if q < 36075982 then (q == 36063151) else (if q < 36141585 then (q == 36075982) else (q == 36141585))) else (if q < 36171708 then (q == 36142317) else (if q < 36173127 then (q == 36171708) else (q == 36173127)))))) else (if q < 36435584 then (if q < 36251019 then (if q < 36188447 then (if q < 36185837 then (q == 36185416) else (q == 36185837)) else (if q < 36216226 then (q == 36188447) else (if q < 36216616 then (q == 36216226) else (q == 36216616)))) else (if q < 36297225 then (if q < 36281829 then (q == 36251019) else (if q < 36288526 then (q == 36281829) else (q == 36288526))) else (if q < 36368454 then (q == 36297225) else (if q < 36372049 then (q == 36368454) else (q == 36372049))))) else (if q < 36544286 then (if q < 36481483 then (if q < 36450690 then (q == 36435584) else (if q < 36478683 then (q == 36450690) else (q == 36478683))) else (if q < 36512293 then (q == 36481483) else (if q < 36521919 then (q == 36512293) else (q == 36521919)))) else (if q < 36800019 then (if q < 36733397 then (q == 36544286) else (if q < 36774750 then (q == 36733397) else (q == 36774750))) else (if q < 36810686 then (q == 36800019) else (if q < 36823517 then (q == 36810686) else (q == 36823517))))))))) else (if q < 40350966 then (if q < 38417681 then (if q < 37651696 then (if q < 37384437 then (if q < 37044760 then (if q < 36963761 then (if q < 36932951 then (q == 36886862) else (q == 36932951)) else (if q < 36964151 then (q == 36963761) else (if q < 36986941 then (q == 36964151) else (q == 36986941)))) else (if q < 37174841 then (if q < 37064872 then (q == 37044760) else (if q < 37133160 then (q == 37064872) else (q == 37133160))) else (if q < 37198225 then (q == 37174841) else (if q < 37226218 then (q == 37198225) else (q == 37226218))))) else (if q < 37498231 then (if q < 37480289 then (if q < 37395403 then (q == 37384437) else (q == 37395403)) else (if q < 37480800 then (q == 37480289) else (if q < 37493871 then (q == 37480800) else (q == 37493871)))) else (if q < 37590234 then (if q < 37524681 then (q == 37498231) else (if q < 37589502 then (q == 37524681) else (q == 37589502))) else (if q < 37621044 then (q == 37590234) else (if q < 37633754 then (q == 37621044) else (q == 37633754)))))) else (if q < 38142938 then (if q < 37883501 then (if q < 37729746 then (if q < 37698936 then (q == 37651696) else (q == 37698936)) else (if q < 37787138 then (q == 37729746) else (if q < 37812407 then (q == 37787138) else (q == 37812407)))) else (if q < 37992203 then (if q < 37922376 then (q == 37883501) else (if q < 37971209 then (q == 37922376) else (q == 37971209))) else (if q < 38080643 then (q == 37992203) else (if q < 38111453 then (q == 38080643) else (q == 38111453))))) else (if q < 38255517 then (if q < 38187229 then (if q < 38145548 then (q == 38142938) else (q == 38145548)) else (if q < 38228335 then (q == 38187229) else (if q < 38247936 then (q == 38228335) else (q == 38247936)))) else (if q < 38368579 then (if q < 38264216 then (q == 38255517) else (if q < 38337769 then (q == 38264216) else (q == 38337769))) else (if q < 38373910 then (q == 38368579) else (if q < 38399179 then (q == 38373910) else (q == 38399179))))))) else (if q < 39351428 then (if q < 39011751 then (if q < 38718744 then (if q < 38517760 then (if q < 38492677 then (q == 38417681) else (q == 38492677)) else (if q < 38631036 then (q == 38517760) else (if q < 38646142 then (q == 38631036) else (q == 38646142)))) else (if q < 38903049 then (if q < 38828178 then (q == 38718744) else (if q < 38858988 then (q == 38828178) else (q == 38858988))) else (if q < 38934764 then (q == 38903049) else (if q < 38946148 then (q == 38934764) else (q == 38946148))))) else (if q < 39148681 then (if q < 39056514 then (if q < 39031863 then (q == 39011751) else (q == 39031863)) else (if q < 39099613 then (q == 39056514) else (if q < 39121445 then (q == 39099613) else (q == 39121445)))) else (if q < 39260324 then (if q < 39165216 then (q == 39148681) else (if q < 39242215 then (q == 39165216) else (q == 39242215))) else (if q < 39265295 then (q == 39260324) else (if q < 39267905 then (q == 39265295) else (q == 39267905)))))) else (if q < 39754129 then (if q < 39491672 then (if q < 39395680 then (if q < 39370293 then (q == 39351428) else (q == 39370293)) else (if q < 39460862 then (q == 39395680) else (if q < 39468246 then (q == 39460862) else (q == 39468246)))) else (if q < 39590855 then (if q < 39521536 then (q == 39491672) else (if q < 39577680 then (q == 39521536) else (q == 39577680))) else (if q < 39608490 then (q == 39590855) else (if q < 39693683 then (q == 39608490) else (q == 39693683))))) else (if q < 40154220 then (if q < 39847148 then (if q < 39779398 then (q == 39754129) else (if q < 39847096 then (q == 39779398) else (q == 39847096))) else (if q < 39870947 then (q == 39847148) else (if q < 39896216 then (q == 39870947) else (q == 39896216)))) else (if q < 40271038 then (if q < 40166661 then (q == 40154220) else (if q < 40254603 then (q == 40166661) else (q == 40254603))) else (if q < 40276095 then (q == 40271038) else (if q < 40306905 then (q == 40276095) else (q == 40306905)))))))) else (if q < 42125450 then (if q < 41227315 then (if q < 40713212 then (if q < 40463995 then (if q < 40382681 then (if q < 40354561 then (q == 40350966) else (q == 40354561)) else (if q < 40408068 then (q == 40382681) else (if q < 40459668 then (q == 40408068) else (q == 40459668)))) else (if q < 40569362 then (if q < 40494805 then (q == 40463995) else (if q < 40504431 then (q == 40494805) else (q == 40504431))) else (if q < 40594631 then (q == 40569362) else (if q < 40613133 then (q == 40594631) else (q == 40613133))))) else (if q < 40994840 then (if q < 40841375 then (if q < 40757262 then (q == 40713212) else (q == 40757262)) else (if q < 40901755 then (q == 40841375) else (if q < 40969453 then (q == 40901755) else (q == 40969453)))) else (if q < 41102096 then (if q < 41018573 then (q == 40994840) else (if q < 41098501 then (q == 41018573) else (q == 41098501))) else (if q < 41115672 then (q == 41102096) else (if q < 41211530 then (q == 41115672) else (q == 41211530)))))) else (if q < 41588910 then (if q < 41435237 then (if q < 41251966 then (if q < 41242340 then (q == 41227315) else (q == 41242340)) else (if q < 41344133 then (q == 41251966) else (if q < 41366949 then (q == 41344133) else (q == 41366949)))) else (if q < 41507193 then (if q < 41476383 then (q == 41435237) else (if q < 41504797 then (q == 41476383) else (q == 41504797))) else (if q < 41544671 then (q == 41507193) else (if q < 41575481 then (q == 41544671) else (q == 41575481))))) else (if q < 41806914 then (if q < 41716988 then (if q < 41697480 then (q == 41588910) else (q == 41697480)) else (if q < 41742375 then (q == 41716988) else (if q < 41769650 then (q == 41742375) else (q == 41769650)))) else (if q < 41863207 then (if q < 41837724 then (q == 41806914) else (if q < 41837938 then (q == 41837724) else (q == 41837938))) else (if q < 42100181 then (q == 41863207) else (if q < 42114484 then (q == 42100181) else (q == 42114484))))))) else (if q < 42810690 then (if q < 42466490 then (if q < 42254728 then (if q < 42221594 then (if q < 42128060 then (q == 42125450) else (q == 42128060)) else (if q < 42223918 then (q == 42221594) else (if q < 42238029 then (q == 42223918) else (q == 42238029)))) else (if q < 42375059 then (if q < 42338412 then (q == 42254728) else (if q < 42349672 then (q == 42338412) else (q == 42349672))) else (if q < 42445015 then (q == 42375059) else (if q < 42447625 then (q == 42445015) else (q == 42447625))))) else (if q < 42557059 then (if q < 42517185 then (if q < 42491877 then (q == 42466490) else (q == 42491877)) else (if q < 42550013 then (q == 42517185) else (if q < 42554449 then (q == 42550013) else (q == 42554449)))) else (if q < 42659447 then (if q < 42585259 then (q == 42557059) else (if q < 42587869 then (q == 42585259) else (q == 42587869))) else (if q < 42690257 then (q == 42659447) else (if q < 42701256 then (q == 42690257) else (q == 42701256)))))) else (if q < 43247807 then (if q < 42952714 then (if q < 42847716 then (if q < 42841500 then (q == 42810690) else (q == 42841500)) else (if q < 42850326 then (q == 42847716) else (if q < 42875595 then (q == 42850326) else (q == 42875595)))) else (if q < 43103957 then (if q < 42985564 then (q == 42952714) else (if q < 43036827 then (q == 42985564) else (q == 43036827))) else (if q < 43190292 then (q == 43103957) else (if q < 43224727 then (q == 43190292) else (q == 43224727))))) else (if q < 43450758 then (if q < 43333940 then (if q < 43250417 then (q == 43247807) else (if q < 43311124 then (q == 43250417) else (q == 43311124))) else (if q < 43378192 then (q == 43333940) else (if q < 43443374 then (q == 43378192) else (q == 43443374)))) else (if q < 43562401 then (if q < 43474184 then (q == 43450758) else (if q < 43560192 then (q == 43474184) else (q == 43560192))) else (if q < 43573367 then (q == 43562401) else (if q < 43591002 then (q == 43573367) else (q == 43591002)))))))))) else (if q < 52593933 then (if q < 47172804 then (if q < 45420179 then (if q < 44320902 then (if q < 44125727 then (if q < 43965102 then (if q < 43736641 then (if q < 43702645 then (q == 43671835) else (q == 43702645)) else (if q < 43853459 then (q == 43736641) else (if q < 43892932 then (q == 43853459) else (q == 43892932)))) else (if q < 44002366 then (if q < 43972262 then (q == 43965102) else (if q < 43997952 then (q == 43972262) else (q == 43997952))) else (if q < 44033176 then (q == 44002366) else (if q < 44081475 then (q == 44033176) else (q == 44081475))))) else (if q < 44237115 then (if q < 44190909 then (if q < 44149173 then (q == 44125727) else (q == 44149173)) else (if q < 44198293 then (q == 44190909) else (if q < 44221719 then (q == 44198293) else (q == 44221719)))) else (if q < 44295633 then (if q < 44258607 then (q == 44237115) else (if q < 44289417 then (q == 44258607) else (q == 44289417))) else (if q < 44305403 then (q == 44295633) else (if q < 44307727 then (q == 44305403) else (q == 44307727)))))) else (if q < 44721111 then (if q < 44458868 then (if q < 44338537 then (if q < 44323512 then (q == 44320902) else (q == 44323512)) else (if q < 44390580 then (q == 44338537) else (if q < 44433481 then (q == 44390580) else (q == 44433481)))) else (if q < 44567646 then (if q < 44484176 then (q == 44458868) else (if q < 44551874 then (q == 44484176) else (q == 44551874))) else (if q < 44600994 then (q == 44567646) else (if q < 44695724 then (q == 44600994) else (q == 44695724))))) else (if q < 45138115 then (if q < 44984650 then (if q < 44896708 then (q == 44721111) else (q == 44896708)) else (if q < 45006142 then (q == 44984650) else (if q < 45036952 then (q == 45006142) else (q == 45036952)))) else (if q < 45317791 then (if q < 45299409 then (q == 45138115) else (if q < 45315181 then (q == 45299409) else (q == 45315181))) else (if q < 45335293 then (q == 45317791) else (if q < 45417749 then (q == 45335293) else (q == 45417749))))))) else (if q < 46274718 then (if q < 45646210 then (if q < 45527183 then (if q < 45445869 then (if q < 45443259 then (q == 45420179) else (q == 45443259)) else (if q < 45468646 then (q == 45445869) else (if q < 45471256 then (q == 45468646) else (q == 45471256)))) else (if q < 45571422 then (if q < 45529392 then (q == 45527183) else (if q < 45557993 then (q == 45529392) else (q == 45557993))) else (if q < 45573644 then (q == 45571422) else (if q < 45638826 then (q == 45573644) else (q == 45638826))))) else (if q < 45820450 then (if q < 45724887 then (if q < 45669636 then (q == 45646210) else (q == 45669636)) else (if q < 45755644 then (q == 45724887) else (if q < 45786454 then (q == 45755644) else (q == 45786454)))) else (if q < 46082828 then (if q < 45932093 then (q == 45820450) else (if q < 46048911 then (q == 45932093) else (q == 46048911))) else (if q < 46165284 then (q == 46082828) else (if q < 46204106 then (q == 46165284) else (q == 46204106)))))) else (if q < 46567771 then (if q < 46430137 then (if q < 46320924 then (if q < 46305528 then (q == 46274718) else (q == 46305528)) else (if q < 46357571 then (q == 46320924) else (if q < 46427527 then (q == 46357571) else (q == 46427527)))) else (if q < 46474389 then (if q < 46432567 then (q == 46430137) else (if q < 46457650 then (q == 46432567) else (q == 46457650))) else (if q < 46536961 then (q == 46474389) else (if q < 46539571 then (q == 46536961) else (q == 46539571))))) else (if q < 46832838 then (if q < 46586032 then (if q < 46567985 then (q == 46567771) else (if q < 46570381 then (q == 46567985) else (q == 46570381))) else (if q < 46763098 then (q == 46586032) else (if q < 46830228 then (q == 46763098) else (q == 46830228)))) else (if q < 47019339 then (if q < 46916563 then (q == 46832838) else (if q < 46951641 then (q == 46916563) else (q == 46951641))) else (if q < 47068459 then (q == 47019339) else (if q < 47105106 then (q == 47068459) else (q == 47105106)))))))) else (if q < 49453768 then (if q < 48431490 then (if q < 47753445 then (if q < 47317916 then (if q < 47205185 then (if q < 47177672 then (q == 47172804) else (q == 47177672)) else (if q < 47221924 then (q == 47205185) else (if q < 47287106 then (q == 47221924) else (q == 47287106)))) else (if q < 47580373 then (if q < 47419102 then (q == 47317916) else (if q < 47530745 then (q == 47419102) else (q == 47530745))) else (if q < 47613201 then (q == 47580373) else (if q < 47722635 then (q == 47613201) else (q == 47722635))))) else (if q < 48015688 then (if q < 47875444 then (if q < 47766874 then (q == 47753445) else (q == 47766874)) else (if q < 47920339 then (q == 47875444) else (if q < 47984878 then (q == 47920339) else (q == 47984878)))) else (if q < 48278145 then (if q < 48015902 then (q == 48015688) else (if q < 48166637 then (q == 48015902) else (q == 48166637))) else (if q < 48287915 then (q == 48278145) else (if q < 48399558 then (q == 48287915) else (q == 48399558)))))) else (if q < 48763223 then (if q < 48622979 then (if q < 48516376 then (if q < 48441380 then (q == 48431490) else (q == 48441380)) else (if q < 48541459 then (q == 48516376) else (if q < 48553023 then (q == 48541459) else (q == 48553023)))) else (if q < 48669841 then (if q < 48625589 then (q == 48622979) else (if q < 48653102 then (q == 48625589) else (q == 48653102))) else (if q < 48732413 then (q == 48669841) else (if q < 48735023 then (q == 48732413) else (q == 48735023))))) else (if q < 49179025 then (if q < 49025680 then (if q < 48765833 then (q == 48763223) else (q == 48765833)) else (if q < 49028290 then (q == 49025680) else (if q < 49035450 then (q == 49028290) else (q == 49035450)))) else (if q < 49297693 then (if q < 49188915 then (q == 49179025) else (if q < 49288994 then (q == 49188915) else (q == 49288994))) else (if q < 49300303 then (q == 49297693) else (if q < 49451158 then (q == 49300303) else (q == 49451158))))))) else (if q < 51146016 then (if q < 50384905 then (if q < 49777614 then (if q < 49614554 then (if q < 49553847 then (q == 49453768) else (q == 49553847)) else (if q < 49637370 then (q == 49614554) else (if q < 49746804 then (q == 49637370) else (q == 49746804)))) else (if q < 50065340 then (if q < 50040071 then (q == 49777614) else (if q < 50047838 then (q == 50040071) else (q == 50047838))) else (if q < 50201303 then (q == 50065340) else (if q < 50301382 then (q == 50201303) else (q == 50301382))))) else (if q < 50626942 then (if q < 50483367 then (if q < 50398481 then (q == 50384905) else (q == 50398481)) else (if q < 50494339 then (q == 50483367) else (if q < 50525149 then (q == 50494339) else (q == 50525149)))) else (if q < 50745610 then (if q < 50636832 then (q == 50626942) else (if q < 50736911 then (q == 50636832) else (q == 50736911))) else (if q < 50787606 then (q == 50745610) else (if q < 50899075 then (q == 50787606) else (q == 50899075)))))) else (if q < 51832822 then (if q < 51520838 then (if q < 51493145 then (if q < 51187697 then (q == 51146016) else (q == 51187697)) else (if q < 51495755 then (q == 51493145) else (if q < 51513257 then (q == 51495755) else (q == 51513257)))) else (if q < 51721179 then (if q < 51646610 then (q == 51520838) else (if q < 51649220 then (q == 51646610) else (q == 51649220))) else (if q < 51749299 then (q == 51721179) else (if q < 51830613 then (q == 51749299) else (q == 51830613))))) else (if q < 52235523 then (if q < 51973066 then (if q < 51861423 then (q == 51832822) else (if q < 51942256 then (q == 51861423) else (q == 51942256))) else (if q < 52123880 then (q == 51973066) else (if q < 52149149 then (q == 52123880) else (q == 52149149)))) else (if q < 52468714 then (if q < 52260792 then (q == 52235523) else (if q < 52268373 then (q == 52260792) else (q == 52268373))) else (if q < 52507536 then (q == 52468714) else (if q < 52578148 then (q == 52507536) else (q == 52578148))))))))) else (if q < 57866315 then (if q < 55331720 then (if q < 54056875 then (if q < 53271506 then (if q < 52843001 then (if q < 52635614 then (if q < 52608958 then (q == 52593933) else (q == 52608958)) else (if q < 52661001 then (q == 52635614) else (if q < 52733567 then (q == 52661001) else (q == 52733567)))) else (if q < 53136268 then (if q < 52871415 then (q == 52843001) else (if q < 52873811 then (q == 52871415) else (q == 52873811))) else (if q < 53161537 then (q == 53136268) else (if q < 53255071 then (q == 53161537) else (q == 53255071))))) else (if q < 53597066 then (if q < 53408536 then (if q < 53383149 then (q == 53271506) else (q == 53383149)) else (if q < 53481102 then (q == 53408536) else (if q < 53590536 then (q == 53481102) else (q == 53590536)))) else (if q < 53883803 then (if q < 53621346 then (q == 53597066) else (if q < 53716290 then (q == 53621346) else (q == 53716290))) else (if q < 53916631 then (q == 53883803) else (if q < 54026065 then (q == 53916631) else (q == 54026065)))))) else (if q < 54719423 then (if q < 54476851 then (if q < 54319332 then (if q < 54283894 then (q == 54056875) else (q == 54283894)) else (if q < 54344601 then (q == 54319332) else (if q < 54367417 then (q == 54344601) else (q == 54367417)))) else (if q < 54609454 then (if q < 54507661 then (q == 54476851) else (if q < 54591345 then (q == 54507661) else (q == 54591345))) else (if q < 54700558 then (q == 54609454) else (if q < 54702988 then (q == 54700558) else (q == 54702988))))) else (if q < 54856453 then (if q < 54770118 then (if q < 54744810 then (q == 54719423) else (q == 54744810)) else (if q < 54809992 then (q == 54770118) else (if q < 54840802 then (q == 54809992) else (q == 54840802)))) else (if q < 55069263 then (if q < 54929019 then (q == 54856453) else (if q < 55038453 then (q == 54929019) else (q == 55038453))) else (if q < 55103259 then (q == 55069263) else (if q < 55128528 then (q == 55103259) else (q == 55128528))))))) else (if q < 56562869 then (if q < 55815334 then (if q < 55492345 then (if q < 55356989 then (if q < 55338880 then (q == 55331720) else (q == 55338880)) else (if q < 55448093 then (q == 55356989) else (if q < 55466958 then (q == 55448093) else (q == 55466958)))) else (if q < 55603733 then (if q < 55557527 then (q == 55492345) else (if q < 55588337 then (q == 55557527) else (q == 55588337))) else (if q < 55731811 then (q == 55603733) else (if q < 55757198 then (q == 55731811) else (q == 55757198))))) else (if q < 56250885 then (if q < 55924768 then (if q < 55850794 then (q == 55815334) else (q == 55850794)) else (if q < 55955578 then (q == 55924768) else (if q < 56218035 then (q == 55955578) else (q == 56218035)))) else (if q < 56479346 then (if q < 56351268 then (q == 56250885) else (if q < 56451226 then (q == 56351268) else (q == 56451226))) else (if q < 56504733 then (q == 56479346) else (if q < 56560660 then (q == 56504733) else (q == 56560660)))))) else (if q < 57036254 then (if q < 56786797 then (if q < 56591470 then (if q < 56576445 then (q == 56562869) else (q == 56576445)) else (if q < 56672303 then (q == 56591470) else (if q < 56703113 then (q == 56672303) else (q == 56703113)))) else (if q < 56940262 then (if q < 56853927 then (q == 56786797) else (if q < 56896010 then (q == 56853927) else (q == 56896010))) else (if q < 56965570 then (q == 56940262) else (if q < 57005444 then (q == 56965570) else (q == 57005444))))) else (if q < 57570724 then (if q < 57323980 then (if q < 57237583 then (q == 57036254) else (if q < 57298711 then (q == 57237583) else (q == 57298711))) else (if q < 57391048 then (q == 57323980) else (if q < 57463614 then (q == 57391048) else (q == 57463614)))) else (if q < 57698802 then (if q < 57573048 then (q == 57570724) else (if q < 57603858 then (q == 57573048) else (q == 57603858))) else (if q < 57724189 then (q == 57698802) else (if q < 57799185 then (q == 57724189) else (q == 57799185)))))))) else (if q < 61670309 then (if q < 59474857 then (if q < 58756112 then (if q < 58301844 then (if q < 57952650 then (if q < 57899143 then (q == 57866315) else (q == 57899143)) else (if q < 58008577 then (q == 57952650) else (if q < 58039387 then (q == 58008577) else (q == 58039387)))) else (if q < 58471724 then (if q < 58318259 then (q == 58301844) else (if q < 58446337 then (q == 58318259) else (q == 58446337))) else (if q < 58646678 then (q == 58471724) else (if q < 58685500 then (q == 58646678) else (q == 58685500))))) else (if q < 59049379 then (if q < 58838965 then (if q < 58786922 then (q == 58756112) else (q == 58786922)) else (if q < 58911531 then (q == 58838965) else (if q < 59020965 then (q == 58911531) else (q == 59020965)))) else (if q < 59321392 then (if q < 59051775 then (q == 59049379) else (if q < 59314232 then (q == 59051775) else (q == 59314232))) else (if q < 59430605 then (q == 59321392) else (if q < 59433035 then (q == 59430605) else (q == 59433035)))))) else (if q < 60333780 then (if q < 59766176 then (if q < 59570849 then (if q < 59540039 then (q == 59474857) else (q == 59540039)) else (if q < 59586500 then (q == 59570849) else (if q < 59659066 then (q == 59586500) else (q == 59659066)))) else (if q < 59833306 then (if q < 59768500 then (q == 59766176) else (if q < 59799310 then (q == 59768500) else (q == 59799310))) else (if q < 59919641 then (q == 59833306) else (if q < 60061767 then (q == 59919641) else (q == 60061767))))) else (if q < 60987956 then (if q < 60769309 then (if q < 60487245 then (q == 60333780) else (q == 60487245)) else (if q < 60878522 then (q == 60769309) else (if q < 60922774 then (q == 60878522) else (q == 60922774)))) else (if q < 61431958 then (if q < 61018766 then (q == 60987956) else (if q < 61281223 then (q == 61018766) else (q == 61281223))) else (if q < 61516844 then (q == 61431958) else (if q < 61626057 then (q == 61516844) else (q == 61626057))))))) else (if q < 66136736 then (if q < 62879875 then (if q < 62028758 then (if q < 61766301 then (if q < 61735491 then (q == 61670309) else (q == 61735491)) else (if q < 61781697 then (q == 61766301) else (if q < 61935162 then (q == 61781697) else (q == 61935162)))) else (if q < 62529232 then (if q < 62300771 then (q == 62028758) else (if q < 62454236 then (q == 62300771) else (q == 62454236))) else (if q < 62554315 then (q == 62529232) else (if q < 62682697 then (q == 62554315) else (q == 62682697))))) else (if q < 64496223 then (if q < 63748688 then (if q < 63627410 then (q == 62879875) else (q == 63627410)) else (if q < 63902153 then (q == 63748688) else (if q < 64002232 then (q == 63902153) else (q == 64002232)))) else (if q < 65734035 then (if q < 64649688 then (q == 64496223) else (if q < 64749767 then (q == 64649688) else (q == 64749767))) else (if q < 65843469 then (q == 65734035) else (if q < 65874279 then (q == 65843469) else (q == 65874279)))))) else (if q < 68732279 then (if q < 67609922 then (if q < 67291386 then (if q < 67181952 then (q == 66136736) else (q == 67181952)) else (if q < 67322196 then (q == 67291386) else (if q < 67584653 then (q == 67322196) else (q == 67584653)))) else (if q < 68069731 then (if q < 67929487 then (q == 67609922) else (if q < 68038921 then (q == 67929487) else (q == 68038921))) else (if q < 68332188 then (q == 68069731) else (if q < 68604201 then (q == 68332188) else (q == 68604201))))) else (if q < 71911999 then (if q < 70205583 then (if q < 68757666 then (q == 68732279) else (if q < 70052118 then (q == 68757666) else (q == 70052118))) else (if q < 70799653 then (q == 70205583) else (if q < 70953118 then (q == 70799653) else (q == 70953118)))) else (if q < 72314700 then (if q < 72021433 then (q == 71911999) else (if q < 72052243 then (q == 72021433) else (q == 72052243))) else (if q < 74782165 then (q == 72314700) else (if q < 74935630 then (q == 74782165) else (q == 74935630))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up3 : scan (rejectedDemand queries 244996695 17295624 hit3) (upCost.drop 0) 3 67455362 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk0 : scan (hit3) (downCost.drop 16) 2 74935630 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk1 : scan (hit3) (downCost.drop 16) 1 55403677 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk2 : scan (hit3) (downCost.drop 15) 2 74935630 0 = false := by
  change scan (hit3) (19531953 :: downCost.drop 16) 2 74935630 0 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 16) 2 74935630 0
    (by decide) (by decide) down3Chunk0 down3Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk3 : scan (hit3) (downCost.drop 15) 1 55703196 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk4 : scan (hit3) (downCost.drop 14) 2 74935630 0 = false := by
  change scan (hit3) (19232434 :: downCost.drop 15) 2 74935630 0 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 15) 2 74935630 0
    (by decide) (by decide) down3Chunk2 down3Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk5 : scan (hit3) (downCost.drop 14) 1 56194649 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk6 : scan (hit3) (downCost.drop 13) 2 74935630 0 = false := by
  change scan (hit3) (18740981 :: downCost.drop 14) 2 74935630 0 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 14) 2 74935630 0
    (by decide) (by decide) down3Chunk4 down3Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk7 : scan (hit3) (downCost.drop 13) 1 56739985 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk8 : scan (hit3) (downCost.drop 12) 2 74935630 0 = false := by
  change scan (hit3) (18195645 :: downCost.drop 13) 2 74935630 0 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 13) 2 74935630 0
    (by decide) (by decide) down3Chunk6 down3Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk9 : scan (hit3) (downCost.drop 12) 1 56934391 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk10 : scan (hit3) (downCost.drop 11) 2 74935630 0 = false := by
  change scan (hit3) (18001239 :: downCost.drop 12) 2 74935630 0 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 12) 2 74935630 0
    (by decide) (by decide) down3Chunk8 down3Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk11 : scan (hit3) (downCost.drop 11) 1 58007642 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk12 : scan (hit3) (downCost.drop 10) 2 74935630 0 = false := by
  change scan (hit3) (16927988 :: downCost.drop 11) 2 74935630 0 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 11) 2 74935630 0
    (by decide) (by decide) down3Chunk10 down3Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk13 : scan (hit3) (downCost.drop 10) 1 58243578 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk14 : scan (hit3) (downCost.drop 9) 2 74935630 0 = false := by
  change scan (hit3) (16692052 :: downCost.drop 10) 2 74935630 0 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 10) 2 74935630 0
    (by decide) (by decide) down3Chunk12 down3Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk15 : scan (hit3) (downCost.drop 9) 1 58737955 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk16 : scan (hit3) (downCost.drop 8) 2 74935630 0 = false := by
  change scan (hit3) (16197675 :: downCost.drop 9) 2 74935630 0 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 9) 2 74935630 0
    (by decide) (by decide) down3Chunk14 down3Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk17 : scan (hit3) (downCost.drop 8) 1 58996708 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk18 : scan (hit3) (downCost.drop 7) 2 74935630 0 = false := by
  change scan (hit3) (15938922 :: downCost.drop 8) 2 74935630 0 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 8) 2 74935630 0
    (by decide) (by decide) down3Chunk16 down3Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk19 : scan (hit3) (downCost.drop 7) 1 60721209 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk20 : scan (hit3) (downCost.drop 6) 2 74935630 0 = false := by
  change scan (hit3) (14214421 :: downCost.drop 7) 2 74935630 0 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 7) 2 74935630 0
    (by decide) (by decide) down3Chunk18 down3Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk21 : scan (hit3) (downCost.drop 6) 1 62766434 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk22 : scan (hit3) (downCost.drop 5) 2 74935630 0 = false := by
  change scan (hit3) (12169196 :: downCost.drop 6) 2 74935630 0 = false
  exact scan_reassemble (hit3) 12169196 (downCost.drop 6) 2 74935630 0
    (by decide) (by decide) down3Chunk20 down3Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk23 : scan (hit3) (downCost.drop 5) 1 63525869 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk24 : scan (hit3) (downCost.drop 4) 2 74935630 0 = false := by
  change scan (hit3) (11409761 :: downCost.drop 5) 2 74935630 0 = false
  exact scan_reassemble (hit3) 11409761 (downCost.drop 5) 2 74935630 0
    (by decide) (by decide) down3Chunk22 down3Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk25 : scan (hit3) (downCost.drop 4) 1 63920955 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk26 : scan (hit3) (downCost.drop 3) 2 74935630 0 = false := by
  change scan (hit3) (11014675 :: downCost.drop 4) 2 74935630 0 = false
  exact scan_reassemble (hit3) 11014675 (downCost.drop 4) 2 74935630 0
    (by decide) (by decide) down3Chunk24 down3Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk27 : scan (hit3) (downCost.drop 3) 1 64742776 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk28 : scan (hit3) (downCost.drop 2) 2 74935630 0 = false := by
  change scan (hit3) (10192854 :: downCost.drop 3) 2 74935630 0 = false
  exact scan_reassemble (hit3) 10192854 (downCost.drop 3) 2 74935630 0
    (by decide) (by decide) down3Chunk26 down3Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk29 : scan (hit3) (downCost.drop 2) 1 66057414 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk30 : scan (hit3) (downCost.drop 1) 2 74935630 0 = false := by
  change scan (hit3) (8878216 :: downCost.drop 2) 2 74935630 0 = false
  exact scan_reassemble (hit3) 8878216 (downCost.drop 2) 2 74935630 0
    (by decide) (by decide) down3Chunk28 down3Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk31 : scan (hit3) (downCost.drop 1) 1 66518222 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3 : scan (hit3) (downCost.drop 0) 2 74935630 0 = false := by
  change scan (hit3) (8417408 :: downCost.drop 1) 2 74935630 0 = false
  exact scan_reassemble (hit3) 8417408 (downCost.drop 1) 2 74935630 0
    (by decide) (by decide) down3Chunk30 down3Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=3) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 244996695 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 244996695 84750986 2 3 17295624 9815356 downCost upCost queries hit3 downOrder upOrder qBound
  · exact floor ([8417408,8878216] : List ℕ).toFinset downCost.toFinset 2 8878216 17295624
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=3 := by omega
  exact row3 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := SparseExchangePoints.answer
