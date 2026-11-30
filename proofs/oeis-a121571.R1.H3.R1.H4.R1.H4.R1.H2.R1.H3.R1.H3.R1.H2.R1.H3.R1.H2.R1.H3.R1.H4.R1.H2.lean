import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def hit4 (q : ℕ) : Bool := (if q < 36770849 then (if q < 31107487 then (if q < 29067930 then (if q < 28200291 then (if q < 27907024 then (if q < 27752893 then (if q < 27575761 then (if q < 27527462 then (if q < 27518850 then (q == 27496652) else (q == 27518850)) else (if q < 27561458 then (q == 27527462) else (if q < 27570893 then (q == 27561458) else (q == 27570893)))) else (if q < 27643459 then (if q < 27586727 then (q == 27575761) else (if q < 27620013 then (q == 27586727) else (q == 27620013))) else (if q < 27685195 then (q == 27643459) else (if q < 27716005 then (q == 27685195) else (q == 27716005))))) else (if q < 27799689 then (if q < 27789919 then (if q < 27781307 then (q == 27752893) else (if q < 27783703 then (q == 27781307) else (q == 27783703))) else (if q < 27797079 then (q == 27789919) else (if q < 27797590 then (q == 27797079) else (q == 27797590)))) else (if q < 27827858 then (if q < 27815188 then (q == 27799689) else (if q < 27817191 then (q == 27815188) else (q == 27817191))) else (if q < 27840689 then (q == 27827858) else (if q < 27906292 then (q == 27840689) else (q == 27906292)))))) else (if q < 28015726 then (if q < 27950544 then (if q < 27927767 then (if q < 27925157 then (q == 27907024) else (q == 27925157)) else (if q < 27937834 then (q == 27927767) else (if q < 27950123 then (q == 27937834) else (q == 27950123)))) else (if q < 27980933 then (if q < 27953154 then (q == 27950544) else (if q < 27978462 then (q == 27953154) else (q == 27978462))) else (if q < 27981323 then (q == 27980933) else (if q < 28011290 then (q == 27981323) else (q == 28011290))))) else (if q < 28120724 then (if q < 28046536 then (if q < 28045783 then (q == 28015726) else (if q < 28046160 then (q == 28045783) else (q == 28046160))) else (if q < 28053320 then (q == 28046536) else (if q < 28061932 then (q == 28053320) else (q == 28061932)))) else (if q < 28164963 then (if q < 28151534 then (q == 28120724) else (if q < 28162533 then (q == 28151534) else (q == 28162533))) else (if q < 28190010 then (q == 28164963) else (if q < 28199248 then (q == 28190010) else (q == 28199248))))))) else (if q < 28686004 then (if q < 28390994 then (if q < 28271967 then (if q < 28215397 then (if q < 28206785 then (q == 28200291) else (q == 28206785)) else (if q < 28243390 then (q == 28215397) else (if q < 28268659 then (q == 28243390) else (q == 28268659)))) else (if q < 28308993 then (if q < 28273533 then (q == 28271967) else (if q < 28302777 then (q == 28273533) else (q == 28302777))) else (if q < 28318428 then (q == 28308993) else (if q < 28382967 then (q == 28318428) else (q == 28382967))))) else (if q < 28564726 then (if q < 28498104 then (if q < 28413777 then (q == 28390994) else (if q < 28413991 then (q == 28413777) else (q == 28413991))) else (if q < 28500428 then (q == 28498104) else (if q < 28531238 then (q == 28500428) else (q == 28531238)))) else (if q < 28588224 then (if q < 28565234 then (q == 28564726) else (if q < 28575393 then (q == 28565234) else (q == 28575393))) else (if q < 28651569 then (q == 28588224) else (if q < 28676234 then (q == 28651569) else (q == 28676234)))))) else (if q < 28937545 then (if q < 28809467 then (if q < 28728468 then (if q < 28697658 then (q == 28686004) else (if q < 28709084 then (q == 28697658) else (q == 28709084))) else (if q < 28728858 then (q == 28728468) else (if q < 28793695 then (q == 28728858) else (q == 28793695)))) else (if q < 28909425 then (if q < 28829579 then (q == 28809467) else (if q < 28839469 then (q == 28829579) else (q == 28839469))) else (if q < 28912035 then (q == 28909425) else (if q < 28914465 then (q == 28912035) else (q == 28914465))))) else (if q < 29021469 then (if q < 28990925 then (if q < 28939548 then (q == 28937545) else (if q < 28962932 then (q == 28939548) else (q == 28962932))) else (if q < 29018859 then (q == 28990925) else (if q < 29021068 then (q == 29018859) else (q == 29021068)))) else (if q < 29049669 then (if q < 29023678 then (q == 29021469) else (if q < 29034644 then (q == 29023678) else (q == 29034644))) else (if q < 29052279 then (q == 29049669) else (if q < 29065708 then (q == 29052279) else (q == 29065708)))))))) else (if q < 29993042 then (if q < 29577114 then (if q < 29354209 then (if q < 29219173 then (if q < 29133112 then (if q < 29130502 then (q == 29067930) else (q == 29130502)) else (if q < 29161312 then (q == 29133112) else (if q < 29163922 then (q == 29161312) else (q == 29163922)))) else (if q < 29262938 then (if q < 29244996 then (q == 29219173) else (if q < 29245507 then (q == 29244996) else (q == 29245507))) else (if q < 29312126 then (q == 29262938) else (if q < 29314736 then (q == 29312126) else (q == 29314736))))) else (if q < 29423769 then (if q < 29391016 then (if q < 29354941 then (q == 29354209) else (if q < 29385751 then (q == 29354941) else (q == 29385751))) else (if q < 29398461 then (q == 29391016) else (if q < 29416403 then (q == 29398461) else (q == 29416403)))) else (if q < 29463643 then (if q < 29426379 then (q == 29423769) else (if q < 29433539 then (q == 29426379) else (q == 29433539))) else (if q < 29494453 then (q == 29463643) else (if q < 29501237 then (q == 29494453) else (q == 29501237)))))) else (if q < 29719884 then (if q < 29659570 then (if q < 29610450 then (if q < 29587004 then (q == 29577114) else (q == 29587004)) else (if q < 29648208 then (q == 29610450) else (if q < 29654702 then (q == 29648208) else (q == 29654702)))) else (if q < 29687739 then (if q < 29673477 then (q == 29659570) else (if q < 29687083 then (q == 29673477) else (q == 29687083))) else (if q < 29695782 then (q == 29687739) else (if q < 29698392 then (q == 29695782) else (q == 29698392))))) else (if q < 29799814 then (if q < 29769004 then (if q < 29750694 then (q == 29719884) else (if q < 29756910 then (q == 29750694) else (q == 29756910))) else (if q < 29782179 then (q == 29769004) else (if q < 29797173 then (q == 29782179) else (q == 29797173)))) else (if q < 29851857 then (if q < 29827983 then (q == 29799814) else (if q < 29849247 then (q == 29827983) else (q == 29849247))) else (if q < 29921813 then (q == 29851857) else (if q < 29951936 then (q == 29921813) else (q == 29951936))))))) else (if q < 30467419 then (if q < 30163886 then (if q < 30062057 then (if q < 30013151 then (if q < 30012643 then (q == 29993042) else (q == 30012643)) else (if q < 30028923 then (q == 30013151) else (if q < 30031247 then (q == 30028923) else (q == 30031247)))) else (if q < 30102476 then (if q < 30062271 then (q == 30062057) else (if q < 30090440 then (q == 30062271) else (q == 30090440))) else (if q < 30133286 then (q == 30102476) else (if q < 30157001 then (q == 30133286) else (q == 30157001))))) else (if q < 30357985 then (if q < 30257384 then (if q < 30182388 then (q == 30163886) else (if q < 30248772 then (q == 30182388) else (q == 30248772))) else (if q < 30324514 then (q == 30257384) else (if q < 30357342 then (q == 30324514) else (q == 30357342)))) else (if q < 30410849 then (if q < 30395743 then (q == 30357985) else (if q < 30402237 then (q == 30395743) else (q == 30402237))) else (if q < 30445927 then (q == 30410849) else (if q < 30466776 then (q == 30445927) else (q == 30466776)))))) else (if q < 30795834 then (if q < 30667756 then (if q < 30513625 then (if q < 30497586 then (q == 30467419) else (if q < 30498229 then (q == 30497586) else (q == 30498229))) else (if q < 30599392 then (q == 30513625) else (if q < 30667090 then (q == 30599392) else (q == 30667090)))) else (if q < 30760043 then (if q < 30699471 then (q == 30667756) else (if q < 30710855 then (q == 30699471) else (q == 30710855))) else (if q < 30760686 then (q == 30760043) else (if q < 30776458 then (q == 30760686) else (q == 30776458))))) else (if q < 30913388 then (if q < 30864320 then (if q < 30796570 then (q == 30795834) else (if q < 30821221 then (q == 30796570) else (q == 30821221))) else (if q < 30881456 then (q == 30864320) else (if q < 30904536 then (q == 30881456) else (q == 30904536)))) else (if q < 31032699 then (if q < 30929923 then (q == 30913388) else (if q < 31025031 then (q == 30929923) else (q == 31025031))) else (if q < 31034921 then (q == 31032699) else (if q < 31104877 then (q == 31034921) else (q == 31104877))))))))) else (if q < 33890157 then (if q < 32291505 then (if q < 31779591 then (if q < 31369730 then (if q < 31216921 then (if q < 31143699 then (if q < 31135000 then (q == 31107487) else (q == 31135000)) else (if q < 31186164 then (q == 31143699) else (if q < 31214311 then (q == 31186164) else (q == 31214311)))) else (if q < 31261160 then (if q < 31245121 then (q == 31216921) else (if q < 31247731 then (q == 31245121) else (q == 31247731))) else (if q < 31286243 then (q == 31261160) else (if q < 31297164 then (q == 31286243) else (q == 31297164))))) else (if q < 31510188 then (if q < 31479164 then (if q < 31414625 then (q == 31369730) else (if q < 31458390 then (q == 31414625) else (q == 31458390))) else (if q < 31507578 then (q == 31479164) else (if q < 31509974 then (q == 31507578) else (q == 31509974)))) else (if q < 31611855 then (if q < 31544105 then (q == 31510188) else (if q < 31611803 then (q == 31544105) else (q == 31611803))) else (if q < 31660923 then (q == 31611855) else (if q < 31772431 then (q == 31660923) else (q == 31772431)))))) else (if q < 32044699 then (if q < 31918927 then (if q < 31888804 then (if q < 31782201 then (q == 31779591) else (q == 31782201)) else (if q < 31891234 then (q == 31888804) else (if q < 31893844 then (q == 31891234) else (q == 31893844)))) else (if q < 31998238 then (if q < 31933056 then (q == 31918927) else (if q < 31935666 then (q == 31933056) else (q == 31935666))) else (if q < 32029048 then (q == 31998238) else (if q < 32035745 then (q == 32029048) else (q == 32035745))))) else (if q < 32224375 then (if q < 32117265 then (if q < 32047309 then (q == 32044699) else (if q < 32115673 then (q == 32047309) else (q == 32115673))) else (if q < 32119268 then (q == 32117265) else (if q < 32147388 then (q == 32119268) else (q == 32147388)))) else (if q < 32257509 then (if q < 32226699 then (q == 32224375) else (if q < 32228702 then (q == 32226699) else (q == 32228702))) else (if q < 32259512 then (q == 32257509) else (if q < 32269138 then (q == 32259512) else (q == 32269138))))))) else (if q < 32973437 then (if q < 32666462 then (if q < 32521969 then (if q < 32377840 then (if q < 32359338 then (q == 32291505) else (q == 32359338)) else (if q < 32480616 then (q == 32377840) else (if q < 32519966 then (q == 32480616) else (q == 32519966)))) else (if q < 32557905 then (if q < 32529736 then (q == 32521969) else (if q < 32547238 then (q == 32529736) else (q == 32547238))) else (if q < 32570736 then (q == 32557905) else (if q < 32634081 then (q == 32570736) else (q == 32634081))))) else (if q < 32783280 then (if q < 32710980 then (if q < 32680170 then (q == 32666462) else (if q < 32683201 then (q == 32680170) else (q == 32683201))) else (if q < 32711370 then (q == 32710980) else (if q < 32734160 then (q == 32711370) else (q == 32734160)))) else (if q < 32866803 then (if q < 32791979 then (q == 32783280) else (if q < 32863208 then (q == 32791979) else (q == 32863208))) else (if q < 32880379 then (q == 32866803) else (if q < 32945444 then (q == 32880379) else (q == 32945444)))))) else (if q < 33336721 then (if q < 33131656 then (if q < 33007047 then (if q < 32976237 then (q == 32973437) else (if q < 32992022 then (q == 32976237) else (q == 32992022))) else (if q < 33016673 then (q == 33007047) else (if q < 33108840 then (q == 33016673) else (q == 33108840)))) else (if q < 33241090 then (if q < 33227508 then (q == 33131656) else (if q < 33228151 then (q == 33227508) else (q == 33228151))) else (if q < 33269504 then (q == 33241090) else (if q < 33271900 then (q == 33269504) else (q == 33271900))))) else (if q < 33534357 then (if q < 33446155 then (if q < 33380973 then (q == 33336721) else (if q < 33381616 then (q == 33380973) else (q == 33381616))) else (if q < 33476965 then (q == 33446155) else (if q < 33481695 then (q == 33476965) else (q == 33481695)))) else (if q < 33669595 then (if q < 33559626 then (q == 33534357) else (if q < 33627914 then (q == 33559626) else (q == 33627914))) else (if q < 33739422 then (q == 33669595) else (if q < 33879191 then (q == 33739422) else (q == 33879191)))))))) else (if q < 35208081 then (if q < 34424154 then (if q < 34114379 then (if q < 33988625 then (if q < 33975043 then (if q < 33892767 then (q == 33890157) else (q == 33892767)) else (if q < 33975554 then (q == 33975043) else (if q < 33977653 then (q == 33975554) else (q == 33977653)))) else (if q < 34019435 then (if q < 33995155 then (q == 33988625) else (if q < 34002736 then (q == 33995155) else (q == 34002736))) else (if q < 34084256 then (q == 34019435) else (if q < 34084988 then (q == 34084256) else (q == 34084988))))) else (if q < 34231197 then (if q < 34131118 then (if q < 34115798 then (q == 34114379) else (if q < 34128508 then (q == 34115798) else (q == 34128508))) else (if q < 34193690 then (q == 34131118) else (if q < 34224500 then (q == 34193690) else (q == 34224500)))) else (if q < 34314720 then (if q < 34239896 then (q == 34231197) else (if q < 34281892 then (q == 34239896) else (q == 34281892))) else (if q < 34378255 then (q == 34314720) else (if q < 34393361 then (q == 34378255) else (q == 34393361)))))) else (if q < 34868664 then (if q < 34640302 then (if q < 34486957 then (if q < 34454964 then (q == 34424154) else (if q < 34465963 then (q == 34454964) else (q == 34465963))) else (if q < 34575397 then (q == 34486957) else (if q < 34606207 then (q == 34575397) else (q == 34606207)))) else (if q < 34742690 then (if q < 34681983 then (q == 34640302) else (if q < 34717421 then (q == 34681983) else (q == 34717421))) else (if q < 34750271 then (q == 34742690) else (if q < 34758970 then (q == 34750271) else (q == 34758970))))) else (if q < 35015124 then (if q < 34989434 then (if q < 34912435 then (q == 34868664) else (if q < 34987431 then (q == 34912435) else (q == 34987431))) else (if q < 35007543 then (q == 34989434) else (if q < 35012514 then (q == 35007543) else (q == 35012514)))) else (if q < 35117512 then (if q < 35075831 then (q == 35015124) else (if q < 35098647 then (q == 35075831) else (q == 35098647))) else (if q < 35140896 then (q == 35117512) else (if q < 35142899 then (q == 35140896) else (q == 35142899))))))) else (if q < 35955616 then (if q < 35526617 then (if q < 35338074 then (if q < 35238891 then (if q < 35215465 then (q == 35208081) else (q == 35215465)) else (if q < 35324899 then (q == 35238891) else (if q < 35327108 then (q == 35324899) else (q == 35327108)))) else (if q < 35440902 then (if q < 35355709 then (q == 35338074) else (if q < 35436542 then (q == 35355709) else (q == 35436542))) else (if q < 35467352 then (q == 35440902) else (if q < 35501348 then (q == 35467352) else (q == 35501348))))) else (if q < 35755078 then (if q < 35643435 then (if q < 35594367 then (q == 35526617) else (if q < 35618166 then (q == 35594367) else (q == 35618166))) else (if q < 35729809 then (q == 35643435) else (if q < 35736969 then (q == 35729809) else (q == 35736969)))) else (if q < 35865047 then (if q < 35762659 then (q == 35755078) else (if q < 35846182 then (q == 35762659) else (q == 35846182))) else (if q < 35890434 then (q == 35865047) else (if q < 35913880 then (q == 35890434) else (q == 35913880)))))) else (if q < 36198188 then (if q < 36072434 then (if q < 36001822 then (if q < 35963000 then (q == 35955616) else (if q < 35986426 then (q == 35963000) else (q == 35986426))) else (if q < 36023314 then (q == 36001822) else (if q < 36054124 then (q == 36023314) else (q == 36054124)))) else (if q < 36103244 then (if q < 36085609 then (q == 36072434) else (if q < 36088219 then (q == 36085609) else (q == 36088219))) else (if q < 36129900 then (q == 36103244) else (if q < 36155287 then (q == 36129900) else (q == 36155287))))) else (if q < 36365701 then (if q < 36316581 then (if q < 36206887 then (q == 36198188) else (if q < 36248883 then (q == 36206887) else (q == 36248883))) else (if q < 36341850 then (q == 36316581) else (if q < 36360352 then (q == 36341850) else (q == 36360352)))) else (if q < 36661415 then (if q < 36460431 then (q == 36365701) else (if q < 36648974 then (q == 36460431) else (q == 36648974))) else (if q < 36749357 then (q == 36661415) else (if q < 36765792 then (q == 36749357) else (q == 36765792)))))))))) else (if q < 42969143 then (if q < 39712321 then (if q < 38122278 then (if q < 37338351 then (if q < 37064116 then (if q < 36902822 then (if q < 36845720 then (if q < 36801659 then (q == 36770849) else (q == 36801659)) else (if q < 36849315 then (q == 36845720) else (if q < 36877435 then (q == 36849315) else (q == 36877435)))) else (if q < 36974534 then (if q < 36954422 then (q == 36902822) else (if q < 36958749 then (q == 36954422) else (q == 36958749))) else (if q < 36989559 then (q == 36974534) else (if q < 36999185 then (q == 36989559) else (q == 36999185))))) else (if q < 37210576 then (if q < 37182456 then (if q < 37091352 then (q == 37064116) else (if q < 37107887 then (q == 37091352) else (q == 37107887))) else (if q < 37184886 then (q == 37182456) else (if q < 37207966 then (q == 37184886) else (q == 37207966)))) else (if q < 37294099 then (if q < 37252016 then (q == 37210576) else (if q < 37291890 then (q == 37252016) else (q == 37291890))) else (if q < 37322700 then (q == 37294099) else (if q < 37336129 then (q == 37322700) else (q == 37336129)))))) else (if q < 37722069 then (if q < 37489594 then (if q < 37410917 then (if q < 37403533 then (q == 37338351) else (q == 37403533)) else (if q < 37434343 then (q == 37410917) else (if q < 37464207 then (q == 37434343) else (q == 37464207)))) else (if q < 37585157 then (if q < 37520351 then (q == 37489594) else (if q < 37551161 then (q == 37520351) else (q == 37551161))) else (if q < 37610426 then (q == 37585157) else (if q < 37696800 then (q == 37610426) else (q == 37696800))))) else (if q < 37971137 then (if q < 37861703 then (if q < 37813618 then (q == 37722069) else (if q < 37838887 then (q == 37813618) else (q == 37838887))) else (if q < 37929991 then (q == 37861703) else (if q < 37968813 then (q == 37929991) else (q == 37968813)))) else (if q < 38070235 then (if q < 38001947 then (q == 37971137) else (if q < 38039425 then (q == 38001947) else (q == 38039425))) else (if q < 38085631 then (q == 38070235) else (if q < 38096891 then (q == 38085631) else (q == 38096891))))))) else (if q < 38833166 then (if q < 38332692 then (if q < 38239096 then (if q < 38194844 then (if q < 38192234 then (q == 38122278) else (q == 38192234)) else (if q < 38197274 then (q == 38194844) else (if q < 38213709 then (q == 38197274) else (q == 38213709)))) else (if q < 38301668 then (if q < 38264404 then (q == 38239096) else (if q < 38297232 then (q == 38264404) else (q == 38297232))) else (if q < 38304278 then (q == 38301668) else (if q < 38332478 then (q == 38304278) else (q == 38332478))))) else (if q < 38597545 then (if q < 38406666 then (if q < 38335088 then (q == 38332692) else (if q < 38350739 then (q == 38335088) else (q == 38350739))) else (if q < 38437476 then (q == 38406666) else (if q < 38594935 then (q == 38437476) else (q == 38594935)))) else (if q < 38716348 then (if q < 38622814 then (q == 38597545) else (if q < 38699933 then (q == 38622814) else (q == 38699933))) else (if q < 38732783 then (q == 38716348) else (if q < 38784046 then (q == 38732783) else (q == 38784046)))))) else (if q < 39185011 then (if q < 38986631 then (if q < 38937511 then (if q < 38844426 then (q == 38833166) else (if q < 38869813 then (q == 38844426) else (q == 38869813))) else (if q < 38942379 then (q == 38937511) else (if q < 38961244 then (q == 38942379) else (q == 38961244)))) else (if q < 39058343 then (if q < 39044767 then (q == 38986631) else (if q < 39051813 then (q == 39044767) else (q == 39051813))) else (if q < 39082623 then (q == 39058343) else (if q < 39154201 then (q == 39082623) else (q == 39154201))))) else (if q < 39449864 then (if q < 39377908 then (if q < 39309620 then (q == 39185011) else (if q < 39345080 then (q == 39309620) else (q == 39345080))) else (if q < 39419054 then (q == 39377908) else (if q < 39447468 then (q == 39419054) else (q == 39447468)))) else (if q < 39531581 then (if q < 39487342 then (q == 39449864) else (if q < 39518152 then (q == 39487342) else (q == 39518152))) else (if q < 39640151 then (q == 39531581) else (if q < 39685046 then (q == 39640151) else (q == 39685046)))))))) else (if q < 41046628 then (if q < 40206087 then (if q < 39968938 then (if q < 39780609 then (if q < 39745171 then (if q < 39719481 then (q == 39712321) else (q == 39719481)) else (if q < 39749585 then (q == 39745171) else (if q < 39780395 then (q == 39749585) else (q == 39780395)))) else (if q < 39872946 then (if q < 39805878 then (q == 39780609) else (if q < 39828694 then (q == 39805878) else (q == 39828694))) else (if q < 39938128 then (q == 39872946) else (if q < 39945512 then (q == 39938128) else (q == 39945512))))) else (if q < 40070731 then (if q < 40054946 then (if q < 40042852 then (q == 39968938) else (if q < 40052622 then (q == 40042852) else (q == 40052622))) else (if q < 40057155 then (q == 40054946) else (if q < 40068121 then (q == 40057155) else (q == 40068121)))) else (if q < 40166589 then (if q < 40085756 then (q == 40070731) else (if q < 40164265 then (q == 40085756) else (q == 40164265))) else (if q < 40180700 then (q == 40166589) else (if q < 40197399 then (q == 40180700) else (q == 40197399)))))) else (if q < 40530540 then (if q < 40390296 then (if q < 40317730 then (if q < 40231395 then (q == 40206087) else (if q < 40281083 then (q == 40231395) else (q == 40281083))) else (if q < 40348213 then (q == 40317730) else (if q < 40387686 then (q == 40348213) else (q == 40387686)))) else (if q < 40497120 then (if q < 40434548 then (q == 40390296) else (if q < 40459856 then (q == 40434548) else (q == 40459856))) else (if q < 40499730 then (q == 40497120) else (if q < 40527930 then (q == 40499730) else (q == 40527930))))) else (if q < 40792997 then (if q < 40753361 then (if q < 40643927 then (q == 40530540) else (if q < 40731869 then (q == 40643927) else (q == 40731869))) else (if q < 40784171 then (q == 40753361) else (if q < 40790387 then (q == 40784171) else (q == 40790387)))) else (if q < 40885334 then (if q < 40800157 then (q == 40792997) else (if q < 40818266 then (q == 40800157) else (q == 40818266))) else (if q < 40928235 then (q == 40885334) else (if q < 40953622 then (q == 40928235) else (q == 40953622))))))) else (if q < 42021937 then (if q < 41393429 then (if q < 41193088 then (if q < 41065010 then (if q < 41062400 then (q == 41046628) else (q == 41062400)) else (if q < 41167398 then (q == 41065010) else (if q < 41190478 then (q == 41167398) else (q == 41190478)))) else (if q < 41276611 then (if q < 41215865 then (q == 41193088) else (if q < 41218475 then (q == 41215865) else (q == 41218475))) else (if q < 41320863 then (q == 41276611) else (if q < 41386045 then (q == 41320863) else (q == 41386045))))) else (if q < 41812545 then (if q < 41533673 then (if q < 41416855 then (q == 41393429) else (if q < 41502863 then (q == 41416855) else (q == 41502863))) else (if q < 41679312 then (q == 41533673) else (if q < 41796130 then (q == 41679312) else (q == 41796130)))) else (if q < 41914933 then (if q < 41830047 then (q == 41812545) else (if q < 41912503 then (q == 41830047) else (q == 41912503))) else (if q < 41940623 then (q == 41914933) else (if q < 41966010 then (q == 41940623) else (q == 41966010)))))) else (if q < 42333251 then (if q < 42164390 then (if q < 42068398 then (if q < 42024146 then (q == 42021937) else (if q < 42052747 then (q == 42024146) else (q == 42052747))) else (if q < 42133580 then (q == 42068398) else (if q < 42140964 then (q == 42133580) else (q == 42140964)))) else (if q < 42250398 then (if q < 42179786 then (q == 42164390) else (if q < 42248074 then (q == 42179786) else (q == 42248074))) else (if q < 42281208 then (q == 42250398) else (if q < 42315204 then (q == 42281208) else (q == 42315204))))) else (if q < 42698860 then (if q < 42510317 then (if q < 42401539 then (q == 42333251) else (if q < 42426847 then (q == 42401539) else (q == 42426847))) else (if q < 42543665 then (q == 42510317) else (if q < 42663782 then (q == 42543665) else (q == 42663782)))) else (if q < 42924891 then (if q < 42815678 then (q == 42698860) else (if q < 42852325 then (q == 42815678) else (q == 42852325))) else (if q < 42927321 then (q == 42924891) else (if q < 42952404 then (q == 42927321) else (q == 42952404))))))))) else (if q < 49228321 then (if q < 45260587 then (if q < 44300242 then (if q < 43469854 then (if q < 43260462 then (if q < 43065135 then (if q < 43034325 then (q == 42969143) else (q == 43034325)) else (if q < 43080786 then (q == 43065135) else (if q < 43257852 then (q == 43080786) else (q == 43257852)))) else (if q < 43360420 then (if q < 43277964 then (q == 43260462) else (if q < 43327592 then (q == 43277964) else (q == 43327592))) else (if q < 43411317 then (q == 43360420) else (if q < 43413927 then (q == 43411317) else (q == 43413927))))) else (if q < 44025499 then (if q < 43667558 then (if q < 43500664 then (q == 43469854) else (if q < 43514093 then (q == 43500664) else (q == 43514093))) else (if q < 43763121 then (q == 43667558) else (if q < 43913856 then (q == 43763121) else (q == 43913856)))) else (if q < 44217389 then (if q < 44107955 then (q == 44025499) else (if q < 44146777 then (q == 44107955) else (q == 44146777))) else (if q < 44248199 then (q == 44217389) else (if q < 44263595 then (q == 44248199) else (q == 44263595)))))) else (if q < 44775509 then (if q < 44479632 then (if q < 44372808 then (if q < 44370198 then (q == 44300242) else (q == 44370198)) else (if q < 44400321 then (q == 44372808) else (if q < 44417060 then (q == 44400321) else (q == 44417060)))) else (if q < 44510656 then (if q < 44482242 then (q == 44479632) else (if q < 44510442 then (q == 44482242) else (q == 44510442))) else (if q < 44513052 then (q == 44510656) else (if q < 44772899 then (q == 44513052) else (q == 44772899))))) else (if q < 45036213 then (if q < 44926244 then (if q < 44782669 then (q == 44775509) else (if q < 44894312 then (q == 44782669) else (q == 44894312))) else (if q < 44936134 then (q == 44926244) else (if q < 45011130 then (q == 44936134) else (q == 45011130)))) else (if q < 45147856 then (if q < 45047777 then (q == 45036213) else (if q < 45120343 then (q == 45047777) else (q == 45120343))) else (if q < 45164595 then (q == 45147856) else (if q < 45229777 then (q == 45164595) else (q == 45229777))))))) else (if q < 47396439 then (if q < 46374161 then (if q < 46048601 then (if q < 45523044 then (if q < 45361773 then (q == 45260587) else (q == 45361773)) else (if q < 45795057 then (q == 45523044) else (if q < 45948522 then (q == 45795057) else (q == 45948522)))) else (if q < 46230586 then (if q < 46109308 then (q == 46048601) else (if q < 46132124 then (q == 46109308) else (q == 46132124))) else (if q < 46241558 then (q == 46230586) else (if q < 46272368 then (q == 46241558) else (q == 46272368))))) else (if q < 47121696 then (if q < 46534825 then (if q < 46384051 then (q == 46374161) else (if q < 46484130 then (q == 46384051) else (q == 46484130))) else (if q < 46893235 then (q == 46534825) else (if q < 46978121 then (q == 46893235) else (q == 46978121)))) else (if q < 47240364 then (if q < 47131586 then (q == 47121696) else (if q < 47231665 then (q == 47131586) else (q == 47231665))) else (if q < 47242974 then (q == 47240364) else (if q < 47393829 then (q == 47242974) else (q == 47393829)))))) else (if q < 48325367 then (if q < 47990509 then (if q < 47689475 then (if q < 47496518 then (q == 47396439) else (if q < 47580041 then (q == 47496518) else (q == 47580041))) else (if q < 47720285 then (q == 47689475) else (if q < 47982742 then (q == 47720285) else (q == 47982742)))) else (if q < 48143974 then (if q < 48008011 then (q == 47990509) else (if q < 48015592 then (q == 48008011) else (q == 48015592))) else (if q < 48215933 then (q == 48143974) else (if q < 48244053 then (q == 48215933) else (q == 48244053))))) else (if q < 48618634 then (if q < 48356177 then (if q < 48327576 then (q == 48325367) else (if q < 48341152 then (q == 48327576) else (q == 48341152))) else (if q < 48437010 then (q == 48356177) else (if q < 48467820 then (q == 48437010) else (q == 48467820)))) else (if q < 49088687 then (if q < 48730277 then (q == 48618634) else (if q < 49002290 then (q == 48730277) else (q == 49002290))) else (if q < 49130368 then (q == 49088687) else (if q < 49155755 then (q == 49130368) else (q == 49155755)))))))) else (if q < 53045930 then (if q < 51195312 then (if q < 50411385 then (if q < 49663850 then (if q < 49368565 then (if q < 49337755 then (q == 49228321) else (q == 49337755)) else (if q < 49463509 then (q == 49368565) else (if q < 49631022 then (q == 49463509) else (q == 49631022)))) else (if q < 50066551 then (if q < 49773284 then (q == 49663850) else (if q < 49804094 then (q == 49773284) else (q == 49804094))) else (if q < 50091820 then (q == 50066551) else (if q < 50211044 then (q == 50091820) else (q == 50211044))))) else (if q < 50785672 then (if q < 50551629 then (if q < 50450207 then (q == 50411385) else (if q < 50520819 then (q == 50450207) else (q == 50520819))) else (if q < 50603672 then (q == 50551629) else (if q < 50676238 then (q == 50603672) else (q == 50676238)))) else (if q < 51078939 then (if q < 50814086 then (q == 50785672) else (if q < 50816482 then (q == 50814086) else (q == 50816482))) else (if q < 51086099 then (q == 51078939) else (if q < 51104208 then (q == 51086099) else (q == 51104208)))))) else (if q < 52098487 then (if q < 51351207 then (if q < 51239564 then (if q < 51197742 then (q == 51195312) else (if q < 51214177 then (q == 51197742) else (q == 51214177))) else (if q < 51304746 then (q == 51239564) else (if q < 51335556 then (q == 51304746) else (q == 51335556)))) else (if q < 51564017 then (if q < 51423773 then (q == 51351207) else (if q < 51533207 then (q == 51423773) else (q == 51533207))) else (if q < 51598013 then (q == 51564017) else (if q < 51826474 then (q == 51598013) else (q == 51826474))))) else (if q < 52534016 then (if q < 52310088 then (if q < 52226565 then (q == 52098487) else (if q < 52251952 then (q == 52226565) else (q == 52251952))) else (if q < 52419522 then (q == 52310088) else (if q < 52450332 then (q == 52419522) else (q == 52450332)))) else (if q < 52712789 then (if q < 52643229 then (q == 52534016) else (if q < 52687481 then (q == 52643229) else (q == 52687481))) else (if q < 52752663 then (q == 52712789) else (if q < 52783473 then (q == 52752663) else (q == 52783473))))))) else (if q < 55515719 then (if q < 54193556 then (if q < 53500198 then (if q < 53281551 then (if q < 53071199 then (q == 53045930) else (q == 53071199)) else (if q < 53390764 then (q == 53281551) else (if q < 53435016 then (q == 53390764) else (q == 53435016)))) else (if q < 53699869 then (if q < 53531008 then (q == 53500198) else (if q < 53546404 then (q == 53531008) else (q == 53546404))) else (if q < 53793465 then (q == 53699869) else (if q < 54065478 then (q == 53793465) else (q == 54065478))))) else (if q < 54534141 then (if q < 54393897 then (if q < 54218943 then (q == 54193556) else (if q < 54293939 then (q == 54218943) else (q == 54293939))) else (if q < 54447404 then (q == 54393897) else (if q < 54503331 then (q == 54447404) else (q == 54503331)))) else (if q < 55333719 then (if q < 54796598 then (q == 54534141) else (if q < 55180254 then (q == 54796598) else (q == 55180254))) else (if q < 55406285 then (q == 55333719) else (if q < 55513395 then (q == 55406285) else (q == 55513395)))))) else (if q < 58276451 then (if q < 57264063 then (if q < 55808986 then (if q < 55546529 then (q == 55515719) else (if q < 55666860 then (q == 55546529) else (q == 55666860))) else (if q < 56260930 then (q == 55808986) else (if q < 56414395 then (q == 56260930) else (q == 56414395)))) else (if q < 57482710 then (if q < 57373276 then (q == 57264063) else (if q < 57417528 then (q == 57373276) else (q == 57417528))) else (if q < 57513520 then (q == 57482710) else (if q < 57775977 then (q == 57513520) else (q == 57775977))))) else (if q < 63676706 then (if q < 60243442 then (if q < 58429916 then (q == 58276451) else (if q < 59374629 then (q == 58429916) else (q == 59374629))) else (if q < 60396907 then (q == 60243442) else (if q < 60496986 then (q == 60396907) else (q == 60496986)))) else (if q < 64079407 then (if q < 63786140 then (q == 63676706) else (if q < 63816950 then (q == 63786140) else (q == 63816950))) else (if q < 66546872 then (q == 64079407) else (if q < 66700337 then (q == 66546872) else (q == 66700337)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 244996695 27488478 hit4) (upCost.drop 0) 4 57262508 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 24) 3 66700337 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 24) 2 44906449 21793888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 23) 3 66700337 0 = false := by
  change scan (hit4) (21793888 :: downCost.drop 24) 3 66700337 0 = false
  exact scan_reassemble (hit4) 21793888 (downCost.drop 24) 3 66700337 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 23) 2 45311021 21389316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 22) 3 66700337 0 = false := by
  change scan (hit4) (21389316 :: downCost.drop 23) 3 66700337 0 = false
  exact scan_reassemble (hit4) 21389316 (downCost.drop 23) 3 66700337 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 22) 2 45454168 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 21) 3 66700337 0 = false := by
  change scan (hit4) (21246169 :: downCost.drop 22) 3 66700337 0 = false
  exact scan_reassemble (hit4) 21246169 (downCost.drop 22) 3 66700337 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 21) 2 45694899 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 20) 3 66700337 0 = false := by
  change scan (hit4) (21005438 :: downCost.drop 21) 3 66700337 0 = false
  exact scan_reassemble (hit4) 21005438 (downCost.drop 21) 3 66700337 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 20) 2 45782506 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 19) 3 66700337 0 = false := by
  change scan (hit4) (20917831 :: downCost.drop 20) 3 66700337 0 = false
  exact scan_reassemble (hit4) 20917831 (downCost.drop 20) 3 66700337 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 19) 2 46280770 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 18) 3 66700337 0 = false := by
  change scan (hit4) (20419567 :: downCost.drop 19) 3 66700337 0 = false
  exact scan_reassemble (hit4) 20419567 (downCost.drop 19) 3 66700337 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 18) 2 46393275 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 17) 3 66700337 0 = false := by
  change scan (hit4) (20307062 :: downCost.drop 18) 3 66700337 0 = false
  exact scan_reassemble (hit4) 20307062 (downCost.drop 18) 3 66700337 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 17) 2 46758640 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 16) 3 66700337 0 = false := by
  change scan (hit4) (19941697 :: downCost.drop 17) 3 66700337 0 = false
  exact scan_reassemble (hit4) 19941697 (downCost.drop 17) 3 66700337 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 16) 2 47168384 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 15) 3 66700337 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 16) 3 66700337 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 16) 3 66700337 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 16) 2 47467903 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 16) 1 27935950 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 15) 2 47467903 19232434 = false := by
  change scan (hit4) (19531953 :: downCost.drop 16) 2 47467903 19232434 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 16) 2 47467903 19232434
    (by decide) (by decide) down4Chunk19 down4Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 14) 3 66700337 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 15) 3 66700337 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 15) 3 66700337 0
    (by decide) (by decide) down4Chunk18 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 16) 2 47959356 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 16) 1 28427403 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 15) 2 47959356 18740981 = false := by
  change scan (hit4) (19531953 :: downCost.drop 16) 2 47959356 18740981 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 16) 2 47959356 18740981
    (by decide) (by decide) down4Chunk23 down4Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 15) 1 28726922 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 14) 2 47959356 18740981 = false := by
  change scan (hit4) (19232434 :: downCost.drop 15) 2 47959356 18740981 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 15) 2 47959356 18740981
    (by decide) (by decide) down4Chunk25 down4Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 13) 3 66700337 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 14) 3 66700337 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 14) 3 66700337 0
    (by decide) (by decide) down4Chunk22 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 16) 2 48504692 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 16) 1 28972739 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 15) 2 48504692 18195645 = false := by
  change scan (hit4) (19531953 :: downCost.drop 16) 2 48504692 18195645 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 16) 2 48504692 18195645
    (by decide) (by decide) down4Chunk29 down4Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 15) 1 29272258 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 14) 2 48504692 18195645 = false := by
  change scan (hit4) (19232434 :: downCost.drop 15) 2 48504692 18195645 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 15) 2 48504692 18195645
    (by decide) (by decide) down4Chunk31 down4Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 14) 1 29763711 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 13) 2 48504692 18195645 = false := by
  change scan (hit4) (18740981 :: downCost.drop 14) 2 48504692 18195645 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 14) 2 48504692 18195645
    (by decide) (by decide) down4Chunk33 down4Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 12) 3 66700337 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 13) 3 66700337 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 13) 3 66700337 0
    (by decide) (by decide) down4Chunk28 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 16) 2 48699098 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 16) 1 29167145 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 15) 2 48699098 18001239 = false := by
  change scan (hit4) (19531953 :: downCost.drop 16) 2 48699098 18001239 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 16) 2 48699098 18001239
    (by decide) (by decide) down4Chunk37 down4Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 15) 1 29466664 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 14) 2 48699098 18001239 = false := by
  change scan (hit4) (19232434 :: downCost.drop 15) 2 48699098 18001239 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 15) 2 48699098 18001239
    (by decide) (by decide) down4Chunk39 down4Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 14) 1 29958117 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 13) 2 48699098 18001239 = false := by
  change scan (hit4) (18740981 :: downCost.drop 14) 2 48699098 18001239 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 14) 2 48699098 18001239
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 13) 1 30503453 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 12) 2 48699098 18001239 = false := by
  change scan (hit4) (18195645 :: downCost.drop 13) 2 48699098 18001239 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 13) 2 48699098 18001239
    (by decide) (by decide) down4Chunk43 down4Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 11) 3 66700337 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 12) 3 66700337 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 12) 3 66700337 0
    (by decide) (by decide) down4Chunk36 down4Chunk45

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 16) 2 49772349 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 16) 1 30240396 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 15) 2 49772349 16927988 = false := by
  change scan (hit4) (19531953 :: downCost.drop 16) 2 49772349 16927988 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 16) 2 49772349 16927988
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 15) 1 30539915 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 14) 2 49772349 16927988 = false := by
  change scan (hit4) (19232434 :: downCost.drop 15) 2 49772349 16927988 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 15) 2 49772349 16927988
    (by decide) (by decide) down4Chunk49 down4Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 14) 1 31031368 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 13) 2 49772349 16927988 = false := by
  change scan (hit4) (18740981 :: downCost.drop 14) 2 49772349 16927988 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 14) 2 49772349 16927988
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 13) 1 31576704 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 12) 2 49772349 16927988 = false := by
  change scan (hit4) (18195645 :: downCost.drop 13) 2 49772349 16927988 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 13) 2 49772349 16927988
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 12) 1 31771110 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 11) 2 49772349 16927988 = false := by
  change scan (hit4) (18001239 :: downCost.drop 12) 2 49772349 16927988 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 12) 2 49772349 16927988
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 10) 3 66700337 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 11) 3 66700337 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 11) 3 66700337 0
    (by decide) (by decide) down4Chunk46 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 16) 2 50008285 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 16) 1 30476332 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 15) 2 50008285 16692052 = false := by
  change scan (hit4) (19531953 :: downCost.drop 16) 2 50008285 16692052 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 16) 2 50008285 16692052
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 15) 1 30775851 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 14) 2 50008285 16692052 = false := by
  change scan (hit4) (19232434 :: downCost.drop 15) 2 50008285 16692052 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 15) 2 50008285 16692052
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 14) 1 31267304 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 13) 2 50008285 16692052 = false := by
  change scan (hit4) (18740981 :: downCost.drop 14) 2 50008285 16692052 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 14) 2 50008285 16692052
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 13) 1 31812640 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 12) 2 50008285 16692052 = false := by
  change scan (hit4) (18195645 :: downCost.drop 13) 2 50008285 16692052 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 13) 2 50008285 16692052
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 12) 1 32007046 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 11) 2 50008285 16692052 = false := by
  change scan (hit4) (18001239 :: downCost.drop 12) 2 50008285 16692052 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 12) 2 50008285 16692052
    (by decide) (by decide) down4Chunk67 down4Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 11) 1 33080297 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 10) 2 50008285 16692052 = false := by
  change scan (hit4) (16927988 :: downCost.drop 11) 2 50008285 16692052 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 11) 2 50008285 16692052
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 9) 3 66700337 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 10) 3 66700337 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 10) 3 66700337 0
    (by decide) (by decide) down4Chunk58 down4Chunk71

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 16) 2 50502662 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 16) 1 30970709 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 15) 2 50502662 16197675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 16) 2 50502662 16197675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 16) 2 50502662 16197675
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 15) 1 31270228 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 14) 2 50502662 16197675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 15) 2 50502662 16197675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 15) 2 50502662 16197675
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 14) 1 31761681 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 13) 2 50502662 16197675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 14) 2 50502662 16197675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 14) 2 50502662 16197675
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 13) 1 32307017 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 12) 2 50502662 16197675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 13) 2 50502662 16197675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 13) 2 50502662 16197675
    (by decide) (by decide) down4Chunk79 down4Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 12) 1 32501423 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 11) 2 50502662 16197675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 12) 2 50502662 16197675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 12) 2 50502662 16197675
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 11) 1 33574674 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 10) 2 50502662 16197675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 11) 2 50502662 16197675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 11) 2 50502662 16197675
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 10) 1 33810610 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 9) 2 50502662 16197675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 10) 2 50502662 16197675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 10) 2 50502662 16197675
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 8) 3 66700337 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 9) 3 66700337 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 9) 3 66700337 0
    (by decide) (by decide) down4Chunk72 down4Chunk87

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 16) 2 50761415 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 16) 1 31229462 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 15) 2 50761415 15938922 = false := by
  change scan (hit4) (19531953 :: downCost.drop 16) 2 50761415 15938922 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 16) 2 50761415 15938922
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 15) 1 31528981 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 14) 2 50761415 15938922 = false := by
  change scan (hit4) (19232434 :: downCost.drop 15) 2 50761415 15938922 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 15) 2 50761415 15938922
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 14) 1 32020434 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 13) 2 50761415 15938922 = false := by
  change scan (hit4) (18740981 :: downCost.drop 14) 2 50761415 15938922 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 14) 2 50761415 15938922
    (by decide) (by decide) down4Chunk93 down4Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 13) 1 32565770 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 12) 2 50761415 15938922 = false := by
  change scan (hit4) (18195645 :: downCost.drop 13) 2 50761415 15938922 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 13) 2 50761415 15938922
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 12) 1 32760176 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 11) 2 50761415 15938922 = false := by
  change scan (hit4) (18001239 :: downCost.drop 12) 2 50761415 15938922 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 12) 2 50761415 15938922
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 11) 1 33833427 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 10) 2 50761415 15938922 = false := by
  change scan (hit4) (16927988 :: downCost.drop 11) 2 50761415 15938922 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 11) 2 50761415 15938922
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 10) 1 34069363 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 9) 2 50761415 15938922 = false := by
  change scan (hit4) (16692052 :: downCost.drop 10) 2 50761415 15938922 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 10) 2 50761415 15938922
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 9) 1 34563740 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 8) 2 50761415 15938922 = false := by
  change scan (hit4) (16197675 :: downCost.drop 9) 2 50761415 15938922 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 9) 2 50761415 15938922
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 7) 3 66700337 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 8) 3 66700337 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 8) 3 66700337 0
    (by decide) (by decide) down4Chunk88 down4Chunk105

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 16) 2 52485916 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 16) 1 32953963 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 15) 2 52485916 14214421 = false := by
  change scan (hit4) (19531953 :: downCost.drop 16) 2 52485916 14214421 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 16) 2 52485916 14214421
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 15) 1 33253482 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 14) 2 52485916 14214421 = false := by
  change scan (hit4) (19232434 :: downCost.drop 15) 2 52485916 14214421 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 15) 2 52485916 14214421
    (by decide) (by decide) down4Chunk109 down4Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 14) 1 33744935 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 13) 2 52485916 14214421 = false := by
  change scan (hit4) (18740981 :: downCost.drop 14) 2 52485916 14214421 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 14) 2 52485916 14214421
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 13) 1 34290271 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 12) 2 52485916 14214421 = false := by
  change scan (hit4) (18195645 :: downCost.drop 13) 2 52485916 14214421 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 13) 2 52485916 14214421
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 12) 1 34484677 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 11) 2 52485916 14214421 = false := by
  change scan (hit4) (18001239 :: downCost.drop 12) 2 52485916 14214421 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 12) 2 52485916 14214421
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 11) 1 35557928 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 10) 2 52485916 14214421 = false := by
  change scan (hit4) (16927988 :: downCost.drop 11) 2 52485916 14214421 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 11) 2 52485916 14214421
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 10) 1 35793864 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 9) 2 52485916 14214421 = false := by
  change scan (hit4) (16692052 :: downCost.drop 10) 2 52485916 14214421 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 10) 2 52485916 14214421
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan (hit4) (downCost.drop 9) 1 36288241 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan (hit4) (downCost.drop 8) 2 52485916 14214421 = false := by
  change scan (hit4) (16197675 :: downCost.drop 9) 2 52485916 14214421 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 9) 2 52485916 14214421
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan (hit4) (downCost.drop 8) 1 36546994 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan (hit4) (downCost.drop 7) 2 52485916 14214421 = false := by
  change scan (hit4) (15938922 :: downCost.drop 8) 2 52485916 14214421 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 8) 2 52485916 14214421
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan (hit4) (downCost.drop 6) 3 66700337 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 7) 3 66700337 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 7) 3 66700337 0
    (by decide) (by decide) down4Chunk106 down4Chunk125

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan (hit4) (downCost.drop 16) 2 54531141 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk128 : scan (hit4) (downCost.drop 16) 1 34999188 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk129 : scan (hit4) (downCost.drop 15) 2 54531141 12169196 = false := by
  change scan (hit4) (19531953 :: downCost.drop 16) 2 54531141 12169196 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 16) 2 54531141 12169196
    (by decide) (by decide) down4Chunk127 down4Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk130 : scan (hit4) (downCost.drop 15) 1 35298707 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk131 : scan (hit4) (downCost.drop 14) 2 54531141 12169196 = false := by
  change scan (hit4) (19232434 :: downCost.drop 15) 2 54531141 12169196 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 15) 2 54531141 12169196
    (by decide) (by decide) down4Chunk129 down4Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk132 : scan (hit4) (downCost.drop 14) 1 35790160 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk133 : scan (hit4) (downCost.drop 13) 2 54531141 12169196 = false := by
  change scan (hit4) (18740981 :: downCost.drop 14) 2 54531141 12169196 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 14) 2 54531141 12169196
    (by decide) (by decide) down4Chunk131 down4Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk134 : scan (hit4) (downCost.drop 13) 1 36335496 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk135 : scan (hit4) (downCost.drop 12) 2 54531141 12169196 = false := by
  change scan (hit4) (18195645 :: downCost.drop 13) 2 54531141 12169196 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 13) 2 54531141 12169196
    (by decide) (by decide) down4Chunk133 down4Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk136 : scan (hit4) (downCost.drop 12) 1 36529902 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk137 : scan (hit4) (downCost.drop 11) 2 54531141 12169196 = false := by
  change scan (hit4) (18001239 :: downCost.drop 12) 2 54531141 12169196 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 12) 2 54531141 12169196
    (by decide) (by decide) down4Chunk135 down4Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk138 : scan (hit4) (downCost.drop 11) 1 37603153 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk139 : scan (hit4) (downCost.drop 10) 2 54531141 12169196 = false := by
  change scan (hit4) (16927988 :: downCost.drop 11) 2 54531141 12169196 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 11) 2 54531141 12169196
    (by decide) (by decide) down4Chunk137 down4Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk140 : scan (hit4) (downCost.drop 10) 1 37839089 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk141 : scan (hit4) (downCost.drop 9) 2 54531141 12169196 = false := by
  change scan (hit4) (16692052 :: downCost.drop 10) 2 54531141 12169196 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 10) 2 54531141 12169196
    (by decide) (by decide) down4Chunk139 down4Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk142 : scan (hit4) (downCost.drop 9) 1 38333466 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk143 : scan (hit4) (downCost.drop 8) 2 54531141 12169196 = false := by
  change scan (hit4) (16197675 :: downCost.drop 9) 2 54531141 12169196 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 9) 2 54531141 12169196
    (by decide) (by decide) down4Chunk141 down4Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk144 : scan (hit4) (downCost.drop 8) 1 38592219 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk145 : scan (hit4) (downCost.drop 7) 2 54531141 12169196 = false := by
  change scan (hit4) (15938922 :: downCost.drop 8) 2 54531141 12169196 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 8) 2 54531141 12169196
    (by decide) (by decide) down4Chunk143 down4Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk146 : scan (hit4) (downCost.drop 7) 1 40316720 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk147 : scan (hit4) (downCost.drop 6) 2 54531141 12169196 = false := by
  change scan (hit4) (14214421 :: downCost.drop 7) 2 54531141 12169196 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 7) 2 54531141 12169196
    (by decide) (by decide) down4Chunk145 down4Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk148 : scan (hit4) (downCost.drop 5) 3 66700337 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 6) 3 66700337 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 6) 3 66700337 0
    (by decide) (by decide) down4Chunk126 down4Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk149 : scan (hit4) (downCost.drop 16) 2 55290576 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk150 : scan (hit4) (downCost.drop 16) 1 35758623 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk151 : scan (hit4) (downCost.drop 15) 2 55290576 11409761 = false := by
  change scan (hit4) (19531953 :: downCost.drop 16) 2 55290576 11409761 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 16) 2 55290576 11409761
    (by decide) (by decide) down4Chunk149 down4Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk152 : scan (hit4) (downCost.drop 15) 1 36058142 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk153 : scan (hit4) (downCost.drop 14) 2 55290576 11409761 = false := by
  change scan (hit4) (19232434 :: downCost.drop 15) 2 55290576 11409761 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 15) 2 55290576 11409761
    (by decide) (by decide) down4Chunk151 down4Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk154 : scan (hit4) (downCost.drop 14) 1 36549595 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk155 : scan (hit4) (downCost.drop 13) 2 55290576 11409761 = false := by
  change scan (hit4) (18740981 :: downCost.drop 14) 2 55290576 11409761 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 14) 2 55290576 11409761
    (by decide) (by decide) down4Chunk153 down4Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk156 : scan (hit4) (downCost.drop 13) 1 37094931 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk157 : scan (hit4) (downCost.drop 12) 2 55290576 11409761 = false := by
  change scan (hit4) (18195645 :: downCost.drop 13) 2 55290576 11409761 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 13) 2 55290576 11409761
    (by decide) (by decide) down4Chunk155 down4Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk158 : scan (hit4) (downCost.drop 12) 1 37289337 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk159 : scan (hit4) (downCost.drop 11) 2 55290576 11409761 = false := by
  change scan (hit4) (18001239 :: downCost.drop 12) 2 55290576 11409761 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 12) 2 55290576 11409761
    (by decide) (by decide) down4Chunk157 down4Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk160 : scan (hit4) (downCost.drop 11) 1 38362588 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk161 : scan (hit4) (downCost.drop 10) 2 55290576 11409761 = false := by
  change scan (hit4) (16927988 :: downCost.drop 11) 2 55290576 11409761 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 11) 2 55290576 11409761
    (by decide) (by decide) down4Chunk159 down4Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk162 : scan (hit4) (downCost.drop 10) 1 38598524 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk163 : scan (hit4) (downCost.drop 9) 2 55290576 11409761 = false := by
  change scan (hit4) (16692052 :: downCost.drop 10) 2 55290576 11409761 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 10) 2 55290576 11409761
    (by decide) (by decide) down4Chunk161 down4Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk164 : scan (hit4) (downCost.drop 9) 1 39092901 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk165 : scan (hit4) (downCost.drop 8) 2 55290576 11409761 = false := by
  change scan (hit4) (16197675 :: downCost.drop 9) 2 55290576 11409761 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 9) 2 55290576 11409761
    (by decide) (by decide) down4Chunk163 down4Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk166 : scan (hit4) (downCost.drop 8) 1 39351654 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk167 : scan (hit4) (downCost.drop 7) 2 55290576 11409761 = false := by
  change scan (hit4) (15938922 :: downCost.drop 8) 2 55290576 11409761 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 8) 2 55290576 11409761
    (by decide) (by decide) down4Chunk165 down4Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk168 : scan (hit4) (downCost.drop 7) 1 41076155 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk169 : scan (hit4) (downCost.drop 6) 2 55290576 11409761 = false := by
  change scan (hit4) (14214421 :: downCost.drop 7) 2 55290576 11409761 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 7) 2 55290576 11409761
    (by decide) (by decide) down4Chunk167 down4Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk170 : scan (hit4) (downCost.drop 6) 1 43121380 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk171 : scan (hit4) (downCost.drop 5) 2 55290576 11409761 = false := by
  change scan (hit4) (12169196 :: downCost.drop 6) 2 55290576 11409761 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 6) 2 55290576 11409761
    (by decide) (by decide) down4Chunk169 down4Chunk170

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk172 : scan (hit4) (downCost.drop 4) 3 66700337 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 5) 3 66700337 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 5) 3 66700337 0
    (by decide) (by decide) down4Chunk148 down4Chunk171

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk173 : scan (hit4) (downCost.drop 16) 2 55685662 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk174 : scan (hit4) (downCost.drop 16) 1 36153709 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk175 : scan (hit4) (downCost.drop 15) 2 55685662 11014675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 16) 2 55685662 11014675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 16) 2 55685662 11014675
    (by decide) (by decide) down4Chunk173 down4Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk176 : scan (hit4) (downCost.drop 15) 1 36453228 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk177 : scan (hit4) (downCost.drop 14) 2 55685662 11014675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 15) 2 55685662 11014675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 15) 2 55685662 11014675
    (by decide) (by decide) down4Chunk175 down4Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk178 : scan (hit4) (downCost.drop 14) 1 36944681 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk179 : scan (hit4) (downCost.drop 13) 2 55685662 11014675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 14) 2 55685662 11014675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 14) 2 55685662 11014675
    (by decide) (by decide) down4Chunk177 down4Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk180 : scan (hit4) (downCost.drop 13) 1 37490017 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk181 : scan (hit4) (downCost.drop 12) 2 55685662 11014675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 13) 2 55685662 11014675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 13) 2 55685662 11014675
    (by decide) (by decide) down4Chunk179 down4Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk182 : scan (hit4) (downCost.drop 12) 1 37684423 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk183 : scan (hit4) (downCost.drop 11) 2 55685662 11014675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 12) 2 55685662 11014675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 12) 2 55685662 11014675
    (by decide) (by decide) down4Chunk181 down4Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk184 : scan (hit4) (downCost.drop 11) 1 38757674 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk185 : scan (hit4) (downCost.drop 10) 2 55685662 11014675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 11) 2 55685662 11014675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 11) 2 55685662 11014675
    (by decide) (by decide) down4Chunk183 down4Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk186 : scan (hit4) (downCost.drop 10) 1 38993610 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk187 : scan (hit4) (downCost.drop 9) 2 55685662 11014675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 10) 2 55685662 11014675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 10) 2 55685662 11014675
    (by decide) (by decide) down4Chunk185 down4Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk188 : scan (hit4) (downCost.drop 9) 1 39487987 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk189 : scan (hit4) (downCost.drop 8) 2 55685662 11014675 = false := by
  change scan (hit4) (16197675 :: downCost.drop 9) 2 55685662 11014675 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 9) 2 55685662 11014675
    (by decide) (by decide) down4Chunk187 down4Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk190 : scan (hit4) (downCost.drop 8) 1 39746740 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk191 : scan (hit4) (downCost.drop 7) 2 55685662 11014675 = false := by
  change scan (hit4) (15938922 :: downCost.drop 8) 2 55685662 11014675 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 8) 2 55685662 11014675
    (by decide) (by decide) down4Chunk189 down4Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk192 : scan (hit4) (downCost.drop 7) 1 41471241 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk193 : scan (hit4) (downCost.drop 6) 2 55685662 11014675 = false := by
  change scan (hit4) (14214421 :: downCost.drop 7) 2 55685662 11014675 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 7) 2 55685662 11014675
    (by decide) (by decide) down4Chunk191 down4Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk194 : scan (hit4) (downCost.drop 6) 1 43516466 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk195 : scan (hit4) (downCost.drop 5) 2 55685662 11014675 = false := by
  change scan (hit4) (12169196 :: downCost.drop 6) 2 55685662 11014675 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 6) 2 55685662 11014675
    (by decide) (by decide) down4Chunk193 down4Chunk194

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk196 : scan (hit4) (downCost.drop 5) 1 44275901 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk197 : scan (hit4) (downCost.drop 4) 2 55685662 11014675 = false := by
  change scan (hit4) (11409761 :: downCost.drop 5) 2 55685662 11014675 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 5) 2 55685662 11014675
    (by decide) (by decide) down4Chunk195 down4Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk198 : scan (hit4) (downCost.drop 3) 3 66700337 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 4) 3 66700337 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 4) 3 66700337 0
    (by decide) (by decide) down4Chunk172 down4Chunk197

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk199 : scan (hit4) (downCost.drop 16) 2 56507483 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk200 : scan (hit4) (downCost.drop 16) 1 36975530 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk201 : scan (hit4) (downCost.drop 15) 2 56507483 10192854 = false := by
  change scan (hit4) (19531953 :: downCost.drop 16) 2 56507483 10192854 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 16) 2 56507483 10192854
    (by decide) (by decide) down4Chunk199 down4Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk202 : scan (hit4) (downCost.drop 15) 1 37275049 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk203 : scan (hit4) (downCost.drop 14) 2 56507483 10192854 = false := by
  change scan (hit4) (19232434 :: downCost.drop 15) 2 56507483 10192854 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 15) 2 56507483 10192854
    (by decide) (by decide) down4Chunk201 down4Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk204 : scan (hit4) (downCost.drop 14) 1 37766502 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk205 : scan (hit4) (downCost.drop 13) 2 56507483 10192854 = false := by
  change scan (hit4) (18740981 :: downCost.drop 14) 2 56507483 10192854 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 14) 2 56507483 10192854
    (by decide) (by decide) down4Chunk203 down4Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk206 : scan (hit4) (downCost.drop 13) 1 38311838 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk207 : scan (hit4) (downCost.drop 12) 2 56507483 10192854 = false := by
  change scan (hit4) (18195645 :: downCost.drop 13) 2 56507483 10192854 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 13) 2 56507483 10192854
    (by decide) (by decide) down4Chunk205 down4Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk208 : scan (hit4) (downCost.drop 12) 1 38506244 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk209 : scan (hit4) (downCost.drop 11) 2 56507483 10192854 = false := by
  change scan (hit4) (18001239 :: downCost.drop 12) 2 56507483 10192854 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 12) 2 56507483 10192854
    (by decide) (by decide) down4Chunk207 down4Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk210 : scan (hit4) (downCost.drop 11) 1 39579495 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk211 : scan (hit4) (downCost.drop 10) 2 56507483 10192854 = false := by
  change scan (hit4) (16927988 :: downCost.drop 11) 2 56507483 10192854 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 11) 2 56507483 10192854
    (by decide) (by decide) down4Chunk209 down4Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk212 : scan (hit4) (downCost.drop 10) 1 39815431 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk213 : scan (hit4) (downCost.drop 9) 2 56507483 10192854 = false := by
  change scan (hit4) (16692052 :: downCost.drop 10) 2 56507483 10192854 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 10) 2 56507483 10192854
    (by decide) (by decide) down4Chunk211 down4Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk214 : scan (hit4) (downCost.drop 9) 1 40309808 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk215 : scan (hit4) (downCost.drop 8) 2 56507483 10192854 = false := by
  change scan (hit4) (16197675 :: downCost.drop 9) 2 56507483 10192854 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 9) 2 56507483 10192854
    (by decide) (by decide) down4Chunk213 down4Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk216 : scan (hit4) (downCost.drop 8) 1 40568561 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk217 : scan (hit4) (downCost.drop 7) 2 56507483 10192854 = false := by
  change scan (hit4) (15938922 :: downCost.drop 8) 2 56507483 10192854 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 8) 2 56507483 10192854
    (by decide) (by decide) down4Chunk215 down4Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk218 : scan (hit4) (downCost.drop 7) 1 42293062 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk219 : scan (hit4) (downCost.drop 6) 2 56507483 10192854 = false := by
  change scan (hit4) (14214421 :: downCost.drop 7) 2 56507483 10192854 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 7) 2 56507483 10192854
    (by decide) (by decide) down4Chunk217 down4Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk220 : scan (hit4) (downCost.drop 6) 1 44338287 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk221 : scan (hit4) (downCost.drop 5) 2 56507483 10192854 = false := by
  change scan (hit4) (12169196 :: downCost.drop 6) 2 56507483 10192854 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 6) 2 56507483 10192854
    (by decide) (by decide) down4Chunk219 down4Chunk220

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk222 : scan (hit4) (downCost.drop 5) 1 45097722 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk223 : scan (hit4) (downCost.drop 4) 2 56507483 10192854 = false := by
  change scan (hit4) (11409761 :: downCost.drop 5) 2 56507483 10192854 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 5) 2 56507483 10192854
    (by decide) (by decide) down4Chunk221 down4Chunk222

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk224 : scan (hit4) (downCost.drop 4) 1 45492808 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk225 : scan (hit4) (downCost.drop 3) 2 56507483 10192854 = false := by
  change scan (hit4) (11014675 :: downCost.drop 4) 2 56507483 10192854 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 4) 2 56507483 10192854
    (by decide) (by decide) down4Chunk223 down4Chunk224

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk226 : scan (hit4) (downCost.drop 2) 3 66700337 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 3) 3 66700337 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 3) 3 66700337 0
    (by decide) (by decide) down4Chunk198 down4Chunk225

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk227 : scan (hit4) (downCost.drop 16) 2 57822121 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk228 : scan (hit4) (downCost.drop 16) 1 38290168 28410169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk229 : scan (hit4) (downCost.drop 15) 2 57822121 8878216 = false := by
  change scan (hit4) (19531953 :: downCost.drop 16) 2 57822121 8878216 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 16) 2 57822121 8878216
    (by decide) (by decide) down4Chunk227 down4Chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk230 : scan (hit4) (downCost.drop 15) 1 38589687 28110650 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk231 : scan (hit4) (downCost.drop 14) 2 57822121 8878216 = false := by
  change scan (hit4) (19232434 :: downCost.drop 15) 2 57822121 8878216 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 15) 2 57822121 8878216
    (by decide) (by decide) down4Chunk229 down4Chunk230

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk232 : scan (hit4) (downCost.drop 14) 1 39081140 27619197 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk233 : scan (hit4) (downCost.drop 13) 2 57822121 8878216 = false := by
  change scan (hit4) (18740981 :: downCost.drop 14) 2 57822121 8878216 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 14) 2 57822121 8878216
    (by decide) (by decide) down4Chunk231 down4Chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk234 : scan (hit4) (downCost.drop 13) 1 39626476 27073861 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk235 : scan (hit4) (downCost.drop 12) 2 57822121 8878216 = false := by
  change scan (hit4) (18195645 :: downCost.drop 13) 2 57822121 8878216 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 13) 2 57822121 8878216
    (by decide) (by decide) down4Chunk233 down4Chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk236 : scan (hit4) (downCost.drop 12) 1 39820882 26879455 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk237 : scan (hit4) (downCost.drop 11) 2 57822121 8878216 = false := by
  change scan (hit4) (18001239 :: downCost.drop 12) 2 57822121 8878216 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 12) 2 57822121 8878216
    (by decide) (by decide) down4Chunk235 down4Chunk236

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk238 : scan (hit4) (downCost.drop 11) 1 40894133 25806204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk239 : scan (hit4) (downCost.drop 10) 2 57822121 8878216 = false := by
  change scan (hit4) (16927988 :: downCost.drop 11) 2 57822121 8878216 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 11) 2 57822121 8878216
    (by decide) (by decide) down4Chunk237 down4Chunk238

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk240 : scan (hit4) (downCost.drop 10) 1 41130069 25570268 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk241 : scan (hit4) (downCost.drop 9) 2 57822121 8878216 = false := by
  change scan (hit4) (16692052 :: downCost.drop 10) 2 57822121 8878216 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 10) 2 57822121 8878216
    (by decide) (by decide) down4Chunk239 down4Chunk240

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk242 : scan (hit4) (downCost.drop 9) 1 41624446 25075891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk243 : scan (hit4) (downCost.drop 8) 2 57822121 8878216 = false := by
  change scan (hit4) (16197675 :: downCost.drop 9) 2 57822121 8878216 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 9) 2 57822121 8878216
    (by decide) (by decide) down4Chunk241 down4Chunk242

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk244 : scan (hit4) (downCost.drop 8) 1 41883199 24817138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk245 : scan (hit4) (downCost.drop 7) 2 57822121 8878216 = false := by
  change scan (hit4) (15938922 :: downCost.drop 8) 2 57822121 8878216 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 8) 2 57822121 8878216
    (by decide) (by decide) down4Chunk243 down4Chunk244

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk246 : scan (hit4) (downCost.drop 7) 1 43607700 23092637 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk247 : scan (hit4) (downCost.drop 6) 2 57822121 8878216 = false := by
  change scan (hit4) (14214421 :: downCost.drop 7) 2 57822121 8878216 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 7) 2 57822121 8878216
    (by decide) (by decide) down4Chunk245 down4Chunk246

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk248 : scan (hit4) (downCost.drop 6) 1 45652925 21047412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk249 : scan (hit4) (downCost.drop 5) 2 57822121 8878216 = false := by
  change scan (hit4) (12169196 :: downCost.drop 6) 2 57822121 8878216 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 6) 2 57822121 8878216
    (by decide) (by decide) down4Chunk247 down4Chunk248

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk250 : scan (hit4) (downCost.drop 5) 1 46412360 20287977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk251 : scan (hit4) (downCost.drop 4) 2 57822121 8878216 = false := by
  change scan (hit4) (11409761 :: downCost.drop 5) 2 57822121 8878216 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 5) 2 57822121 8878216
    (by decide) (by decide) down4Chunk249 down4Chunk250

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk252 : scan (hit4) (downCost.drop 4) 1 46807446 19892891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk253 : scan (hit4) (downCost.drop 3) 2 57822121 8878216 = false := by
  change scan (hit4) (11014675 :: downCost.drop 4) 2 57822121 8878216 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 4) 2 57822121 8878216
    (by decide) (by decide) down4Chunk251 down4Chunk252

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk254 : scan (hit4) (downCost.drop 3) 1 47629267 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk255 : scan (hit4) (downCost.drop 2) 2 57822121 8878216 = false := by
  change scan (hit4) (10192854 :: downCost.drop 3) 2 57822121 8878216 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 3) 2 57822121 8878216
    (by decide) (by decide) down4Chunk253 down4Chunk254

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk256 : scan (hit4) (downCost.drop 1) 3 66700337 0 = false := by
  change scan (hit4) (8878216 :: downCost.drop 2) 3 66700337 0 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 2) 3 66700337 0
    (by decide) (by decide) down4Chunk226 down4Chunk255

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk257 : scan (hit4) (downCost.drop 16) 2 58282929 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk258 : scan (hit4) (downCost.drop 16) 1 38750976 27949361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk259 : scan (hit4) (downCost.drop 15) 2 58282929 8417408 = false := by
  change scan (hit4) (19531953 :: downCost.drop 16) 2 58282929 8417408 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 16) 2 58282929 8417408
    (by decide) (by decide) down4Chunk257 down4Chunk258

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk260 : scan (hit4) (downCost.drop 15) 1 39050495 27649842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk261 : scan (hit4) (downCost.drop 14) 2 58282929 8417408 = false := by
  change scan (hit4) (19232434 :: downCost.drop 15) 2 58282929 8417408 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 15) 2 58282929 8417408
    (by decide) (by decide) down4Chunk259 down4Chunk260

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk262 : scan (hit4) (downCost.drop 14) 1 39541948 27158389 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk263 : scan (hit4) (downCost.drop 13) 2 58282929 8417408 = false := by
  change scan (hit4) (18740981 :: downCost.drop 14) 2 58282929 8417408 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 14) 2 58282929 8417408
    (by decide) (by decide) down4Chunk261 down4Chunk262

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk264 : scan (hit4) (downCost.drop 13) 1 40087284 26613053 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk265 : scan (hit4) (downCost.drop 12) 2 58282929 8417408 = false := by
  change scan (hit4) (18195645 :: downCost.drop 13) 2 58282929 8417408 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 13) 2 58282929 8417408
    (by decide) (by decide) down4Chunk263 down4Chunk264

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk266 : scan (hit4) (downCost.drop 12) 1 40281690 26418647 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk267 : scan (hit4) (downCost.drop 11) 2 58282929 8417408 = false := by
  change scan (hit4) (18001239 :: downCost.drop 12) 2 58282929 8417408 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 12) 2 58282929 8417408
    (by decide) (by decide) down4Chunk265 down4Chunk266

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk268 : scan (hit4) (downCost.drop 11) 1 41354941 25345396 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk269 : scan (hit4) (downCost.drop 10) 2 58282929 8417408 = false := by
  change scan (hit4) (16927988 :: downCost.drop 11) 2 58282929 8417408 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 11) 2 58282929 8417408
    (by decide) (by decide) down4Chunk267 down4Chunk268

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk270 : scan (hit4) (downCost.drop 10) 1 41590877 25109460 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk271 : scan (hit4) (downCost.drop 9) 2 58282929 8417408 = false := by
  change scan (hit4) (16692052 :: downCost.drop 10) 2 58282929 8417408 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 10) 2 58282929 8417408
    (by decide) (by decide) down4Chunk269 down4Chunk270

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk272 : scan (hit4) (downCost.drop 9) 1 42085254 24615083 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk273 : scan (hit4) (downCost.drop 8) 2 58282929 8417408 = false := by
  change scan (hit4) (16197675 :: downCost.drop 9) 2 58282929 8417408 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 9) 2 58282929 8417408
    (by decide) (by decide) down4Chunk271 down4Chunk272

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk274 : scan (hit4) (downCost.drop 8) 1 42344007 24356330 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk275 : scan (hit4) (downCost.drop 7) 2 58282929 8417408 = false := by
  change scan (hit4) (15938922 :: downCost.drop 8) 2 58282929 8417408 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 8) 2 58282929 8417408
    (by decide) (by decide) down4Chunk273 down4Chunk274

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk276 : scan (hit4) (downCost.drop 7) 1 44068508 22631829 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk277 : scan (hit4) (downCost.drop 6) 2 58282929 8417408 = false := by
  change scan (hit4) (14214421 :: downCost.drop 7) 2 58282929 8417408 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 7) 2 58282929 8417408
    (by decide) (by decide) down4Chunk275 down4Chunk276

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk278 : scan (hit4) (downCost.drop 6) 1 46113733 20586604 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk279 : scan (hit4) (downCost.drop 5) 2 58282929 8417408 = false := by
  change scan (hit4) (12169196 :: downCost.drop 6) 2 58282929 8417408 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 6) 2 58282929 8417408
    (by decide) (by decide) down4Chunk277 down4Chunk278

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk280 : scan (hit4) (downCost.drop 5) 1 46873168 19827169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk281 : scan (hit4) (downCost.drop 4) 2 58282929 8417408 = false := by
  change scan (hit4) (11409761 :: downCost.drop 5) 2 58282929 8417408 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 5) 2 58282929 8417408
    (by decide) (by decide) down4Chunk279 down4Chunk280

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk282 : scan (hit4) (downCost.drop 4) 1 47268254 19432083 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk283 : scan (hit4) (downCost.drop 3) 2 58282929 8417408 = false := by
  change scan (hit4) (11014675 :: downCost.drop 4) 2 58282929 8417408 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 4) 2 58282929 8417408
    (by decide) (by decide) down4Chunk281 down4Chunk282

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk284 : scan (hit4) (downCost.drop 3) 1 48090075 18610262 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk285 : scan (hit4) (downCost.drop 2) 2 58282929 8417408 = false := by
  change scan (hit4) (10192854 :: downCost.drop 3) 2 58282929 8417408 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 3) 2 58282929 8417408
    (by decide) (by decide) down4Chunk283 down4Chunk284

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk286 : scan (hit4) (downCost.drop 2) 1 49404713 17295624 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk287 : scan (hit4) (downCost.drop 1) 2 58282929 8417408 = false := by
  change scan (hit4) (8878216 :: downCost.drop 2) 2 58282929 8417408 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 2) 2 58282929 8417408
    (by decide) (by decide) down4Chunk285 down4Chunk286

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 66700337 0 = false := by
  change scan (hit4) (8417408 :: downCost.drop 1) 3 66700337 0 = false
  exact scan_reassemble (hit4) 8417408 (downCost.drop 1) 3 66700337 0
    (by decide) (by decide) down4Chunk256 down4Chunk287

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 244996695 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 244996695 84750986 3 4 27488478 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([8417408,8878216,10192854] : List ℕ).toFinset downCost.toFinset 3 10192854 27488478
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2 := SparseExchangePoints.answer
