import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1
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
private def queries : List ℕ := [322421973,323544330,326724050,326833484,326864294,327126751,329594216,329747681]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 247939684+81807997 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 39221401 then (if q < 35789794 then (if q < 34264977 then (if q < 33305894 then (if q < 33020011 then (if q < 32819670 then (if q < 32786820 then (if q < 32675177 then (q == 32651378) else (if q < 32700446 then (q == 32675177) else (q == 32700446))) else (if q < 32793980 then (q == 32786820) else (if q < 32812089 then (q == 32793980) else (q == 32812089)))) else (if q < 32947445 then (if q < 32903193 then (q == 32819670) else (if q < 32922058 then (q == 32903193) else (q == 32922058))) else (if q < 32970891 then (q == 32947445) else (if q < 33012627 then (q == 32970891) else (q == 33012627))))) else (if q < 33142620 then (if q < 33080325 then (if q < 33043437 then (q == 33020011) else (if q < 33058833 then (q == 33043437) else (q == 33058833))) else (if q < 33111135 then (q == 33080325) else (if q < 33129445 then (q == 33111135) else (q == 33129445)))) else (if q < 33186911 then (if q < 33145230 then (q == 33142620) else (if q < 33160255 then (q == 33145230) else (q == 33160255))) else (if q < 33255199 then (if q < 33212298 then (q == 33186911) else (q == 33212298)) else (if q < 33263898 then (q == 33255199) else (q == 33263898)))))) else (if q < 33906326 then (if q < 33705985 then (if q < 33417363 then (if q < 33373592 then (q == 33305894) else (if q < 33398861 then (q == 33373592) else (q == 33398861))) else (if q < 33422712 then (q == 33417363) else (if q < 33517442 then (q == 33422712) else (q == 33517442)))) else (if q < 33822803 then (if q < 33718426 then (q == 33705985) else (if q < 33806368 then (q == 33718426) else (q == 33806368))) else (if q < 33858670 then (if q < 33827860 then (q == 33822803) else (q == 33827860)) else (if q < 33902731 then (q == 33858670) else (q == 33902731))))) else (if q < 34046570 then (if q < 34011433 then (if q < 33934446 then (q == 33906326) else (if q < 33959833 then (q == 33934446) else (q == 33959833))) else (if q < 34015760 then (q == 34011433) else (if q < 34031545 then (q == 34015760) else (q == 34031545)))) else (if q < 34148363 then (if q < 34056196 then (q == 34046570) else (if q < 34121127 then (q == 34056196) else (q == 34121127))) else (if q < 34239467 then (if q < 34164898 then (q == 34148363) else (q == 34164898)) else (if q < 34241897 then (q == 34239467) else (q == 34241897))))))) else (if q < 35058958 then (if q < 34546605 then (if q < 34393140 then (if q < 34348901 then (if q < 34267587 then (q == 34264977) else (if q < 34309027 then (q == 34267587) else (q == 34309027))) else (if q < 34351110 then (q == 34348901) else (if q < 34379711 then (q == 34351110) else (q == 34379711)))) else (if q < 34467928 then (if q < 34395362 then (q == 34393140) else (if q < 34460544 then (q == 34395362) else (q == 34460544))) else (if q < 34491354 then (q == 34467928) else (if q < 34521218 then (q == 34491354) else (q == 34521218))))) else (if q < 34779080 then (if q < 34642168 then (if q < 34577362 then (q == 34546605) else (if q < 34608172 then (q == 34577362) else (q == 34608172))) else (if q < 34667437 then (q == 34642168) else (if q < 34753811 then (q == 34667437) else (q == 34753811)))) else (if q < 34918714 then (if q < 34870629 then (q == 34779080) else (if q < 34895898 then (q == 34870629) else (q == 34895898))) else (if q < 35025824 then (if q < 34987002 then (q == 34918714) else (q == 34987002)) else (if q < 35028148 then (q == 35025824) else (q == 35028148)))))) else (if q < 35358679 then (if q < 35249245 then (if q < 35142642 then (if q < 35096436 then (q == 35058958) else (if q < 35127246 then (q == 35096436) else (q == 35127246))) else (if q < 35153902 then (q == 35142642) else (if q < 35179289 then (q == 35153902) else (q == 35179289)))) else (if q < 35270720 then (if q < 35251855 then (q == 35249245) else (if q < 35254285 then (q == 35251855) else (q == 35254285))) else (if q < 35321415 then (if q < 35296107 then (q == 35270720) else (q == 35296107)) else (if q < 35354243 then (q == 35321415) else (q == 35354243))))) else (if q < 35463677 then (if q < 35389703 then (if q < 35361289 then (q == 35358679) else (if q < 35389489 then (q == 35361289) else (q == 35389489))) else (if q < 35392099 then (q == 35389703) else (if q < 35407750 then (q == 35392099) else (q == 35407750)))) else (if q < 35654556 then (if q < 35494487 then (q == 35463677) else (if q < 35651946 then (q == 35494487) else (q == 35651946))) else (if q < 35756944 then (if q < 35679825 then (q == 35654556) else (q == 35679825)) else (if q < 35773359 then (q == 35756944) else (q == 35773359)))))))) else (if q < 37338094 then (if q < 36742057 then (if q < 36139634 then (if q < 35999390 then (if q < 35901437 then (if q < 35841057 then (q == 35789794) else (if q < 35890177 then (q == 35841057) else (q == 35890177))) else (if q < 35926824 then (q == 35901437) else (if q < 35994522 then (q == 35926824) else (q == 35994522)))) else (if q < 36101778 then (if q < 36018255 then (q == 35999390) else (if q < 36043642 then (q == 36018255) else (q == 36043642))) else (if q < 36108824 then (q == 36101778) else (if q < 36115354 then (q == 36108824) else (q == 36115354))))) else (if q < 36476065 then (if q < 36366631 then (if q < 36211212 then (q == 36139634) else (if q < 36242022 then (q == 36211212) else (q == 36242022))) else (if q < 36402091 then (q == 36366631) else (if q < 36434919 then (q == 36402091) else (q == 36434919)))) else (if q < 36544353 then (if q < 36504479 then (q == 36476065) else (if q < 36506875 then (q == 36504479) else (q == 36506875))) else (if q < 36588592 then (if q < 36575163 then (q == 36544353) else (q == 36575163)) else (if q < 36697162 then (q == 36588592) else (q == 36697162)))))) else (if q < 37099863 then (if q < 36837620 then (if q < 36802182 then (if q < 36769332 then (q == 36742057) else (if q < 36776492 then (q == 36769332) else (q == 36776492))) else (if q < 36806596 then (q == 36802182) else (if q < 36837406 then (q == 36806596) else (q == 36837406)))) else (if q < 36929957 then (if q < 36862889 then (q == 36837620) else (if q < 36885705 then (q == 36862889) else (q == 36885705))) else (if q < 37002523 then (if q < 36995139 then (q == 36929957) else (q == 36995139)) else (if q < 37025949 then (q == 37002523) else (q == 37025949))))) else (if q < 37142767 then (if q < 37114166 then (if q < 37109633 then (q == 37099863) else (if q < 37111957 then (q == 37109633) else (q == 37111957))) else (if q < 37125132 then (q == 37114166) else (if q < 37127742 then (q == 37125132) else (q == 37127742)))) else (if q < 37237711 then (if q < 37221276 then (q == 37142767) else (if q < 37223600 then (q == 37221276) else (q == 37223600))) else (if q < 37263098 then (if q < 37254410 then (q == 37237711) else (q == 37254410)) else (if q < 37288406 then (q == 37263098) else (q == 37288406))))))) else (if q < 38224409 then (if q < 37788880 then (if q < 37516867 then (if q < 37444697 then (if q < 37374741 then (q == 37338094) else (if q < 37405224 then (q == 37374741) else (q == 37405224))) else (if q < 37447307 then (q == 37444697) else (if q < 37491559 then (q == 37447307) else (q == 37491559)))) else (if q < 37584941 then (if q < 37554131 then (q == 37516867) else (if q < 37556741 then (q == 37554131) else (q == 37556741))) else (if q < 37587551 then (q == 37584941) else (if q < 37700938 then (q == 37587551) else (q == 37700938))))) else (if q < 37875277 then (if q < 37847398 then (if q < 37810372 then (q == 37788880) else (if q < 37841182 then (q == 37810372) else (q == 37841182))) else (if q < 37850008 then (q == 37847398) else (if q < 37857168 then (q == 37850008) else (q == 37857168)))) else (if q < 38010633 then (if q < 37942345 then (q == 37875277) else (if q < 37985246 then (q == 37942345) else (q == 37985246))) else (if q < 38119411 then (if q < 38103639 then (q == 38010633) else (q == 38103639)) else (if q < 38122021 then (q == 38119411) else (q == 38122021)))))) else (if q < 38853141 then (if q < 38377874 then (if q < 38272876 then (if q < 38247489 then (q == 38224409) else (if q < 38250099 then (q == 38247489) else (q == 38250099))) else (if q < 38275486 then (q == 38272876) else (if q < 38333622 then (q == 38275486) else (q == 38333622)))) else (if q < 38473866 then (if q < 38443056 then (q == 38377874) else (if q < 38450440 then (q == 38443056) else (q == 38450440))) else (if q < 38590684 then (if q < 38559874 then (q == 38473866) else (q == 38559874)) else (if q < 38736323 then (q == 38590684) else (q == 38736323))))) else (if q < 39023021 then (if q < 38969514 then (if q < 38869556 then (q == 38853141) else (if q < 38887058 then (q == 38869556) else (q == 38887058))) else (if q < 38971944 then (q == 38969514) else (if q < 38997634 then (q == 38971944) else (q == 38997634)))) else (if q < 39109758 then (if q < 39078948 then (q == 39023021) else (if q < 39081157 then (q == 39078948) else (q == 39081157))) else (if q < 39190591 then (if q < 39125409 then (q == 39109758) else (q == 39125409)) else (if q < 39197975 then (q == 39190591) else (q == 39197975))))))))) else (if q < 45413188 then (if q < 41829910 then (if q < 40384603 then (if q < 39755871 then (if q < 39390262 then (if q < 39307409 then (if q < 39236797 then (q == 39221401) else (if q < 39305085 then (q == 39236797) else (q == 39305085))) else (if q < 39338219 then (q == 39307409) else (if q < 39372215 then (q == 39338219) else (q == 39372215)))) else (if q < 39567328 then (if q < 39458550 then (q == 39390262) else (if q < 39483858 then (q == 39458550) else (q == 39483858))) else (if q < 39600676 then (q == 39567328) else (if q < 39720793 then (q == 39600676) else (q == 39720793))))) else (if q < 40026154 then (if q < 39981902 then (if q < 39872689 then (q == 39755871) else (if q < 39909336 then (q == 39872689) else (q == 39909336))) else (if q < 39984332 then (q == 39981902) else (if q < 40009415 then (q == 39984332) else (q == 40009415)))) else (if q < 40137797 then (if q < 40091336 then (q == 40026154) else (if q < 40122146 then (q == 40091336) else (q == 40122146))) else (if q < 40317473 then (if q < 40314863 then (q == 40137797) else (q == 40314863)) else (if q < 40334975 then (q == 40317473) else (q == 40334975)))))) else (if q < 41274400 then (if q < 40571104 then (if q < 40470938 then (if q < 40417431 then (q == 40384603) else (if q < 40468328 then (q == 40417431) else (q == 40468328))) else (if q < 40526865 then (q == 40470938) else (if q < 40557675 then (q == 40526865) else (q == 40557675)))) else (if q < 40970867 then (if q < 40724569 then (q == 40571104) else (if q < 40820132 then (q == 40724569) else (q == 40820132))) else (if q < 41164966 then (if q < 41082510 then (q == 40970867) else (q == 41082510)) else (if q < 41203788 then (q == 41164966) else (q == 41203788))))) else (if q < 41457332 then (if q < 41357253 then (if q < 41305210 then (q == 41274400) else (if q < 41320606 then (q == 41305210) else (q == 41320606))) else (if q < 41427209 then (q == 41357253) else (if q < 41429819 then (q == 41427209) else (q == 41429819)))) else (if q < 41539253 then (if q < 41474071 then (q == 41457332) else (if q < 41536643 then (q == 41474071) else (q == 41536643))) else (if q < 41567667 then (if q < 41567453 then (q == 41539253) else (q == 41567453)) else (if q < 41570063 then (q == 41567667) else (q == 41570063))))))) else (if q < 43441062 then (if q < 42286788 then (if q < 42068141 then (if q < 41951323 then (if q < 41832520 then (q == 41829910) else (if q < 41839680 then (q == 41832520) else (q == 41839680))) else (if q < 41983255 then (q == 41951323) else (if q < 41993145 then (q == 41983255) else (q == 41993145)))) else (if q < 42177354 then (if q < 42093224 then (q == 42068141) else (if q < 42104788 then (q == 42093224) else (q == 42104788))) else (if q < 42204867 then (q == 42177354) else (if q < 42221606 then (q == 42204867) else (q == 42221606))))) else (if q < 43105612 then (if q < 42580055 then (if q < 42317598 then (q == 42286788) else (if q < 42418784 then (q == 42317598) else (q == 42418784))) else (if q < 42852068 then (q == 42580055) else (if q < 43005533 then (q == 42852068) else (q == 43005533)))) else (if q < 43287597 then (if q < 43166319 then (q == 43105612) else (if q < 43189135 then (q == 43166319) else (q == 43189135))) else (if q < 43329379 then (if q < 43298569 then (q == 43287597) else (q == 43298569)) else (if q < 43431172 then (q == 43329379) else (q == 43431172)))))) else (if q < 44637052 then (if q < 44188597 then (if q < 43950246 then (if q < 43541141 then (q == 43441062) else (if q < 43591836 then (q == 43541141) else (q == 43591836))) else (if q < 44035132 then (q == 43950246) else (if q < 44178707 then (q == 44035132) else (q == 44178707)))) else (if q < 44299985 then (if q < 44288676 then (q == 44188597) else (if q < 44297375 then (q == 44288676) else (q == 44297375))) else (if q < 44453450 then (if q < 44450840 then (q == 44299985) else (q == 44450840)) else (if q < 44553529 then (q == 44453450) else (q == 44553529))))) else (if q < 45072603 then (if q < 45039753 then (if q < 44746486 then (q == 44637052) else (if q < 44777296 then (q == 44746486) else (q == 44777296))) else (if q < 45047520 then (q == 45039753) else (if q < 45065022 then (q == 45047520) else (q == 45065022)))) else (if q < 45301064 then (if q < 45200985 then (q == 45072603) else (if q < 45272944 then (q == 45200985) else (q == 45272944))) else (if q < 45384587 then (if q < 45382378 then (q == 45301064) else (q == 45382378)) else (if q < 45398163 then (q == 45384587) else (q == 45398163)))))))) else (if q < 49700240 then (if q < 47733249 then (if q < 46520520 then (if q < 46145698 then (if q < 45675645 then (if q < 45494021 then (q == 45413188) else (if q < 45524831 then (q == 45494021) else (q == 45524831))) else (if q < 45787288 then (q == 45675645) else (if q < 46059301 then (q == 45787288) else (q == 46059301)))) else (if q < 46285332 then (if q < 46187379 then (q == 46145698) else (if q < 46212766 then (q == 46187379) else (q == 46212766))) else (if q < 46394766 then (q == 46285332) else (if q < 46425576 then (q == 46394766) else (q == 46425576))))) else (if q < 47148831 then (if q < 46830295 then (if q < 46688033 then (q == 46520520) else (if q < 46720861 then (q == 46688033) else (q == 46720861))) else (if q < 46861105 then (q == 46830295) else (if q < 47123562 then (q == 46861105) else (q == 47123562)))) else (if q < 47507218 then (if q < 47268055 then (q == 47148831) else (if q < 47468396 then (q == 47268055) else (q == 47468396))) else (if q < 47608640 then (if q < 47577830 then (q == 47507218) else (q == 47577830)) else (if q < 47660683 then (q == 47608640) else (q == 47660683)))))) else (if q < 48408218 then (if q < 48161219 then (if q < 47873493 then (if q < 47842683 then (q == 47733249) else (if q < 47871097 then (q == 47842683) else (q == 47871097))) else (if q < 48135950 then (q == 47873493) else (if q < 48143110 then (q == 48135950) else (q == 48143110)))) else (if q < 48271188 then (if q < 48252323 then (q == 48161219) else (if q < 48254753 then (q == 48252323) else (q == 48254753))) else (if q < 48361757 then (if q < 48296575 then (q == 48271188) else (q == 48296575)) else (if q < 48392567 then (q == 48361757) else (q == 48392567))))) else (if q < 49155498 then (if q < 48621028 then (if q < 48480784 then (q == 48408218) else (if q < 48590218 then (q == 48480784) else (q == 48590218))) else (if q < 48655024 then (q == 48621028) else (if q < 48883485 then (q == 48655024) else (q == 48883485)))) else (if q < 49367099 then (if q < 49283576 then (q == 49155498) else (if q < 49308963 then (q == 49283576) else (q == 49308963))) else (if q < 49507343 then (if q < 49476533 then (q == 49367099) else (q == 49476533)) else (if q < 49591027 then (q == 49507343) else (q == 49591027))))))) else (if q < 52463296 then (if q < 50756880 then (if q < 50128210 then (if q < 49809674 then (if q < 49744492 then (q == 49700240) else (if q < 49769800 then (q == 49744492) else (q == 49769800))) else (if q < 49840484 then (q == 49809674) else (if q < 50102941 then (q == 49840484) else (q == 50102941)))) else (if q < 50492027 then (if q < 50338562 then (q == 50128210) else (if q < 50447775 then (q == 50338562) else (q == 50447775))) else (if q < 50588019 then (if q < 50557209 then (q == 50492027) else (q == 50557209)) else (if q < 50603415 then (q == 50588019) else (q == 50603415))))) else (if q < 51450908 then (if q < 51250567 then (if q < 50850476 then (q == 50756880) else (if q < 51122489 then (q == 50850476) else (q == 51122489))) else (if q < 51275954 then (q == 51250567) else (if q < 51350950 then (q == 51275954) else (q == 51350950)))) else (if q < 51591152 then (if q < 51504415 then (q == 51450908) else (if q < 51560342 then (q == 51504415) else (q == 51560342))) else (if q < 52237265 then (if q < 51853609 then (q == 51591152) else (q == 51853609)) else (if q < 52390730 then (q == 52237265) else (q == 52390730)))))) else (if q < 54832988 then (if q < 53317941 then (if q < 52603540 then (if q < 52570406 then (q == 52463296) else (if q < 52572730 then (q == 52570406) else (q == 52572730))) else (if q < 52723871 then (q == 52603540) else (if q < 52865997 then (q == 52723871) else (q == 52865997)))) else (if q < 54430287 then (if q < 53471406 then (q == 53317941) else (if q < 54321074 then (q == 53471406) else (q == 54321074))) else (if q < 54539721 then (if q < 54474539 then (q == 54430287) else (q == 54474539)) else (if q < 54570531 then (q == 54539721) else (q == 54570531))))) else (if q < 57553997 then (if q < 56431640 then (if q < 55333462 then (q == 54832988) else (if q < 55486927 then (q == 55333462) else (q == 55486927))) else (if q < 57300453 then (q == 56431640) else (if q < 57453918 then (q == 57300453) else (q == 57453918)))) else (if q < 60873961 then (if q < 60733717 then (q == 57553997) else (if q < 60843151 then (q == 60733717) else (q == 60843151))) else (if q < 63603883 then (if q < 61136418 then (q == 60873961) else (q == 61136418)) else (if q < 63757348 then (q == 63603883) else (q == 63757348))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 247939684 32617290 hit4) (upCost.drop 0) 4 49190707 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 13) 3 63757348 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 13) 2 44524914 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 12) 3 63757348 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 3 63757348 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 3 63757348 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 14) 2 45016367 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 14) 1 25484414 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 13) 2 45016367 18740981 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 45016367 18740981 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 45016367 18740981
    (by decide) (by decide) down4Chunk3 down4Chunk4

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 13) 1 25783933 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 12) 2 45016367 18740981 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 45016367 18740981 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 45016367 18740981
    (by decide) (by decide) down4Chunk5 down4Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 11) 3 63757348 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 3 63757348 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 3 63757348 0
    (by decide) (by decide) down4Chunk2 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 14) 2 45561703 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 14) 1 26029750 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 13) 2 45561703 18195645 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 45561703 18195645 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 45561703 18195645
    (by decide) (by decide) down4Chunk9 down4Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 13) 1 26329269 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 12) 2 45561703 18195645 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 45561703 18195645 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 45561703 18195645
    (by decide) (by decide) down4Chunk11 down4Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 12) 1 26820722 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 11) 2 45561703 18195645 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 45561703 18195645 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 45561703 18195645
    (by decide) (by decide) down4Chunk13 down4Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 10) 3 63757348 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 3 63757348 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 3 63757348 0
    (by decide) (by decide) down4Chunk8 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 14) 2 45756109 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 14) 1 26224156 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 13) 2 45756109 18001239 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 45756109 18001239 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 45756109 18001239
    (by decide) (by decide) down4Chunk17 down4Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 13) 1 26523675 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 12) 2 45756109 18001239 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 45756109 18001239 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 45756109 18001239
    (by decide) (by decide) down4Chunk19 down4Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 12) 1 27015128 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 11) 2 45756109 18001239 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 45756109 18001239 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 45756109 18001239
    (by decide) (by decide) down4Chunk21 down4Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 11) 1 27560464 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 10) 2 45756109 18001239 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 45756109 18001239 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 45756109 18001239
    (by decide) (by decide) down4Chunk23 down4Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 9) 3 63757348 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 3 63757348 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 3 63757348 0
    (by decide) (by decide) down4Chunk16 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 14) 2 46829360 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 14) 1 27297407 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 13) 2 46829360 16927988 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 46829360 16927988 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 46829360 16927988
    (by decide) (by decide) down4Chunk27 down4Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 13) 1 27596926 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 12) 2 46829360 16927988 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 46829360 16927988 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 46829360 16927988
    (by decide) (by decide) down4Chunk29 down4Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 12) 1 28088379 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 11) 2 46829360 16927988 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 46829360 16927988 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 46829360 16927988
    (by decide) (by decide) down4Chunk31 down4Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 11) 1 28633715 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 10) 2 46829360 16927988 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 46829360 16927988 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 46829360 16927988
    (by decide) (by decide) down4Chunk33 down4Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 10) 1 28828121 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 9) 2 46829360 16927988 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 46829360 16927988 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 46829360 16927988
    (by decide) (by decide) down4Chunk35 down4Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 8) 3 63757348 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 3 63757348 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 3 63757348 0
    (by decide) (by decide) down4Chunk26 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 14) 2 47065296 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 14) 1 27533343 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 13) 2 47065296 16692052 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 47065296 16692052 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 47065296 16692052
    (by decide) (by decide) down4Chunk39 down4Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 13) 1 27832862 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 12) 2 47065296 16692052 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 47065296 16692052 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 47065296 16692052
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 12) 1 28324315 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 11) 2 47065296 16692052 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 47065296 16692052 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 47065296 16692052
    (by decide) (by decide) down4Chunk43 down4Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 11) 1 28869651 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 10) 2 47065296 16692052 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 47065296 16692052 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 47065296 16692052
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 10) 1 29064057 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 9) 2 47065296 16692052 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 47065296 16692052 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 47065296 16692052
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 9) 1 30137308 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 8) 2 47065296 16692052 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 47065296 16692052 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 47065296 16692052
    (by decide) (by decide) down4Chunk49 down4Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 7) 3 63757348 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 3 63757348 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 3 63757348 0
    (by decide) (by decide) down4Chunk38 down4Chunk51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 14) 2 47559673 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 14) 1 28027720 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 13) 2 47559673 16197675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 47559673 16197675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 47559673 16197675
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 13) 1 28327239 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 12) 2 47559673 16197675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 47559673 16197675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 47559673 16197675
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 12) 1 28818692 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 11) 2 47559673 16197675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 47559673 16197675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 47559673 16197675
    (by decide) (by decide) down4Chunk57 down4Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 11) 1 29364028 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 10) 2 47559673 16197675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 47559673 16197675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 47559673 16197675
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 10) 1 29558434 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 9) 2 47559673 16197675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 47559673 16197675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 47559673 16197675
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 9) 1 30631685 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 8) 2 47559673 16197675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 47559673 16197675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 47559673 16197675
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 8) 1 30867621 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 7) 2 47559673 16197675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 47559673 16197675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 47559673 16197675
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 6) 3 63757348 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 3 63757348 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 3 63757348 0
    (by decide) (by decide) down4Chunk52 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 14) 2 47818426 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 14) 1 28286473 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 13) 2 47818426 15938922 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 47818426 15938922 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 47818426 15938922
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 13) 1 28585992 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 12) 2 47818426 15938922 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 47818426 15938922 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 47818426 15938922
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 12) 1 29077445 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 11) 2 47818426 15938922 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 47818426 15938922 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 47818426 15938922
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 11) 1 29622781 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 10) 2 47818426 15938922 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 47818426 15938922 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 47818426 15938922
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 10) 1 29817187 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 9) 2 47818426 15938922 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 47818426 15938922 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 47818426 15938922
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 9) 1 30890438 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 8) 2 47818426 15938922 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 47818426 15938922 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 47818426 15938922
    (by decide) (by decide) down4Chunk79 down4Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 8) 1 31126374 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 7) 2 47818426 15938922 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 47818426 15938922 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 47818426 15938922
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 7) 1 31620751 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 6) 2 47818426 15938922 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 47818426 15938922 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 47818426 15938922
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 5) 3 63757348 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 3 63757348 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 3 63757348 0
    (by decide) (by decide) down4Chunk68 down4Chunk85

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 14) 2 49542927 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 14) 1 30010974 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 13) 2 49542927 14214421 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 49542927 14214421 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 49542927 14214421
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 13) 1 30310493 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 12) 2 49542927 14214421 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 49542927 14214421 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 49542927 14214421
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 12) 1 30801946 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 11) 2 49542927 14214421 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 49542927 14214421 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 49542927 14214421
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 11) 1 31347282 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 10) 2 49542927 14214421 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 49542927 14214421 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 49542927 14214421
    (by decide) (by decide) down4Chunk93 down4Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 10) 1 31541688 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 9) 2 49542927 14214421 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 49542927 14214421 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 49542927 14214421
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 9) 1 32614939 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 8) 2 49542927 14214421 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 49542927 14214421 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 49542927 14214421
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 8) 1 32850875 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 7) 2 49542927 14214421 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 49542927 14214421 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 49542927 14214421
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 7) 1 33345252 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 6) 2 49542927 14214421 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 49542927 14214421 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 49542927 14214421
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 6) 1 33604005 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 5) 2 49542927 14214421 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 49542927 14214421 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 49542927 14214421
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 4) 3 63757348 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 3 63757348 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 3 63757348 0
    (by decide) (by decide) down4Chunk86 down4Chunk105

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 14) 2 51588152 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 14) 1 32056199 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 13) 2 51588152 12169196 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 51588152 12169196 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 51588152 12169196
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 13) 1 32355718 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 12) 2 51588152 12169196 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 51588152 12169196 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 51588152 12169196
    (by decide) (by decide) down4Chunk109 down4Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 12) 1 32847171 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 11) 2 51588152 12169196 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 51588152 12169196 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 51588152 12169196
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 11) 1 33392507 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 10) 2 51588152 12169196 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 51588152 12169196 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 51588152 12169196
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 10) 1 33586913 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 9) 2 51588152 12169196 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 51588152 12169196 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 51588152 12169196
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 9) 1 34660164 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 8) 2 51588152 12169196 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 51588152 12169196 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 51588152 12169196
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 8) 1 34896100 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 7) 2 51588152 12169196 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 51588152 12169196 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 51588152 12169196
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan (hit4) (downCost.drop 7) 1 35390477 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan (hit4) (downCost.drop 6) 2 51588152 12169196 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 51588152 12169196 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 51588152 12169196
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan (hit4) (downCost.drop 6) 1 35649230 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan (hit4) (downCost.drop 5) 2 51588152 12169196 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 51588152 12169196 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 51588152 12169196
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan (hit4) (downCost.drop 5) 1 37373731 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan (hit4) (downCost.drop 4) 2 51588152 12169196 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 2 51588152 12169196 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 2 51588152 12169196
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk128 : scan (hit4) (downCost.drop 3) 3 63757348 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 4) 3 63757348 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 4) 3 63757348 0
    (by decide) (by decide) down4Chunk106 down4Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk129 : scan (hit4) (downCost.drop 14) 2 52347587 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk130 : scan (hit4) (downCost.drop 14) 1 32815634 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk131 : scan (hit4) (downCost.drop 13) 2 52347587 11409761 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 52347587 11409761 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 52347587 11409761
    (by decide) (by decide) down4Chunk129 down4Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk132 : scan (hit4) (downCost.drop 13) 1 33115153 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk133 : scan (hit4) (downCost.drop 12) 2 52347587 11409761 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 52347587 11409761 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 52347587 11409761
    (by decide) (by decide) down4Chunk131 down4Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk134 : scan (hit4) (downCost.drop 12) 1 33606606 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk135 : scan (hit4) (downCost.drop 11) 2 52347587 11409761 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 52347587 11409761 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 52347587 11409761
    (by decide) (by decide) down4Chunk133 down4Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk136 : scan (hit4) (downCost.drop 11) 1 34151942 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk137 : scan (hit4) (downCost.drop 10) 2 52347587 11409761 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 52347587 11409761 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 52347587 11409761
    (by decide) (by decide) down4Chunk135 down4Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk138 : scan (hit4) (downCost.drop 10) 1 34346348 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk139 : scan (hit4) (downCost.drop 9) 2 52347587 11409761 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 52347587 11409761 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 52347587 11409761
    (by decide) (by decide) down4Chunk137 down4Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk140 : scan (hit4) (downCost.drop 9) 1 35419599 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk141 : scan (hit4) (downCost.drop 8) 2 52347587 11409761 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 52347587 11409761 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 52347587 11409761
    (by decide) (by decide) down4Chunk139 down4Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk142 : scan (hit4) (downCost.drop 8) 1 35655535 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk143 : scan (hit4) (downCost.drop 7) 2 52347587 11409761 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 52347587 11409761 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 52347587 11409761
    (by decide) (by decide) down4Chunk141 down4Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk144 : scan (hit4) (downCost.drop 7) 1 36149912 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk145 : scan (hit4) (downCost.drop 6) 2 52347587 11409761 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 52347587 11409761 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 52347587 11409761
    (by decide) (by decide) down4Chunk143 down4Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk146 : scan (hit4) (downCost.drop 6) 1 36408665 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk147 : scan (hit4) (downCost.drop 5) 2 52347587 11409761 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 52347587 11409761 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 52347587 11409761
    (by decide) (by decide) down4Chunk145 down4Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk148 : scan (hit4) (downCost.drop 5) 1 38133166 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk149 : scan (hit4) (downCost.drop 4) 2 52347587 11409761 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 2 52347587 11409761 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 2 52347587 11409761
    (by decide) (by decide) down4Chunk147 down4Chunk148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk150 : scan (hit4) (downCost.drop 4) 1 40178391 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk151 : scan (hit4) (downCost.drop 3) 2 52347587 11409761 = false := by
  change scan (hit4) (12169196 :: downCost.drop 4) 2 52347587 11409761 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 4) 2 52347587 11409761
    (by decide) (by decide) down4Chunk149 down4Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk152 : scan (hit4) (downCost.drop 2) 3 63757348 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 3) 3 63757348 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 3) 3 63757348 0
    (by decide) (by decide) down4Chunk128 down4Chunk151

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk153 : scan (hit4) (downCost.drop 14) 2 52742673 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk154 : scan (hit4) (downCost.drop 14) 1 33210720 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk155 : scan (hit4) (downCost.drop 13) 2 52742673 11014675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 52742673 11014675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 52742673 11014675
    (by decide) (by decide) down4Chunk153 down4Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk156 : scan (hit4) (downCost.drop 13) 1 33510239 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk157 : scan (hit4) (downCost.drop 12) 2 52742673 11014675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 52742673 11014675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 52742673 11014675
    (by decide) (by decide) down4Chunk155 down4Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk158 : scan (hit4) (downCost.drop 12) 1 34001692 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk159 : scan (hit4) (downCost.drop 11) 2 52742673 11014675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 52742673 11014675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 52742673 11014675
    (by decide) (by decide) down4Chunk157 down4Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk160 : scan (hit4) (downCost.drop 11) 1 34547028 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk161 : scan (hit4) (downCost.drop 10) 2 52742673 11014675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 52742673 11014675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 52742673 11014675
    (by decide) (by decide) down4Chunk159 down4Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk162 : scan (hit4) (downCost.drop 10) 1 34741434 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk163 : scan (hit4) (downCost.drop 9) 2 52742673 11014675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 52742673 11014675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 52742673 11014675
    (by decide) (by decide) down4Chunk161 down4Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk164 : scan (hit4) (downCost.drop 9) 1 35814685 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk165 : scan (hit4) (downCost.drop 8) 2 52742673 11014675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 52742673 11014675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 52742673 11014675
    (by decide) (by decide) down4Chunk163 down4Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk166 : scan (hit4) (downCost.drop 8) 1 36050621 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk167 : scan (hit4) (downCost.drop 7) 2 52742673 11014675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 52742673 11014675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 52742673 11014675
    (by decide) (by decide) down4Chunk165 down4Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk168 : scan (hit4) (downCost.drop 7) 1 36544998 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk169 : scan (hit4) (downCost.drop 6) 2 52742673 11014675 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 52742673 11014675 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 52742673 11014675
    (by decide) (by decide) down4Chunk167 down4Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk170 : scan (hit4) (downCost.drop 6) 1 36803751 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk171 : scan (hit4) (downCost.drop 5) 2 52742673 11014675 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 52742673 11014675 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 52742673 11014675
    (by decide) (by decide) down4Chunk169 down4Chunk170

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk172 : scan (hit4) (downCost.drop 5) 1 38528252 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk173 : scan (hit4) (downCost.drop 4) 2 52742673 11014675 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 2 52742673 11014675 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 2 52742673 11014675
    (by decide) (by decide) down4Chunk171 down4Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk174 : scan (hit4) (downCost.drop 4) 1 40573477 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk175 : scan (hit4) (downCost.drop 3) 2 52742673 11014675 = false := by
  change scan (hit4) (12169196 :: downCost.drop 4) 2 52742673 11014675 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 4) 2 52742673 11014675
    (by decide) (by decide) down4Chunk173 down4Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk176 : scan (hit4) (downCost.drop 3) 1 41332912 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk177 : scan (hit4) (downCost.drop 2) 2 52742673 11014675 = false := by
  change scan (hit4) (11409761 :: downCost.drop 3) 2 52742673 11014675 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 3) 2 52742673 11014675
    (by decide) (by decide) down4Chunk175 down4Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk178 : scan (hit4) (downCost.drop 1) 3 63757348 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 2) 3 63757348 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 2) 3 63757348 0
    (by decide) (by decide) down4Chunk152 down4Chunk177

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk179 : scan (hit4) (downCost.drop 14) 2 53564494 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk180 : scan (hit4) (downCost.drop 14) 1 34032541 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk181 : scan (hit4) (downCost.drop 13) 2 53564494 10192854 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 53564494 10192854 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 53564494 10192854
    (by decide) (by decide) down4Chunk179 down4Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk182 : scan (hit4) (downCost.drop 13) 1 34332060 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk183 : scan (hit4) (downCost.drop 12) 2 53564494 10192854 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 53564494 10192854 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 53564494 10192854
    (by decide) (by decide) down4Chunk181 down4Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk184 : scan (hit4) (downCost.drop 12) 1 34823513 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk185 : scan (hit4) (downCost.drop 11) 2 53564494 10192854 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 53564494 10192854 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 53564494 10192854
    (by decide) (by decide) down4Chunk183 down4Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk186 : scan (hit4) (downCost.drop 11) 1 35368849 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk187 : scan (hit4) (downCost.drop 10) 2 53564494 10192854 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 53564494 10192854 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 53564494 10192854
    (by decide) (by decide) down4Chunk185 down4Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk188 : scan (hit4) (downCost.drop 10) 1 35563255 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk189 : scan (hit4) (downCost.drop 9) 2 53564494 10192854 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 53564494 10192854 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 53564494 10192854
    (by decide) (by decide) down4Chunk187 down4Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk190 : scan (hit4) (downCost.drop 9) 1 36636506 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk191 : scan (hit4) (downCost.drop 8) 2 53564494 10192854 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 53564494 10192854 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 53564494 10192854
    (by decide) (by decide) down4Chunk189 down4Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk192 : scan (hit4) (downCost.drop 8) 1 36872442 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk193 : scan (hit4) (downCost.drop 7) 2 53564494 10192854 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 53564494 10192854 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 53564494 10192854
    (by decide) (by decide) down4Chunk191 down4Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk194 : scan (hit4) (downCost.drop 7) 1 37366819 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk195 : scan (hit4) (downCost.drop 6) 2 53564494 10192854 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 53564494 10192854 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 53564494 10192854
    (by decide) (by decide) down4Chunk193 down4Chunk194

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk196 : scan (hit4) (downCost.drop 6) 1 37625572 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk197 : scan (hit4) (downCost.drop 5) 2 53564494 10192854 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 53564494 10192854 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 53564494 10192854
    (by decide) (by decide) down4Chunk195 down4Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk198 : scan (hit4) (downCost.drop 5) 1 39350073 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk199 : scan (hit4) (downCost.drop 4) 2 53564494 10192854 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 2 53564494 10192854 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 2 53564494 10192854
    (by decide) (by decide) down4Chunk197 down4Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk200 : scan (hit4) (downCost.drop 4) 1 41395298 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk201 : scan (hit4) (downCost.drop 3) 2 53564494 10192854 = false := by
  change scan (hit4) (12169196 :: downCost.drop 4) 2 53564494 10192854 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 4) 2 53564494 10192854
    (by decide) (by decide) down4Chunk199 down4Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk202 : scan (hit4) (downCost.drop 3) 1 42154733 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk203 : scan (hit4) (downCost.drop 2) 2 53564494 10192854 = false := by
  change scan (hit4) (11409761 :: downCost.drop 3) 2 53564494 10192854 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 3) 2 53564494 10192854
    (by decide) (by decide) down4Chunk201 down4Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk204 : scan (hit4) (downCost.drop 2) 1 42549819 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk205 : scan (hit4) (downCost.drop 1) 2 53564494 10192854 = false := by
  change scan (hit4) (11014675 :: downCost.drop 2) 2 53564494 10192854 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 2) 2 53564494 10192854
    (by decide) (by decide) down4Chunk203 down4Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 63757348 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 1) 3 63757348 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 1) 3 63757348 0
    (by decide) (by decide) down4Chunk178 down4Chunk205

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 247939684 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 247939684 81807997 3 4 32617290 18050649 downCost upCost queries hit4 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 := SparseExchangePoints.answer
