import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 245652804+84094877 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 27909125 then (if q < 21992450 then (if q < 19446833 then (if q < 18341661 then (if q < 17884918 then (if q < 17573352 then (if q < 17375734 then (if q < 17357276 then (if q < 17329273 then (if q < 17326608 then (q == 17301339) else (q == 17326608)) else (if q < 17331482 then (q == 17329273) else (if q < 17332214 then (q == 17331482) else (q == 17332214)))) else (if q < 17363024 then (if q < 17360083 then (q == 17357276) else (q == 17360083)) else (if q < 17364813 then (q == 17363024) else (if q < 17373512 then (q == 17364813) else (q == 17373512))))) else (if q < 17453411 then (if q < 17393676 then (if q < 17376122 then (q == 17375734) else (q == 17376122)) else (if q < 17440916 then (q == 17393676) else (if q < 17448300 then (q == 17440916) else (q == 17448300)))) else (if q < 17526977 then (if q < 17466242 then (q == 17453411) else (if q < 17471726 then (q == 17466242) else (q == 17471726))) else (if q < 17529587 then (q == 17526977) else (if q < 17557734 then (q == 17529587) else (q == 17557734)))))) else (if q < 17701430 then (if q < 17622540 then (if q < 17588544 then (if q < 17575676 then (q == 17573352) else (q == 17575676)) else (if q < 17606486 then (q == 17588544) else (if q < 17606876 then (q == 17606486) else (q == 17606876)))) else (if q < 17629666 then (if q < 17625481 then (q == 17622540) else (q == 17625481)) else (if q < 17658331 then (q == 17629666) else (if q < 17690373 then (q == 17658331) else (q == 17690373))))) else (if q < 17801813 then (if q < 17726817 then (if q < 17713189 then (q == 17701430) else (q == 17713189)) else (if q < 17734183 then (q == 17726817) else (if q < 17758714 then (q == 17734183) else (q == 17758714)))) else (if q < 17853433 then (if q < 17822623 then (q == 17801813) else (if q < 17851001 then (q == 17822623) else (q == 17851001))) else (if q < 17858672 then (q == 17853433) else (if q < 17868943 then (q == 17858672) else (q == 17868943))))))) else (if q < 18107618 then (if q < 17983891 then (if q < 17912179 then (if q < 17887528 then (if q < 17886792 then (q == 17884918) else (q == 17886792)) else (if q < 17888940 then (q == 17887528) else (if q < 17901771 then (q == 17888940) else (q == 17901771)))) else (if q < 17967374 then (if q < 17955278 then (q == 17912179) else (q == 17955278)) else (if q < 17968106 then (q == 17967374) else (if q < 17970315 then (q == 17968106) else (q == 17970315))))) else (if q < 18011205 then (if q < 17998153 then (if q < 17997497 then (q == 17983891) else (q == 17997497)) else (if q < 17998916 then (q == 17998153) else (if q < 18006196 then (q == 17998916) else (q == 18006196)))) else (if q < 18076808 then (if q < 18042015 then (q == 18011205) else (if q < 18042405 then (q == 18042015) else (q == 18042405))) else (if q < 18079749 then (q == 18076808) else (if q < 18107587 then (q == 18079749) else (q == 18107587)))))) else (if q < 18234657 then (if q < 18138397 then (if q < 18115890 then (if q < 18110559 then (q == 18107618) else (q == 18110559)) else (if q < 18123014 then (q == 18115890) else (if q < 18123657 then (q == 18123014) else (q == 18123657)))) else (if q < 18159661 then (if q < 18141114 then (q == 18138397) else (if q < 18141159 then (q == 18141114) else (q == 18141159))) else (if q < 18194243 then (q == 18159661) else (if q < 18232227 then (q == 18194243) else (q == 18232227))))) else (if q < 18277122 then (if q < 18259740 then (if q < 18250548 then (q == 18234657) else (q == 18250548)) else (if q < 18261373 then (q == 18259740) else (if q < 18276479 then (q == 18261373) else (q == 18276479)))) else (if q < 18304472 then (if q < 18281358 then (q == 18277122) else (if q < 18303456 then (q == 18281358) else (q == 18303456))) else (if q < 18320887 then (q == 18304472) else (if q < 18341544 then (q == 18320887) else (q == 18341544)))))))) else (if q < 18870549 then (if q < 18634928 then (if q < 18448965 then (if q < 18377201 then (if q < 18370075 then (if q < 18347708 then (q == 18341661) else (q == 18347708)) else (if q < 18372471 then (q == 18370075) else (if q < 18373016 then (q == 18372471) else (q == 18373016)))) else (if q < 18400854 then (if q < 18388122 then (q == 18377201) else (q == 18388122)) else (if q < 18412890 then (q == 18400854) else (if q < 18443700 then (q == 18412890) else (q == 18443700))))) else (if q < 18481788 then (if q < 18460724 then (if q < 18450978 then (q == 18448965) else (q == 18450978)) else (if q < 18474300 then (q == 18460724) else (if q < 18474352 then (q == 18474300) else (q == 18474352)))) else (if q < 18559186 then (if q < 18543815 then (q == 18481788) else (if q < 18551589 then (q == 18543815) else (q == 18551589))) else (if q < 18570158 then (q == 18559186) else (if q < 18600968 then (q == 18570158) else (q == 18600968)))))) else (if q < 18745688 then (if q < 18702761 then (if q < 18645029 then (if q < 18636475 then (q == 18634928) else (q == 18636475)) else (if q < 18649306 then (q == 18645029) else (if q < 18688128 then (q == 18649306) else (q == 18688128)))) else (if q < 18712651 then (if q < 18706157 then (q == 18702761) else (q == 18706157)) else (if q < 18731426 then (q == 18712651) else (if q < 18744245 then (q == 18731426) else (q == 18744245))))) else (if q < 18798494 then (if q < 18758740 then (if q < 18753731 then (q == 18745688) else (q == 18753731)) else (if q < 18789550 then (q == 18758740) else (if q < 18789940 then (q == 18789550) else (q == 18789940)))) else (if q < 18841593 then (if q < 18812730 then (q == 18798494) else (if q < 18821429 then (q == 18812730) else (q == 18821429))) else (if q < 18855122 then (q == 18841593) else (if q < 18863425 then (q == 18855122) else (q == 18863425))))))) else (if q < 19120006 then (if q < 18980494 then (if q < 18907196 then (if q < 18885932 then (if q < 18871060 then (q == 18870549) else (q == 18871060)) else (if q < 18890661 then (q == 18885932) else (if q < 18901328 then (q == 18890661) else (q == 18901328)))) else (if q < 18974894 then (if q < 18914159 then (q == 18907196) else (q == 18914159)) else (if q < 18978170 then (q == 18974894) else (if q < 18979762 then (q == 18978170) else (q == 18979762))))) else (if q < 19024014 then (if q < 19009885 then (if q < 19007275 then (q == 18980494) else (q == 19007275)) else (if q < 19011304 then (q == 19009885) else (if q < 19023593 then (q == 19011304) else (q == 19023593)))) else (if q < 19054793 then (if q < 19052007 then (q == 19024014) else (if q < 19054403 then (q == 19052007) else (q == 19054403))) else (if q < 19089196 then (q == 19054793) else (if q < 19106248 then (q == 19089196) else (q == 19106248)))))) else (if q < 19319660 then (if q < 19221192 then (if q < 19148389 then (if q < 19131635 then (q == 19120006) else (q == 19131635)) else (if q < 19206631 then (q == 19148389) else (if q < 19210226 then (q == 19206631) else (q == 19210226)))) else (if q < 19273761 then (if q < 19221835 then (q == 19221192) else (if q < 19263516 then (q == 19221835) else (q == 19263516))) else (if q < 19306589 then (q == 19273761) else (if q < 19316860 then (q == 19306589) else (q == 19316860))))) else (if q < 19382463 then (if q < 19332835 then (if q < 19324020 then (q == 19319660) else (q == 19324020)) else (if q < 19350470 then (q == 19332835) else (if q < 19360096 then (q == 19350470) else (q == 19360096)))) else (if q < 19420402 then (if q < 19415291 then (q == 19382463) else (if q < 19416023 then (q == 19415291) else (q == 19416023))) else (if q < 19433233 then (q == 19420402) else (if q < 19435663 then (q == 19433233) else (q == 19435663))))))))) else (if q < 20728838 then (if q < 20018075 then (if q < 19768804 then (if q < 19589128 then (if q < 19568964 then (if q < 19524725 then (if q < 19477485 then (q == 19446833) else (q == 19477485)) else (if q < 19542667 then (q == 19524725) else (if q < 19555535 then (q == 19542667) else (q == 19555535)))) else (if q < 19573477 then (if q < 19571574 then (q == 19568964) else (q == 19571574)) else (if q < 19573867 then (q == 19573477) else (if q < 19589076 then (q == 19573867) else (q == 19589076))))) else (if q < 19661694 then (if q < 19612927 then (if q < 19596657 then (q == 19589128) else (q == 19596657)) else (if q < 19638196 then (q == 19612927) else (if q < 19648863 then (q == 19638196) else (q == 19648863)))) else (if q < 19722429 then (if q < 19673946 then (q == 19661694) else (if q < 19709290 then (q == 19673946) else (q == 19709290))) else (if q < 19725039 then (q == 19722429) else (if q < 19725705 then (q == 19725039) else (q == 19725705)))))) else (if q < 19879170 then (if q < 19802328 then (if q < 19789461 then (if q < 19771128 then (q == 19768804) else (q == 19771128)) else (if q < 19796998 then (q == 19789461) else (if q < 19801938 then (q == 19796998) else (q == 19801938)))) else (if q < 19825118 then (if q < 19817992 then (q == 19802328) else (q == 19817992)) else (if q < 19835934 then (q == 19825118) else (if q < 19853783 then (q == 19835934) else (q == 19853783))))) else (if q < 19929705 then (if q < 19906432 then (if q < 19898895 then (q == 19879170) else (q == 19898895)) else (if q < 19908641 then (q == 19906432) else (if q < 19922269 then (q == 19908641) else (q == 19922269)))) else (if q < 19971337 then (if q < 19937242 then (q == 19929705) else (if q < 19968727 then (q == 19937242) else (q == 19968727))) else (if q < 19999506 then (q == 19971337) else (if q < 20013018 then (q == 19999506) else (q == 20013018))))))) else (if q < 20343549 then (if q < 20201648 then (if q < 20092946 then (if q < 20054124 then (if q < 20048885 then (q == 20018075) else (q == 20048885)) else (if q < 20064395 then (q == 20054124) else (if q < 20090005 then (q == 20064395) else (q == 20090005)))) else (if q < 20192162 then (if q < 20163558 then (q == 20092946) else (q == 20163558)) else (if q < 20194368 then (q == 20192162) else (if q < 20199699 then (q == 20194368) else (q == 20199699))))) else (if q < 20246411 then (if q < 20224968 then (if q < 20217431 then (q == 20201648) else (q == 20217431)) else (if q < 20233580 then (q == 20224968) else (if q < 20243470 then (q == 20233580) else (q == 20243470)))) else (if q < 20318977 then (if q < 20311342 then (q == 20246411) else (if q < 20318466 then (q == 20311342) else (q == 20318466))) else (if q < 20336408 then (q == 20318977) else (if q < 20336611 then (q == 20336408) else (q == 20336611)))))) else (if q < 20537113 then (if q < 20455192 then (if q < 20355113 then (if q < 20344192 then (q == 20343549) else (q == 20344192)) else (if q < 20427679 then (q == 20355113) else (if q < 20428411 then (q == 20427679) else (q == 20428411)))) else (if q < 20471931 then (if q < 20456825 then (q == 20455192) else (if q < 20459221 then (q == 20456825) else (q == 20459221))) else (if q < 20489873 then (q == 20471931) else (if q < 20536996 then (q == 20489873) else (q == 20536996))))) else (if q < 20653967 then (if q < 20567923 then (if q < 20544533 then (q == 20537113) else (q == 20544533)) else (if q < 20583355 then (q == 20567923) else (if q < 20646430 then (q == 20583355) else (q == 20646430)))) else (if q < 20684777 then (if q < 20669752 then (q == 20653967) else (if q < 20677240 then (q == 20669752) else (q == 20677240))) else (if q < 20711433 then (q == 20684777) else (if q < 20721678 then (q == 20711433) else (q == 20721678)))))))) else (if q < 21255858 then (if q < 20981115 then (if q < 20857652 then (if q < 20809386 then (if q < 20747041 then (if q < 20736820 then (q == 20728838) else (q == 20736820)) else (if q < 20760553 then (q == 20747041) else (if q < 20771937 then (q == 20760553) else (q == 20771937)))) else (if q < 20837540 then (if q < 20830380 then (q == 20809386) else (q == 20830380)) else (if q < 20838051 then (q == 20837540) else (if q < 20840481 then (q == 20838051) else (q == 20840481))))) else (if q < 20925402 then (if q < 20881150 then (if q < 20868319 then (q == 20857652) else (q == 20868319)) else (if q < 20882303 then (q == 20881150) else (if q < 20918820 then (q == 20882303) else (q == 20918820)))) else (if q < 20947485 then (if q < 20939697 then (q == 20925402) else (if q < 20947234 then (q == 20939697) else (q == 20947234))) else (if q < 20949630 then (q == 20947485) else (if q < 20978295 then (q == 20949630) else (q == 20978295)))))) else (if q < 21102393 then (if q < 21021394 then (if q < 20991005 then (if q < 20990584 then (q == 20981115) else (q == 20990584)) else (if q < 20993946 then (q == 20991005) else (if q < 21011280 then (q == 20993946) else (q == 21011280)))) else (if q < 21086113 then (if q < 21021784 then (q == 21021394) else (if q < 21066512 then (q == 21021784) else (q == 21066512))) else (if q < 21091084 then (q == 21086113) else (if q < 21093694 then (q == 21091084) else (q == 21093694))))) else (if q < 21177217 then (if q < 21164745 then (if q < 21121863 then (q == 21102393) else (q == 21121863)) else (if q < 21173622 then (q == 21164745) else (if q < 21175946 then (q == 21173622) else (q == 21175946)))) else (if q < 21212087 then (if q < 21206756 then (q == 21177217) else (if q < 21211710 then (q == 21206756) else (q == 21211710))) else (if q < 21237356 then (q == 21212087) else (if q < 21240752 then (q == 21237356) else (q == 21240752))))))) else (if q < 21605187 then (if q < 21416644 then (if q < 21330890 then (if q < 21286651 then (if q < 21283851 then (q == 21255858) else (q == 21283851)) else (if q < 21317461 then (q == 21286651) else (if q < 21327087 then (q == 21317461) else (q == 21327087)))) else (if q < 21347325 then (if q < 21339788 then (q == 21330890) else (q == 21339788)) else (if q < 21355937 then (q == 21347325) else (if q < 21365175 then (q == 21355937) else (q == 21365175))))) else (if q < 21484355 then (if q < 21439460 then (if q < 21434586 then (q == 21416644) else (q == 21434586)) else (if q < 21458968 then (q == 21439460) else (if q < 21469213 then (q == 21458968) else (q == 21469213)))) else (if q < 21556921 then (if q < 21519472 then (q == 21484355) else (if q < 21548894 then (q == 21519472) else (q == 21548894))) else (if q < 21579704 then (q == 21556921) else (if q < 21579918 then (q == 21579704) else (q == 21579918)))))) else (if q < 21784325 then (if q < 21672937 then (if q < 21628685 then (if q < 21615854 then (q == 21605187) else (q == 21615854)) else (if q < 21666355 then (q == 21628685) else (if q < 21672885 then (q == 21666355) else (q == 21672885)))) else (if q < 21741226 then (if q < 21697165 then (q == 21672937) else (if q < 21738119 then (q == 21697165) else (q == 21738119))) else (if q < 21768929 then (q == 21741226) else (if q < 21769319 then (q == 21768929) else (q == 21769319))))) else (if q < 21869398 then (if q < 21842161 then (if q < 21792109 then (q == 21784325) else (q == 21792109)) else (if q < 21849928 then (q == 21842161) else (if q < 21867430 then (q == 21849928) else (q == 21867430)))) else (if q < 21937790 then (if q < 21870040 then (q == 21869398) else (if q < 21894691 then (q == 21870040) else (q == 21894691))) else (if q < 21959622 then (q == 21937790) else (if q < 21980009 then (q == 21959622) else (q == 21980009)))))))))) else (if q < 24778932 then (if q < 23436204 then (if q < 22688669 then (if q < 22359713 then (if q < 22200571 then (if q < 22103472 then (if q < 22031386 then (if q < 22003393 then (q == 21992450) else (q == 22003393)) else (if q < 22080392 then (q == 22031386) else (if q < 22101884 then (q == 22080392) else (q == 22101884)))) else (if q < 22176755 then (if q < 22132694 then (q == 22103472) else (q == 22132694)) else (if q < 22186995 then (q == 22176755) else (if q < 22189605 then (q == 22186995) else (q == 22189605))))) else (if q < 22296429 then (if q < 22233857 then (if q < 22208470 then (q == 22200571) else (q == 22208470)) else (if q < 22285457 then (q == 22233857) else (if q < 22285968 then (q == 22285457) else (q == 22285968)))) else (if q < 22327239 then (if q < 22299039 then (q == 22296429) else (if q < 22303399 then (q == 22299039) else (q == 22303399))) else (if q < 22329849 then (q == 22327239) else (if q < 22330220 then (q == 22329849) else (q == 22330220)))))) else (if q < 22539001 then (if q < 22429032 then (if q < 22395402 then (if q < 22395151 then (q == 22359713) else (q == 22395151)) else (if q < 22420420 then (q == 22395402) else (if q < 22426212 then (q == 22420420) else (q == 22426212)))) else (if q < 22443236 then (if q < 22438922 then (q == 22429032) else (q == 22438922)) else (if q < 22456864 then (q == 22443236) else (if q < 22531860 then (q == 22456864) else (q == 22531860))))) else (if q < 22592306 then (if q < 22556943 then (if q < 22552670 then (q == 22539001) else (q == 22552670)) else (if q < 22583480 then (q == 22556943) else (if q < 22589696 then (q == 22583480) else (q == 22589696)))) else (if q < 22667164 then (if q < 22617575 then (q == 22592306) else (if q < 22659627 then (q == 22617575) else (q == 22659627))) else (if q < 22685273 then (q == 22667164) else (if q < 22685325 then (q == 22685273) else (q == 22685325))))))) else (if q < 23033503 then (if q < 22882503 then (if q < 22813092 then (if q < 22776377 then (if q < 22727544 then (q == 22688669) else (q == 22727544)) else (if q < 22778807 then (q == 22776377) else (if q < 22795242 then (q == 22778807) else (q == 22795242)))) else (if q < 22839404 then (if q < 22820629 then (q == 22813092) else (q == 22820629)) else (if q < 22845937 then (q == 22839404) else (if q < 22853666 then (q == 22845937) else (q == 22853666))))) else (if q < 22948106 then (if q < 22916621 then (if q < 22885811 then (q == 22882503) else (q == 22885811)) else (if q < 22924290 then (q == 22916621) else (if q < 22932272 then (q == 22924290) else (q == 22932272)))) else (if q < 22992397 then (if q < 22963100 then (q == 22948106) else (if q < 22989787 then (q == 22963100) else (q == 22989787))) else (if q < 22993910 then (q == 22992397) else (if q < 23004838 then (q == 22993910) else (q == 23004838)))))) else (if q < 23256367 then (if q < 23145082 then (if q < 23077755 then (if q < 23053104 then (q == 23033503) else (q == 23053104)) else (if q < 23114272 then (q == 23077755) else (if q < 23142937 then (q == 23114272) else (q == 23142937)))) else (if q < 23189143 then (if q < 23173747 then (q == 23145082) else (if q < 23179078 then (q == 23173747) else (q == 23179078))) else (if q < 23192738 then (q == 23189143) else (if q < 23204347 then (q == 23192738) else (q == 23204347))))) else (if q < 23332982 then (if q < 23302172 then (if q < 23297845 then (q == 23256367) else (q == 23297845)) else (if q < 23315347 then (q == 23302172) else (if q < 23322928 then (q == 23315347) else (q == 23322928)))) else (if q < 23407539 then (if q < 23342608 then (q == 23332982) else (if q < 23407162 then (q == 23342608) else (q == 23407162))) else (if q < 23414699 then (q == 23407539) else (if q < 23432808 then (q == 23414699) else (q == 23432808)))))))) else (if q < 24090143 then (if q < 23807630 then (if q < 23632703 then (if q < 23551389 then (if q < 23523269 then (if q < 23451310 then (q == 23436204) else (q == 23451310)) else (if q < 23523912 then (q == 23523269) else (if q < 23542777 then (q == 23523912) else (q == 23542777)))) else (if q < 23568164 then (if q < 23560627 then (q == 23551389) else (q == 23560627)) else (if q < 23595439 then (q == 23568164) else (if q < 23630038 then (q == 23595439) else (q == 23630038))))) else (if q < 23679552 then (if q < 23634912 then (if q < 23633346 then (q == 23632703) else (q == 23633346)) else (if q < 23663513 then (q == 23634912) else (if q < 23664156 then (q == 23663513) else (q == 23664156)))) else (if q < 23744346 then (if q < 23708217 then (q == 23679552) else (if q < 23739932 then (q == 23708217) else (q == 23739932))) else (if q < 23751316 then (q == 23744346) else (if q < 23775156 then (q == 23751316) else (q == 23775156)))))) else (if q < 23961761 then (if q < 23925970 then (if q < 23861682 then (if q < 23833017 then (q == 23807630) else (q == 23833017)) else (if q < 23891153 then (q == 23861682) else (if q < 23904781 then (q == 23891153) else (q == 23904781)))) else (if q < 23940273 then (if q < 23926613 then (q == 23925970) else (if q < 23936678 then (q == 23926613) else (q == 23936678))) else (if q < 23951239 then (q == 23940273) else (if q < 23953849 then (q == 23951239) else (q == 23953849))))) else (if q < 24047383 then (if q < 24004860 then (if q < 24000587 then (q == 23961761) else (q == 24000587)) else (if q < 24031397 then (q == 24004860) else (if q < 24037613 then (q == 24031397) else (q == 24037613)))) else (if q < 24065492 then (if q < 24049707 then (q == 24047383) else (if q < 24062882 then (q == 24049707) else (q == 24062882))) else (if q < 24070463 then (q == 24065492) else (if q < 24080517 then (q == 24070463) else (q == 24080517))))))) else (if q < 24498851 then (if q < 24342974 then (if q < 24287321 then (if q < 24200848 then (if q < 24175461 then (q == 24090143) else (q == 24175461)) else (if q < 24270804 then (q == 24200848) else (if q < 24273414 then (q == 24270804) else (q == 24273414)))) else (if q < 24301583 then (if q < 24293854 then (q == 24287321) else (q == 24293854)) else (if q < 24309626 then (q == 24301583) else (if q < 24326704 then (q == 24309626) else (q == 24326704))))) else (if q < 24411048 then (if q < 24382848 then (if q < 24380238 then (q == 24342974) else (q == 24380238)) else (if q < 24396023 then (q == 24382848) else (if q < 24411017 then (q == 24396023) else (q == 24411017)))) else (if q < 24437704 then (if q < 24413658 then (q == 24411048) else (if q < 24427087 then (q == 24413658) else (q == 24427087))) else (if q < 24441827 then (q == 24437704) else (if q < 24463091 then (q == 24441827) else (q == 24463091)))))) else (if q < 24652316 then (if q < 24580552 then (if q < 24527045 then (if q < 24519508 then (q == 24498851) else (q == 24519508)) else (if q < 24535657 then (q == 24527045) else (if q < 24555165 then (q == 24535657) else (q == 24555165)))) else (if q < 24638688 then (if q < 24628942 then (q == 24580552) else (if q < 24636479 then (q == 24628942) else (q == 24636479))) else (if q < 24645091 then (q == 24638688) else (if q < 24652264 then (q == 24645091) else (q == 24652264))))) else (if q < 24676115 then (if q < 24667289 then (if q < 24659752 then (q == 24652316) else (q == 24659752)) else (if q < 24673505 then (q == 24667289) else (if q < 24675901 then (q == 24673505) else (q == 24675901)))) else (if q < 24729553 then (if q < 24701384 then (q == 24676115) else (if q < 24704284 then (q == 24701384) else (q == 24704284))) else (if q < 24748122 then (q == 24729553) else (if q < 24752395 then (q == 24748122) else (q == 24752395))))))))) else (if q < 26309965 then (if q < 25539433 then (if q < 25187849 then (if q < 25049118 then (if q < 24963627 then (if q < 24922209 then (if q < 24862616 then (q == 24778932) else (q == 24862616)) else (if q < 24929746 then (q == 24922209) else (if q < 24938358 then (q == 24929746) else (q == 24938358)))) else (if q < 25016081 then (if q < 24971829 then (q == 24963627) else (q == 24971829)) else (if q < 25034856 then (q == 25016081) else (if q < 25041389 then (q == 25034856) else (q == 25041389))))) else (if q < 25081263 then (if q < 25059771 then (if q < 25057161 then (q == 25049118) else (q == 25057161)) else (if q < 25073596 then (q == 25059771) else (if q < 25076206 then (q == 25073596) else (q == 25076206)))) else (if q < 25158552 then (if q < 25112073 then (q == 25081263) else (if q < 25156134 then (q == 25112073) else (q == 25156134))) else (if q < 25159729 then (q == 25158552) else (if q < 25185239 then (q == 25159729) else (q == 25185239)))))) else (if q < 25388190 then (if q < 25283192 then (if q < 25210626 then (if q < 25189362 then (q == 25187849) else (q == 25189362)) else (if q < 25213236 then (q == 25210626) else (if q < 25269163 then (q == 25213236) else (q == 25269163)))) else (if q < 25309599 then (if q < 25299973 then (q == 25283192) else (q == 25299973)) else (if q < 25313402 then (q == 25309599) else (if q < 25374530 then (q == 25313402) else (q == 25374530))))) else (if q < 25423436 then (if q < 25399156 then (if q < 25392626 then (q == 25388190) else (q == 25392626)) else (if q < 25399799 then (q == 25399156) else (if q < 25409678 then (q == 25399799) else (q == 25409678)))) else (if q < 25497624 then (if q < 25451819 then (q == 25423436) else (if q < 25466867 then (q == 25451819) else (q == 25466867))) else (if q < 25518380 then (q == 25497624) else (if q < 25528434 then (q == 25518380) else (q == 25528434))))))) else (if q < 25907264 then (if q < 25790891 then (if q < 25685893 then (if q < 25646543 then (if q < 25562430 then (q == 25539433) else (q == 25562430)) else (if q < 25648867 then (q == 25646543) else (if q < 25679677 then (q == 25648867) else (q == 25679677)))) else (if q < 25723832 then (if q < 25718721 then (q == 25685893) else (q == 25718721)) else (if q < 25736663 then (q == 25723832) else (if q < 25774621 then (q == 25736663) else (q == 25774621))))) else (if q < 25851910 then (if q < 25823741 then (if q < 25800008 then (q == 25790891) else (q == 25800008)) else (if q < 25828155 then (q == 25823741) else (if q < 25846097 then (q == 25828155) else (q == 25846097)))) else (if q < 25876907 then (if q < 25858965 then (q == 25851910) else (if q < 25875004 then (q == 25858965) else (q == 25875004))) else (if q < 25877297 then (q == 25876907) else (if q < 25903669 then (q == 25877297) else (q == 25903669)))))) else (if q < 26121422 then (if q < 26047508 then (if q < 25974962 then (if q < 25942134 then (q == 25907264) else (q == 25942134)) else (if q < 26016698 then (q == 25974962) else (if q < 26028469 then (q == 26016698) else (q == 26028469)))) else (if q < 26084396 then (if q < 26057134 then (q == 26047508) else (if q < 26062904 then (q == 26057134) else (q == 26062904))) else (if q < 26085984 then (q == 26084396) else (if q < 26115206 then (q == 26085984) else (q == 26115206))))) else (if q < 26169507 then (if q < 26146691 then (if q < 26139364 then (q == 26121422) else (q == 26139364)) else (if q < 26149301 then (q == 26146691) else (if q < 26157213 then (q == 26149301) else (q == 26157213)))) else (if q < 26278941 then (if q < 26172117 then (q == 26169507) else (if q < 26216369 then (q == 26172117) else (q == 26216369))) else (if q < 26281551 then (q == 26278941) else (if q < 26309751 then (q == 26281551) else (q == 26309751)))))))) else (if q < 27184580 then (if q < 26831931 then (if q < 26546900 then (if q < 26411544 then (if q < 26377663 then (if q < 26312361 then (q == 26309965) else (q == 26312361)) else (if q < 26393435 then (q == 26377663) else (if q < 26394078 then (q == 26393435) else (q == 26394078)))) else (if q < 26505078 then (if q < 26502648 then (q == 26411544) else (q == 26502648)) else (if q < 26521513 then (q == 26505078) else (if q < 26522156 then (q == 26521513) else (q == 26522156))))) else (if q < 26642892 then (if q < 26572208 then (if q < 26547543 then (q == 26546900) else (q == 26547543)) else (if q < 26574818 then (q == 26572208) else (if q < 26612082 then (q == 26574818) else (q == 26612082)))) else (if q < 26731109 then (if q < 26658543 then (q == 26642892) else (if q < 26722497 then (q == 26658543) else (q == 26722497))) else (if q < 26761319 then (q == 26731109) else (if q < 26810439 then (q == 26761319) else (q == 26810439)))))) else (if q < 27059896 then (if q < 26914784 then (if q < 26862741 then (if q < 26840543 then (q == 26831931) else (q == 26840543)) else (if q < 26871353 then (q == 26862741) else (if q < 26905349 then (q == 26871353) else (q == 26905349)))) else (if q < 26963904 then (if q < 26919652 then (q == 26914784) else (if q < 26930618 then (q == 26919652) else (q == 26930618))) else (if q < 26987350 then (q == 26963904) else (if q < 27029086 then (q == 26987350) else (q == 27029086))))) else (if q < 27140970 then (if q < 27125198 then (if q < 27096784 then (q == 27059896) else (q == 27096784)) else (if q < 27127594 then (q == 27125198) else (if q < 27133810 then (q == 27127594) else (q == 27133810)))) else (if q < 27159079 then (if q < 27141481 then (q == 27140970) else (if q < 27143580 then (q == 27141481) else (q == 27143580))) else (if q < 27161082 then (q == 27159079) else (if q < 27171749 then (q == 27161082) else (q == 27171749))))))) else (if q < 27506424 then (if q < 27324824 then (if q < 27281725 then (if q < 27250915 then (if q < 27250183 then (q == 27184580) else (q == 27250183)) else (if q < 27269048 then (q == 27250915) else (if q < 27271658 then (q == 27269048) else (q == 27271658)))) else (if q < 27294435 then (if q < 27294014 then (q == 27281725) else (q == 27294014)) else (if q < 27297045 then (q == 27294435) else (if q < 27322353 then (q == 27297045) else (q == 27322353))))) else (if q < 27390051 then (if q < 27355181 then (if q < 27325214 then (q == 27324824) else (q == 27325214)) else (if q < 27359617 then (q == 27355181) else (if q < 27389674 then (q == 27359617) else (q == 27389674)))) else (if q < 27405823 then (if q < 27390427 then (q == 27390051) else (if q < 27397211 then (q == 27390427) else (q == 27397211))) else (if q < 27464615 then (q == 27405823) else (if q < 27495425 then (q == 27464615) else (q == 27495425)))))) else (if q < 27646668 then (if q < 27550676 then (if q < 27533901 then (if q < 27508854 then (q == 27506424) else (q == 27508854)) else (if q < 27543139 then (q == 27533901) else (if q < 27544182 then (q == 27543139) else (q == 27544182)))) else (if q < 27612550 then (if q < 27559288 then (q == 27550676) else (if q < 27587281 then (q == 27559288) else (q == 27587281))) else (if q < 27615858 then (q == 27612550) else (if q < 27617424 then (q == 27615858) else (q == 27617424))))) else (if q < 27757668 then (if q < 27662319 then (if q < 27652884 then (q == 27646668) else (q == 27652884)) else (if q < 27726858 then (q == 27662319) else (if q < 27734885 then (q == 27726858) else (q == 27734885)))) else (if q < 27844319 then (if q < 27757882 then (q == 27757668) else (if q < 27841995 then (q == 27757882) else (q == 27841995))) else (if q < 27875129 then (q == 27844319) else (if q < 27908617 then (q == 27875129) else (q == 27908617))))))))))) else (if q < 36954317 then (if q < 31721731 then (if q < 29500892 then (if q < 28729642 then (if q < 28362750 then (if q < 28137586 then (if q < 28029895 then (if q < 27932115 then (if q < 27919284 then (q == 27909125) else (q == 27919284)) else (if q < 27995460 then (q == 27932115) else (if q < 28020125 then (q == 27995460) else (q == 28020125)))) else (if q < 28052975 then (if q < 28041549 then (q == 28029895) else (q == 28041549)) else (if q < 28072359 then (q == 28052975) else (if q < 28072749 then (q == 28072359) else (q == 28072749))))) else (if q < 28255926 then (if q < 28173470 then (if q < 28153358 then (q == 28137586) else (q == 28153358)) else (if q < 28183360 then (q == 28173470) else (if q < 28253316 then (q == 28183360) else (q == 28253316)))) else (if q < 28283439 then (if q < 28258356 then (q == 28255926) else (if q < 28281436 then (q == 28258356) else (q == 28281436))) else (if q < 28306823 then (q == 28283439) else (if q < 28334816 then (q == 28306823) else (q == 28334816)))))) else (if q < 28477003 then (if q < 28393560 then (if q < 28365360 then (if q < 28364959 then (q == 28362750) else (q == 28364959)) else (if q < 28367569 then (q == 28365360) else (if q < 28378535 then (q == 28367569) else (q == 28378535)))) else (if q < 28409599 then (if q < 28396170 then (q == 28393560) else (q == 28396170)) else (if q < 28411821 then (q == 28409599) else (if q < 28474393 then (q == 28411821) else (q == 28474393))))) else (if q < 28589398 then (if q < 28507813 then (if q < 28505203 then (q == 28477003) else (q == 28505203)) else (if q < 28563064 then (q == 28507813) else (if q < 28588887 then (q == 28563064) else (q == 28588887)))) else (if q < 28658627 then (if q < 28606829 then (q == 28589398) else (if q < 28656017 then (q == 28606829) else (q == 28656017))) else (if q < 28698100 then (q == 28658627) else (if q < 28698832 then (q == 28698100) else (q == 28698832))))))) else (if q < 29063775 then (if q < 28921005 then (if q < 28770270 then (if q < 28742352 then (if q < 28734907 then (q == 28729642) else (q == 28734907)) else (if q < 28760294 then (q == 28742352) else (if q < 28767660 then (q == 28760294) else (q == 28767660)))) else (if q < 28807534 then (if q < 28777430 then (q == 28770270) else (q == 28777430)) else (if q < 28838344 then (q == 28807534) else (if q < 28845128 then (q == 28838344) else (q == 28845128))))) else (if q < 29003461 then (if q < 28954341 then (if q < 28930895 then (q == 28921005) else (q == 28930895)) else (if q < 28992099 then (q == 28954341) else (if q < 28998593 then (q == 28992099) else (q == 28998593)))) else (if q < 29031630 then (if q < 29017368 then (q == 29003461) else (if q < 29030974 then (q == 29017368) else (q == 29030974))) else (if q < 29039673 then (q == 29031630) else (if q < 29042283 then (q == 29039673) else (q == 29042283)))))) else (if q < 29295827 then (if q < 29141064 then (if q < 29100801 then (if q < 29094585 then (q == 29063775) else (q == 29094585)) else (if q < 29112895 then (q == 29100801) else (if q < 29126070 then (q == 29112895) else (q == 29126070)))) else (if q < 29193138 then (if q < 29143705 then (q == 29141064) else (if q < 29171874 then (q == 29143705) else (q == 29171874))) else (if q < 29195748 then (q == 29193138) else (if q < 29265704 then (q == 29195748) else (q == 29265704))))) else (if q < 29375138 then (if q < 29356534 then (if q < 29336933 then (q == 29295827) else (q == 29336933)) else (if q < 29357042 then (q == 29356534) else (if q < 29372814 then (q == 29357042) else (q == 29372814)))) else (if q < 29434331 then (if q < 29405948 then (q == 29375138) else (if q < 29406162 then (q == 29405948) else (q == 29406162))) else (if q < 29446367 then (q == 29434331) else (if q < 29477177 then (q == 29446367) else (q == 29477177)))))))) else (if q < 30560812 then (if q < 30054746 then (if q < 29754740 then (if q < 29668405 then (if q < 29526279 then (if q < 29507777 then (q == 29500892) else (q == 29507777)) else (if q < 29592663 then (q == 29526279) else (if q < 29601275 then (q == 29592663) else (q == 29601275)))) else (if q < 29701876 then (if q < 29701233 then (q == 29668405) else (q == 29701233)) else (if q < 29739634 then (q == 29701876) else (if q < 29746128 then (q == 29739634) else (q == 29746128))))) else (if q < 29842120 then (if q < 29810667 then (if q < 29789818 then (q == 29754740) else (q == 29789818)) else (if q < 29811310 then (q == 29810667) else (if q < 29841477 then (q == 29811310) else (q == 29841477)))) else (if q < 30010981 then (if q < 29857516 then (q == 29842120) else (if q < 29943283 then (q == 29857516) else (q == 29943283))) else (if q < 30011647 then (q == 30010981) else (if q < 30043362 then (q == 30011647) else (q == 30043362)))))) else (if q < 30257279 then (if q < 30140461 then (if q < 30104577 then (if q < 30103934 then (q == 30054746) else (q == 30103934)) else (if q < 30120349 then (q == 30104577) else (if q < 30139725 then (q == 30120349) else (q == 30139725)))) else (if q < 30208211 then (if q < 30165112 then (q == 30140461) else (q == 30165112)) else (if q < 30225347 then (q == 30208211) else (if q < 30248427 then (q == 30225347) else (q == 30248427))))) else (if q < 30448768 then (if q < 30368922 then (if q < 30273814 then (q == 30257279) else (q == 30273814)) else (if q < 30376590 then (q == 30368922) else (if q < 30378812 then (q == 30376590) else (q == 30378812)))) else (if q < 30487590 then (if q < 30451378 then (q == 30448768) else (if q < 30478891 then (q == 30451378) else (q == 30478891))) else (if q < 30530055 then (q == 30487590) else (if q < 30558202 then (q == 30530055) else (q == 30558202))))))) else (if q < 31235125 then (if q < 30851469 then (if q < 30641055 then (if q < 30591622 then (if q < 30589012 then (q == 30560812) else (q == 30589012)) else (if q < 30605051 then (q == 30591622) else (if q < 30630134 then (q == 30605051) else (q == 30630134)))) else (if q < 30758516 then (if q < 30713621 then (q == 30641055) else (q == 30713621)) else (if q < 30802281 then (q == 30758516) else (if q < 30823055 then (q == 30802281) else (q == 30823055))))) else (if q < 30955746 then (if q < 30854079 then (if q < 30853865 then (q == 30851469) else (q == 30853865)) else (if q < 30887996 then (q == 30854079) else (if q < 30955694 then (q == 30887996) else (q == 30955694)))) else (if q < 31123482 then (if q < 31004814 then (q == 30955746) else (if q < 31116322 then (q == 31004814) else (q == 31116322))) else (if q < 31126092 then (q == 31123482) else (if q < 31232695 then (q == 31126092) else (q == 31232695)))))) else (if q < 31461156 then (if q < 31342129 then (if q < 31262818 then (if q < 31237735 then (q == 31235125) else (q == 31237735)) else (if q < 31276947 then (q == 31262818) else (if q < 31279557 then (q == 31276947) else (q == 31279557)))) else (if q < 31388590 then (if q < 31372939 then (q == 31342129) else (if q < 31379636 then (q == 31372939) else (q == 31379636))) else (if q < 31391200 then (q == 31388590) else (if q < 31459564 then (q == 31391200) else (q == 31459564))))) else (if q < 31572593 then (if q < 31491279 then (if q < 31463159 then (q == 31461156) else (q == 31463159)) else (if q < 31568266 then (q == 31491279) else (if q < 31570590 then (q == 31568266) else (q == 31570590)))) else (if q < 31613029 then (if q < 31601400 then (q == 31572593) else (if q < 31603403 then (q == 31601400) else (q == 31603403))) else (if q < 31635396 then (q == 31613029) else (if q < 31703229 then (q == 31635396) else (q == 31703229))))))))) else (if q < 34356405 then (if q < 33013486 then (if q < 32317328 then (if q < 32024061 then (if q < 31891129 then (if q < 31863857 then (if q < 31824507 then (q == 31721731) else (q == 31824507)) else (if q < 31865860 then (q == 31863857) else (if q < 31873627 then (q == 31865860) else (q == 31873627)))) else (if q < 31914627 then (if q < 31901796 then (q == 31891129) else (q == 31901796)) else (if q < 31977972 then (q == 31914627) else (if q < 32010353 then (q == 31977972) else (q == 32010353))))) else (if q < 32127171 then (if q < 32054871 then (if q < 32027092 then (q == 32024061) else (q == 32027092)) else (if q < 32055261 then (q == 32054871) else (if q < 32078051 then (q == 32055261) else (q == 32078051)))) else (if q < 32210694 then (if q < 32135870 then (q == 32127171) else (if q < 32207099 then (q == 32135870) else (q == 32207099))) else (if q < 32224270 then (q == 32210694) else (if q < 32289335 then (q == 32224270) else (q == 32289335)))))) else (if q < 32613395 then (if q < 32452731 then (if q < 32335913 then (if q < 32320128 then (q == 32317328) else (q == 32320128)) else (if q < 32350938 then (q == 32335913) else (if q < 32360564 then (q == 32350938) else (q == 32360564)))) else (if q < 32571399 then (if q < 32475547 then (q == 32452731) else (q == 32475547)) else (if q < 32572042 then (q == 32571399) else (if q < 32584981 then (q == 32572042) else (q == 32584981))))) else (if q < 32790046 then (if q < 32680612 then (if q < 32615791 then (q == 32613395) else (q == 32615791)) else (if q < 32724864 then (q == 32680612) else (if q < 32725507 then (q == 32724864) else (q == 32725507)))) else (if q < 32878248 then (if q < 32820856 then (q == 32790046) else (if q < 32825586 then (q == 32820856) else (q == 32825586))) else (if q < 32903517 then (q == 32878248) else (if q < 32971805 then (q == 32903517) else (q == 32971805))))))) else (if q < 33583787 then (if q < 33346627 then (if q < 33318934 then (if q < 33223082 then (if q < 33083313 then (q == 33013486) else (q == 33083313)) else (if q < 33234048 then (q == 33223082) else (if q < 33236658 then (q == 33234048) else (q == 33236658)))) else (if q < 33321544 then (if q < 33319445 then (q == 33318934) else (q == 33319445)) else (if q < 33332516 then (q == 33321544) else (if q < 33339046 then (q == 33332516) else (q == 33339046))))) else (if q < 33459689 then (if q < 33428147 then (if q < 33363326 then (q == 33346627) else (q == 33363326)) else (if q < 33428879 then (q == 33428147) else (if q < 33458270 then (q == 33428879) else (q == 33458270)))) else (if q < 33537581 then (if q < 33472399 then (q == 33459689) else (if q < 33475009 then (q == 33472399) else (q == 33475009))) else (if q < 33568391 then (q == 33537581) else (if q < 33575088 then (q == 33568391) else (q == 33575088)))))) else (if q < 33984193 then (if q < 33768045 then (if q < 33658611 then (if q < 33625783 then (q == 33583787) else (q == 33625783)) else (if q < 33722146 then (q == 33658611) else (if q < 33737252 then (q == 33722146) else (q == 33737252)))) else (if q < 33830848 then (if q < 33798855 then (q == 33768045) else (if q < 33809854 then (q == 33798855) else (q == 33809854))) else (if q < 33919288 then (q == 33830848) else (if q < 33950098 then (q == 33919288) else (q == 33950098))))) else (if q < 34102861 then (if q < 34061312 then (if q < 34025874 then (q == 33984193) else (q == 34025874)) else (if q < 34086581 then (q == 34061312) else (if q < 34094162 then (q == 34086581) else (q == 34094162)))) else (if q < 34331322 then (if q < 34212555 then (q == 34102861) else (if q < 34256326 then (q == 34212555) else (q == 34256326))) else (if q < 34333325 then (q == 34331322) else (if q < 34351434 then (q == 34333325) else (q == 34351434)))))))) else (if q < 35550778 then (if q < 34987326 then (if q < 34668790 then (if q < 34484787 then (if q < 34419722 then (if q < 34359015 then (q == 34356405) else (q == 34359015)) else (if q < 34442538 then (q == 34419722) else (if q < 34461403 then (q == 34442538) else (q == 34461403)))) else (if q < 34551972 then (if q < 34486790 then (q == 34484787) else (q == 34486790)) else (if q < 34559356 then (q == 34551972) else (if q < 34582782 then (q == 34559356) else (q == 34582782))))) else (if q < 34784793 then (if q < 34681965 then (if q < 34670999 then (q == 34668790) else (q == 34670999)) else (if q < 34699600 then (q == 34681965) else (if q < 34780433 then (q == 34699600) else (q == 34780433)))) else (if q < 34870508 then (if q < 34811243 then (q == 34784793) else (if q < 34845239 then (q == 34811243) else (q == 34845239))) else (if q < 34938258 then (q == 34870508) else (if q < 34962057 then (q == 34938258) else (q == 34962057)))))) else (if q < 35330317 then (if q < 35190073 then (if q < 35080860 then (if q < 35073700 then (q == 34987326) else (q == 35073700)) else (if q < 35098969 then (q == 35080860) else (if q < 35106550 then (q == 35098969) else (q == 35106550)))) else (if q < 35257771 then (if q < 35208938 then (q == 35190073) else (if q < 35234325 then (q == 35208938) else (q == 35234325))) else (if q < 35299507 then (q == 35257771) else (if q < 35306891 then (q == 35299507) else (q == 35306891))))) else (if q < 35429500 then (if q < 35367205 then (if q < 35345713 then (q == 35330317) else (q == 35345713)) else (if q < 35398015 then (q == 35367205) else (if q < 35416325 then (q == 35398015) else (q == 35416325)))) else (if q < 35473791 then (if q < 35432110 then (q == 35429500) else (if q < 35447135 then (q == 35432110) else (q == 35447135))) else (if q < 35499178 then (q == 35473791) else (if q < 35542079 then (q == 35499178) else (q == 35542079))))))) else (if q < 36343076 then (if q < 36109683 then (if q < 35709592 then (if q < 35660472 then (if q < 35592774 then (q == 35550778) else (q == 35592774)) else (if q < 35685741 then (q == 35660472) else (if q < 35704243 then (q == 35685741) else (q == 35704243)))) else (if q < 35992865 then (if q < 35804322 then (q == 35709592) else (q == 35804322)) else (if q < 36005306 then (q == 35992865) else (if q < 36093248 then (q == 36005306) else (q == 36093248))))) else (if q < 36221326 then (if q < 36145550 then (if q < 36114740 then (q == 36109683) else (q == 36114740)) else (if q < 36189611 then (q == 36145550) else (if q < 36193206 then (q == 36189611) else (q == 36193206)))) else (if q < 36302640 then (if q < 36246713 then (q == 36221326) else (if q < 36298313 then (q == 36246713) else (q == 36298313))) else (if q < 36318425 then (q == 36302640) else (if q < 36333450 then (q == 36318425) else (q == 36333450)))))) else (if q < 36666591 then (if q < 36528777 then (if q < 36435243 then (if q < 36408007 then (q == 36343076) else (q == 36408007)) else (if q < 36451778 then (q == 36435243) else (if q < 36526347 then (q == 36451778) else (q == 36526347)))) else (if q < 36595907 then (if q < 36551857 then (q == 36528777) else (if q < 36554467 then (q == 36551857) else (q == 36554467))) else (if q < 36635781 then (q == 36595907) else (if q < 36637990 then (q == 36635781) else (q == 36637990))))) else (if q < 36778234 then (if q < 36682242 then (if q < 36680020 then (q == 36666591) else (q == 36680020)) else (if q < 36747424 then (q == 36682242) else (if q < 36754808 then (q == 36747424) else (q == 36754808)))) else (if q < 36864242 then (if q < 36808098 then (q == 36778234) else (if q < 36833485 then (q == 36808098) else (q == 36833485))) else (if q < 36895052 then (q == 36864242) else (if q < 36929048 then (q == 36895052) else (q == 36929048)))))))))) else (if q < 43257747 then (if q < 39575286 then (if q < 38305135 then (if q < 37641123 then (if q < 37383316 then (if q < 37205594 then (if q < 37065960 then (if q < 37040691 then (q == 36954317) else (q == 37040691)) else (if q < 37157509 then (q == 37065960) else (if q < 37182778 then (q == 37157509) else (q == 37182778)))) else (if q < 37312704 then (if q < 37273882 then (q == 37205594) else (q == 37273882)) else (if q < 37315028 then (q == 37312704) else (if q < 37345838 then (q == 37315028) else (q == 37345838))))) else (if q < 37536125 then (if q < 37429522 then (if q < 37414126 then (q == 37383316) else (q == 37414126)) else (if q < 37440782 then (q == 37429522) else (if q < 37466169 then (q == 37440782) else (q == 37466169)))) else (if q < 37557600 then (if q < 37538735 then (q == 37536125) else (if q < 37541165 then (q == 37538735) else (q == 37541165))) else (if q < 37582987 then (q == 37557600) else (if q < 37608295 then (q == 37582987) else (q == 37608295)))))) else (if q < 37941436 then (if q < 37678979 then (if q < 37648169 then (if q < 37645559 then (q == 37641123) else (q == 37645559)) else (if q < 37676369 then (q == 37648169) else (if q < 37676583 then (q == 37676369) else (q == 37676583)))) else (if q < 37750557 then (if q < 37694630 then (q == 37678979) else (q == 37694630)) else (if q < 37781367 then (q == 37750557) else (if q < 37938826 then (q == 37781367) else (q == 37938826))))) else (if q < 38127937 then (if q < 38043824 then (if q < 37966705 then (q == 37941436) else (q == 37966705)) else (if q < 38060239 then (q == 38043824) else (if q < 38076674 then (q == 38060239) else (q == 38076674)))) else (if q < 38213704 then (if q < 38177057 then (q == 38127937) else (if q < 38188317 then (q == 38177057) else (q == 38188317))) else (if q < 38281402 then (q == 38213704) else (if q < 38286270 then (q == 38281402) else (q == 38286270))))))) else (if q < 39089062 then (if q < 38721799 then (if q < 38426514 then (if q < 38388658 then (if q < 38330522 then (q == 38305135) else (q == 38330522)) else (if q < 38395704 then (q == 38388658) else (if q < 38402234 then (q == 38395704) else (q == 38402234)))) else (if q < 38528902 then (if q < 38498092 then (q == 38426514) else (q == 38498092)) else (if q < 38653511 then (q == 38528902) else (if q < 38688971 then (q == 38653511) else (q == 38688971))))) else (if q < 38862043 then (if q < 38791359 then (if q < 38762945 then (q == 38721799) else (q == 38762945)) else (if q < 38793755 then (q == 38791359) else (if q < 38831233 then (q == 38793755) else (q == 38831233)))) else (if q < 39028937 then (if q < 38875472 then (q == 38862043) else (if q < 38984042 then (q == 38875472) else (q == 38984042))) else (if q < 39056212 then (q == 39028937) else (if q < 39063372 then (q == 39056212) else (q == 39063372)))))) else (if q < 39396513 then (if q < 39172585 then (if q < 39124286 then (if q < 39093476 then (q == 39089062) else (q == 39093476)) else (if q < 39124500 then (q == 39124286) else (if q < 39149769 then (q == 39124500) else (q == 39149769)))) else (if q < 39289403 then (if q < 39216837 then (q == 39172585) else (if q < 39282019 then (q == 39216837) else (q == 39282019))) else (if q < 39312829 then (q == 39289403) else (if q < 39386743 then (q == 39312829) else (q == 39386743))))) else (if q < 39429647 then (if q < 39401046 then (if q < 39398837 then (q == 39396513) else (q == 39398837)) else (if q < 39412012 then (q == 39401046) else (if q < 39414622 then (q == 39412012) else (q == 39414622)))) else (if q < 39524591 then (if q < 39508156 then (q == 39429647) else (if q < 39510480 then (q == 39508156) else (q == 39510480))) else (if q < 39541290 then (q == 39524591) else (if q < 39549978 then (q == 39541290) else (q == 39549978)))))))) else (if q < 41258824 then (if q < 40272126 then (if q < 39871821 then (if q < 39734187 then (if q < 39661621 then (if q < 39624974 then (q == 39575286) else (q == 39624974)) else (if q < 39692104 then (q == 39661621) else (if q < 39731577 then (q == 39692104) else (q == 39731577)))) else (if q < 39803747 then (if q < 39778439 then (q == 39734187) else (q == 39778439)) else (if q < 39841011 then (q == 39803747) else (if q < 39843621 then (q == 39841011) else (q == 39843621))))) else (if q < 40128062 then (if q < 39987818 then (if q < 39874431 then (q == 39871821) else (q == 39874431)) else (if q < 40075760 then (q == 39987818) else (if q < 40097252 then (q == 40075760) else (q == 40097252)))) else (if q < 40144048 then (if q < 40134278 then (q == 40128062) else (if q < 40136888 then (q == 40134278) else (q == 40136888))) else (if q < 40162157 then (q == 40144048) else (if q < 40229225 then (q == 40162157) else (q == 40229225)))))) else (if q < 40664754 then (if q < 40511289 then (if q < 40390519 then (if q < 40297513 then (q == 40272126) else (q == 40297513)) else (if q < 40406291 then (q == 40390519) else (if q < 40408901 then (q == 40406291) else (q == 40408901)))) else (if q < 40559756 then (if q < 40534369 then (q == 40511289) else (if q < 40536979 then (q == 40534369) else (q == 40536979))) else (if q < 40562366 then (q == 40559756) else (if q < 40620502 then (q == 40562366) else (q == 40620502))))) else (if q < 40877564 then (if q < 40737320 then (if q < 40729936 then (q == 40664754) else (q == 40729936)) else (if q < 40760746 then (q == 40737320) else (if q < 40846754 then (q == 40760746) else (q == 40846754)))) else (if q < 41156436 then (if q < 41023203 then (q == 40877564) else (if q < 41140021 then (q == 41023203) else (q == 41140021))) else (if q < 41173938 then (q == 41156436) else (if q < 41256394 then (q == 41173938) else (q == 41256394))))))) else (if q < 42042751 then (if q < 41523677 then (if q < 41396638 then (if q < 41309901 then (if q < 41284514 then (q == 41258824) else (q == 41284514)) else (if q < 41365828 then (q == 41309901) else (if q < 41368037 then (q == 41365828) else (q == 41368037)))) else (if q < 41477471 then (if q < 41412289 then (q == 41396638) else (q == 41412289)) else (if q < 41484855 then (q == 41477471) else (if q < 41508281 then (q == 41484855) else (q == 41508281))))) else (if q < 41677142 then (if q < 41594289 then (if q < 41591965 then (q == 41523677) else (q == 41591965)) else (if q < 41625099 then (q == 41594289) else (if q < 41659095 then (q == 41625099) else (q == 41659095)))) else (if q < 41854208 then (if q < 41745430 then (q == 41677142) else (if q < 41770738 then (q == 41745430) else (q == 41770738))) else (if q < 41887556 then (q == 41854208) else (if q < 42007673 then (q == 41887556) else (q == 42007673)))))) else (if q < 42604353 then (if q < 42296295 then (if q < 42196216 then (if q < 42159569 then (q == 42042751) else (q == 42159569)) else (if q < 42268782 then (q == 42196216) else (if q < 42271212 then (q == 42268782) else (q == 42271212)))) else (if q < 42409026 then (if q < 42313034 then (q == 42296295) else (if q < 42378216 then (q == 42313034) else (q == 42378216))) else (if q < 42424677 then (q == 42409026) else (if q < 42601743 then (q == 42424677) else (q == 42601743))))) else (if q < 42757818 then (if q < 42671483 then (if q < 42621855 then (q == 42604353) else (q == 42621855)) else (if q < 42704311 then (q == 42671483) else (if q < 42755208 then (q == 42704311) else (q == 42755208)))) else (if q < 42857984 then (if q < 42813745 then (q == 42757818) else (if q < 42844555 then (q == 42813745) else (q == 42844555))) else (if q < 43011449 then (q == 42857984) else (if q < 43107012 then (q == 43011449) else (q == 43107012))))))))) else (if q < 49410442 then (if q < 45727942 then (if q < 44270135 then (if q < 43744212 then (if q < 43592090 then (if q < 43451846 then (if q < 43369390 then (q == 43257747) else (q == 43369390)) else (if q < 43490668 then (q == 43451846) else (if q < 43561280 then (q == 43490668) else (q == 43561280)))) else (if q < 43644133 then (if q < 43607486 then (q == 43592090) else (q == 43607486)) else (if q < 43714089 then (q == 43644133) else (if q < 43716699 then (q == 43714089) else (q == 43716699))))) else (if q < 43854547 then (if q < 43823523 then (if q < 43760951 then (q == 43744212) else (q == 43760951)) else (if q < 43826133 then (q == 43823523) else (if q < 43854333 then (q == 43826133) else (q == 43854333)))) else (if q < 44119400 then (if q < 43856943 then (q == 43854547) else (if q < 44116790 then (q == 43856943) else (q == 44116790))) else (if q < 44126560 then (q == 44119400) else (if q < 44238203 then (q == 44126560) else (q == 44238203)))))) else (if q < 44705664 then (if q < 44464234 then (if q < 44355021 then (if q < 44280025 then (q == 44270135) else (q == 44280025)) else (if q < 44380104 then (q == 44355021) else (if q < 44391668 then (q == 44380104) else (q == 44391668)))) else (if q < 44508486 then (if q < 44491747 then (q == 44464234) else (q == 44491747)) else (if q < 44573668 then (q == 44508486) else (if q < 44604478 then (q == 44573668) else (q == 44604478))))) else (if q < 45453199 then (if q < 45138948 then (if q < 44866935 then (q == 44705664) else (q == 44866935)) else (if q < 45292413 then (q == 45138948) else (if q < 45392492 then (q == 45292413) else (q == 45392492)))) else (if q < 45585449 then (if q < 45476015 then (q == 45453199) else (if q < 45574477 then (q == 45476015) else (q == 45574477))) else (if q < 45616259 then (q == 45585449) else (if q < 45718052 then (q == 45616259) else (q == 45718052))))))) else (if q < 47559824 then (if q < 46737720 then (if q < 46465587 then (if q < 45878716 then (if q < 45828021 then (q == 45727942) else (q == 45828021)) else (if q < 46237126 then (q == 45878716) else (if q < 46322012 then (q == 46237126) else (q == 46322012)))) else (if q < 46575556 then (if q < 46475477 then (q == 46465587) else (q == 46475477)) else (if q < 46584255 then (q == 46575556) else (if q < 46586865 then (q == 46584255) else (q == 46586865))))) else (if q < 47064176 then (if q < 46840409 then (if q < 46740330 then (q == 46737720) else (q == 46740330)) else (if q < 46923932 then (q == 46840409) else (if q < 47033366 then (q == 46923932) else (q == 47033366)))) else (if q < 47351902 then (if q < 47326633 then (q == 47064176) else (if q < 47334400 then (q == 47326633) else (q == 47334400))) else (if q < 47359483 then (q == 47351902) else (if q < 47487865 then (q == 47359483) else (q == 47487865)))))) else (if q < 48432578 then (if q < 47700068 then (if q < 47669258 then (if q < 47587944 then (q == 47559824) else (q == 47587944)) else (if q < 47671467 then (q == 47669258) else (if q < 47685043 then (q == 47671467) else (q == 47685043)))) else (if q < 47962525 then (if q < 47780901 then (q == 47700068) else (if q < 47811711 then (q == 47780901) else (q == 47811711))) else (if q < 48074168 then (q == 47962525) else (if q < 48346181 then (q == 48074168) else (q == 48346181))))) else (if q < 48712456 then (if q < 48499646 then (if q < 48474259 then (q == 48432578) else (q == 48474259)) else (if q < 48572212 then (q == 48499646) else (if q < 48681646 then (q == 48572212) else (q == 48681646)))) else (if q < 49007741 then (if q < 48807400 then (q == 48712456) else (if q < 48974913 then (q == 48807400) else (q == 48974913))) else (if q < 49117175 then (q == 49007741) else (if q < 49147985 then (q == 49117175) else (q == 49147985)))))))) else (if q < 52778907 then (if q < 50695098 then (if q < 50157977 then (if q < 49864710 then (if q < 49554935 then (if q < 49435711 then (q == 49410442) else (q == 49435711)) else (if q < 49755276 then (q == 49554935) else (if q < 49794098 then (q == 49755276) else (q == 49794098)))) else (if q < 49947563 then (if q < 49895520 then (q == 49864710) else (q == 49895520)) else (if q < 50020129 then (q == 49947563) else (if q < 50129563 then (q == 50020129) else (q == 50129563))))) else (if q < 50539203 then (if q < 50422830 then (if q < 50160373 then (q == 50157977) else (q == 50160373)) else (if q < 50429990 then (q == 50422830) else (if q < 50448099 then (q == 50429990) else (q == 50448099)))) else (if q < 50583455 then (if q < 50541633 then (q == 50539203) else (if q < 50558068 then (q == 50541633) else (q == 50558068))) else (if q < 50648637 then (q == 50583455) else (if q < 50679447 then (q == 50648637) else (q == 50679447)))))) else (if q < 51794223 then (if q < 51170365 then (if q < 50877098 then (if q < 50767664 then (q == 50695098) else (q == 50767664)) else (if q < 50907908 then (q == 50877098) else (if q < 50941904 then (q == 50907908) else (q == 50941904)))) else (if q < 51595843 then (if q < 51442378 then (q == 51170365) else (if q < 51570456 then (q == 51442378) else (q == 51570456))) else (if q < 51653979 then (q == 51595843) else (if q < 51763413 then (q == 51653979) else (q == 51763413))))) else (if q < 52096554 then (if q < 51987120 then (if q < 51877907 then (q == 51794223) else (q == 51877907)) else (if q < 52031372 then (q == 51987120) else (if q < 52056680 then (q == 52031372) else (q == 52056680)))) else (if q < 52415090 then (if q < 52127364 then (q == 52096554) else (if q < 52389821 then (q == 52127364) else (q == 52389821))) else (if q < 52625442 then (q == 52415090) else (if q < 52734655 then (q == 52625442) else (q == 52734655))))))) else (if q < 55010751 then (if q < 53737788 then (if q < 53137356 then (if q < 52874899 then (if q < 52844089 then (q == 52778907) else (q == 52844089)) else (if q < 52890295 then (q == 52874899) else (if q < 53043760 then (q == 52890295) else (q == 53043760)))) else (if q < 53537447 then (if q < 53409369 then (q == 53137356) else (q == 53409369)) else (if q < 53562834 then (q == 53537447) else (if q < 53637830 then (q == 53562834) else (q == 53637830))))) else (if q < 54524145 then (if q < 53847222 then (if q < 53791295 then (q == 53737788) else (q == 53791295)) else (if q < 53878032 then (q == 53847222) else (if q < 54140489 then (q == 53878032) else (q == 54140489)))) else (if q < 54857286 then (if q < 54677610 then (q == 54524145) else (if q < 54750176 then (q == 54677610) else (q == 54750176))) else (if q < 54859610 then (q == 54857286) else (if q < 54890420 then (q == 54859610) else (q == 54890420)))))) else (if q < 57773807 then (if q < 56717167 then (if q < 55604821 then (if q < 55152877 then (q == 55010751) else (q == 55152877)) else (if q < 55758286 then (q == 55604821) else (if q < 56607954 then (q == 55758286) else (q == 56607954)))) else (if q < 56857411 then (if q < 56761419 then (q == 56717167) else (if q < 56826601 then (q == 56761419) else (q == 56826601))) else (if q < 57119868 then (q == 56857411) else (if q < 57620342 then (q == 57119868) else (q == 57620342))))) else (if q < 63020597 then (if q < 59587333 then (if q < 58718520 then (q == 57773807) else (q == 58718520)) else (if q < 59740798 then (q == 59587333) else (if q < 59840877 then (q == 59740798) else (q == 59840877)))) else (if q < 63423298 then (if q < 63130031 then (q == 63020597) else (if q < 63160841 then (q == 63130031) else (q == 63160841))) else (if q < 65890763 then (q == 63423298) else (if q < 66044228 then (q == 65890763) else (q == 66044228))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 245652804 17295624 hit4) (upCost.drop 0) 4 66799253 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 16) 2 66044228 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 16) 1 46512275 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 15) 2 66044228 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 16) 2 66044228 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 16) 2 66044228 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 15) 1 46811794 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 14) 2 66044228 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 15) 2 66044228 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 15) 2 66044228 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 14) 1 47303247 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 13) 2 66044228 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 14) 2 66044228 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 14) 2 66044228 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 13) 1 47848583 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 12) 2 66044228 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 13) 2 66044228 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 13) 2 66044228 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 12) 1 48042989 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 11) 2 66044228 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 12) 2 66044228 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 12) 2 66044228 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 11) 1 49116240 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 10) 2 66044228 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 11) 2 66044228 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 11) 2 66044228 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 10) 1 49352176 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 9) 2 66044228 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 10) 2 66044228 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 10) 2 66044228 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 9) 1 49846553 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 8) 2 66044228 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 9) 2 66044228 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 9) 2 66044228 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 8) 1 50105306 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 7) 2 66044228 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 8) 2 66044228 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 8) 2 66044228 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 7) 1 51829807 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 6) 2 66044228 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 7) 2 66044228 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 7) 2 66044228 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 6) 1 53875032 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 5) 2 66044228 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 6) 2 66044228 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 6) 2 66044228 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 5) 1 54634467 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 4) 2 66044228 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 5) 2 66044228 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 5) 2 66044228 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 4) 1 55029553 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 3) 2 66044228 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 4) 2 66044228 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 4) 2 66044228 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 3) 1 55851374 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 2) 2 66044228 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 3) 2 66044228 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 3) 2 66044228 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 2) 1 57166012 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 1) 2 66044228 0 = false := by
  change scan (hit4) (8878216 :: downCost.drop 2) 2 66044228 0 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 2) 2 66044228 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 1) 1 57626820 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 2 66044228 0 = false := by
  change scan (hit4) (8417408 :: downCost.drop 1) 2 66044228 0 = false
  exact scan_reassemble (hit4) 8417408 (downCost.drop 1) 2 66044228 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 245652804 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 245652804 84094877 2 4 17295624 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([8417408,8878216] : List ℕ).toFinset downCost.toFinset 2 8878216 17295624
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := SparseExchangePoints.answer
