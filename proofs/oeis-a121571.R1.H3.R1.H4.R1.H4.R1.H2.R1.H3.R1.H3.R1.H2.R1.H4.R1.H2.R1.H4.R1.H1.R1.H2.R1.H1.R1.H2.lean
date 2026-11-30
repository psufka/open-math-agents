import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 248191262+98830221 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 26913658 then (if q < 21662239 then (if q < 19312934 then (if q < 18284301 then (if q < 17818758 then (if q < 17529039 then (if q < 17383556 then (if q < 17358655 then (if q < 17349202 then (q == 17306707) else (q == 17349202)) else (if q < 17361265 then (q == 17358655) else (if q < 17378854 then (q == 17361265) else (q == 17378854)))) else (if q < 17463653 then (if q < 17401754 then (q == 17383556) else (if q < 17460845 then (q == 17401754) else (q == 17460845))) else (if q < 17500374 then (q == 17463653) else (if q < 17528461 then (q == 17500374) else (q == 17528461))))) else (if q < 17694919 then (if q < 17571560 then (if q < 17568950 then (q == 17529039) else (q == 17568950)) else (if q < 17572355 then (q == 17571560) else (if q < 17590297 then (q == 17572355) else (q == 17590297)))) else (if q < 17791282 then (if q < 17707115 then (q == 17694919) else (if q < 17723598 then (q == 17707115) else (q == 17723598))) else (if q < 17793892 then (q == 17791282) else (if q < 17803497 then (q == 17793892) else (q == 17803497)))))) else (if q < 18036312 then (if q < 17951160 then (if q < 17867627 then (if q < 17865017 then (q == 17818758) else (q == 17865017)) else (if q < 17895796 then (q == 17867627) else (if q < 17946525 then (q == 17895796) else (q == 17946525)))) else (if q < 17963990 then (if q < 17952059 then (q == 17951160) else (if q < 17954062 then (q == 17952059) else (q == 17954062))) else (if q < 18011911 then (q == 17963990) else (if q < 18019448 then (q == 18011911) else (q == 18019448))))) else (if q < 18148390 then (if q < 18121258 then (if q < 18108800 then (q == 18036312) else (if q < 18113721 then (q == 18108800) else (q == 18113721))) else (if q < 18129870 then (q == 18121258) else (if q < 18130448 then (q == 18129870) else (q == 18130448)))) else (if q < 18211188 then (if q < 18149289 then (q == 18148390) else (if q < 18151899 then (q == 18149289) else (q == 18151899))) else (if q < 18239026 then (q == 18211188) else (if q < 18281691 then (q == 18239026) else (q == 18281691))))))) else (if q < 18877405 then (if q < 18541427 then (if q < 18405530 then (if q < 18361590 then (if q < 18319095 then (q == 18284301) else (q == 18319095)) else (if q < 18381987 then (q == 18361590) else (if q < 18386689 then (q == 18381987) else (q == 18386689)))) else (if q < 18473100 then (if q < 18446862 then (q == 18405530) else (if q < 18454399 then (q == 18446862) else (q == 18454399))) else (if q < 18476041 then (q == 18473100) else (if q < 18531688 then (q == 18476041) else (q == 18531688))))) else (if q < 18682860 then (if q < 18582417 then (if q < 18544329 then (q == 18541427) else (if q < 18566042 then (q == 18544329) else (q == 18566042))) else (if q < 18584743 then (q == 18582417) else (if q < 18643331 then (q == 18584743) else (q == 18643331)))) else (if q < 18711525 then (if q < 18694060 then (q == 18682860) else (if q < 18701597 then (q == 18694060) else (q == 18701597))) else (if q < 18797119 then (q == 18711525) else (if q < 18806572 then (q == 18797119) else (q == 18806572)))))) else (if q < 19111933 then (if q < 18986561 then (if q < 18966450 then (if q < 18914375 then (q == 18877405) else (q == 18914375)) else (if q < 18973768 then (q == 18966450) else (if q < 18976378 then (q == 18973768) else (q == 18976378)))) else (if q < 19031193 then (if q < 18995115 then (q == 18986561) else (if q < 19015044 then (q == 18995115) else (q == 19015044))) else (if q < 19031836 then (q == 19031193) else (if q < 19038214 then (q == 19031836) else (q == 19038214))))) else (if q < 19194397 then (if q < 19142836 then (if q < 19133646 then (q == 19111933) else (if q < 19134224 then (q == 19133646) else (q == 19134224))) else (if q < 19155032 then (q == 19142836) else (if q < 19171515 then (q == 19155032) else (q == 19171515)))) else (if q < 19223576 then (if q < 19201934 then (q == 19194397) else (if q < 19220635 then (q == 19201934) else (q == 19220635))) else (if q < 19248804 then (q == 19223576) else (if q < 19251414 then (q == 19248804) else (q == 19251414)))))))) else (if q < 20479753 then (if q < 19809507 then (if q < 19556717 then (if q < 19466787 then (if q < 19394375 then (if q < 19330876 then (q == 19312934) else (q == 19330876)) else (if q < 19399077 then (q == 19394375) else (if q < 19464177 then (q == 19399077) else (q == 19464177)))) else (if q < 19544654 then (if q < 19467365 then (q == 19466787) else (if q < 19544076 then (q == 19467365) else (q == 19544076))) else (if q < 19553208 then (q == 19544654) else (if q < 19554107 then (q == 19553208) else (q == 19554107))))) else (if q < 19674106 then (if q < 19594805 then (if q < 19569175 then (q == 19556717) else (q == 19569175)) else (if q < 19596307 then (q == 19594805) else (if q < 19661910 then (q == 19596307) else (q == 19661910)))) else (if q < 19729608 then (if q < 19713985 then (q == 19674106) else (if q < 19723913 then (q == 19713985) else (q == 19723913))) else (if q < 19778728 then (q == 19729608) else (if q < 19785749 then (q == 19778728) else (q == 19785749)))))) else (if q < 20146612 then (if q < 19979605 then (if q < 19902567 then (if q < 19810348 then (q == 19809507) else (q == 19810348)) else (if q < 19918151 then (q == 19902567) else (if q < 19919050 then (q == 19918151) else (q == 19919050)))) else (if q < 20030334 then (if q < 19998949 then (q == 19979605) else (if q < 20027432 then (q == 19998949) else (q == 20027432))) else (if q < 20034969 then (q == 20030334) else (if q < 20096861 then (q == 20034969) else (q == 20096861))))) else (if q < 20316710 then (if q < 20213679 then (if q < 20149514 then (q == 20146612) else (if q < 20197530 then (q == 20149514) else (q == 20197530))) else (if q < 20214322 then (q == 20213679) else (if q < 20232199 then (q == 20214322) else (q == 20232199)))) else (if q < 20343842 then (if q < 20325322 then (q == 20316710) else (if q < 20328581 then (q == 20325322) else (q == 20328581))) else (if q < 20443032 then (q == 20343842) else (if q < 20477143 then (q == 20443032) else (q == 20477143))))))) else (if q < 21078924 then (if q < 20777869 then (if q < 20665043 then (if q < 20559850 then (if q < 20557042 then (q == 20479753) else (q == 20557042)) else (if q < 20581563 then (q == 20559850) else (if q < 20649851 then (q == 20581563) else (q == 20649851)))) else (if q < 20686494 then (if q < 20667653 then (q == 20665043) else (if q < 20668552 then (q == 20667653) else (q == 20668552))) else (if q < 20727140 then (q == 20686494) else (if q < 20735694 then (q == 20727140) else (q == 20735694))))) else (if q < 20991993 then (if q < 20912094 then (if q < 20778793 then (q == 20777869) else (if q < 20844396 then (q == 20778793) else (q == 20844396))) else (if q < 20933441 then (q == 20912094) else (if q < 20961214 then (q == 20933441) else (q == 20961214)))) else (if q < 21010730 then (if q < 20998184 then (q == 20991993) else (if q < 21001125 then (q == 20998184) else (q == 21001125))) else (if q < 21042722 then (q == 21010730) else (if q < 21050259 then (q == 21042722) else (q == 21050259)))))) else (if q < 21329098 then (if q < 21190567 then (if q < 21109827 then (if q < 21100637 then (q == 21078924) else (q == 21100637)) else (if q < 21122023 then (q == 21109827) else (if q < 21161902 then (q == 21122023) else (q == 21161902)))) else (if q < 21226645 then (if q < 21209918 then (q == 21190567) else (if q < 21217455 then (q == 21209918) else (q == 21217455))) else (if q < 21244587 then (q == 21226645) else (if q < 21307385 then (q == 21244587) else (q == 21307385))))) else (if q < 21482886 then (if q < 21414685 then (if q < 21361366 then (q == 21329098) else (if q < 21366068 then (q == 21361366) else (q == 21366068))) else (if q < 21415188 then (q == 21414685) else (if q < 21443357 then (q == 21415188) else (q == 21443357)))) else (if q < 21561796 then (if q < 21511067 then (q == 21482886) else (if q < 21526328 then (q == 21511067) else (q == 21526328))) else (if q < 21637017 then (q == 21561796) else (if q < 21659629 then (q == 21637017) else (q == 21659629))))))))) else (if q < 23875785 then (if q < 22758107 then (if q < 22134411 then (if q < 21847529 then (if q < 21739528 then (if q < 21680116 then (if q < 21677431 then (q == 21662239) else (q == 21677431)) else (if q < 21680333 then (q == 21680116) else (if q < 21680976 then (q == 21680333) else (q == 21680976)))) else (if q < 21776498 then (if q < 21745719 then (q == 21739528) else (if q < 21748660 then (q == 21745719) else (q == 21748660))) else (if q < 21790257 then (q == 21776498) else (if q < 21797794 then (q == 21790257) else (q == 21797794))))) else (if q < 22001960 then (if q < 21869558 then (if q < 21850139 then (q == 21847529) else (q == 21850139)) else (if q < 21919459 then (q == 21869558) else (if q < 21994423 then (q == 21919459) else (q == 21994423)))) else (if q < 22112960 then (if q < 22010572 then (q == 22001960) else (if q < 22091312 then (q == 22010572) else (q == 22091312))) else (if q < 22113603 then (q == 22112960) else (if q < 22131801 then (q == 22113603) else (q == 22131801)))))) else (if q < 22524033 then (if q < 22409131 then (if q < 22183611 then (if q < 22180670 then (q == 22134411) else (q == 22180670)) else (if q < 22230421 then (q == 22183611) else (if q < 22292313 then (q == 22230421) else (q == 22292313)))) else (if q < 22427868 then (if q < 22427073 then (q == 22409131) else (if q < 22427651 then (q == 22427073) else (q == 22427651))) else (if q < 22430478 then (q == 22427868) else (if q < 22458647 then (q == 22430478) else (q == 22458647))))) else (if q < 22649405 then (if q < 22597674 then (if q < 22526841 then (q == 22524033) else (if q < 22548554 then (q == 22526841) else (q == 22548554))) else (if q < 22599163 then (q == 22597674) else (if q < 22625843 then (q == 22599163) else (q == 22625843)))) else (if q < 22684109 then (if q < 22665372 then (q == 22649405) else (if q < 22676572 then (q == 22665372) else (q == 22676572))) else (if q < 22692504 then (q == 22684109) else (if q < 22692721 then (q == 22692504) else (q == 22692721))))))) else (if q < 23211578 then (if q < 23014348 then (if q < 22863105 then (if q < 22859917 then (if q < 22819503 then (q == 22758107) else (q == 22819503)) else (if q < 22860495 then (q == 22859917) else (if q < 22862602 then (q == 22860495) else (q == 22862602)))) else (if q < 22931146 then (if q < 22881946 then (q == 22863105) else (if q < 22928205 then (q == 22881946) else (q == 22928205))) else (if q < 22958984 then (q == 22931146) else (if q < 23009713 then (q == 22958984) else (q == 23009713))))) else (if q < 23128893 then (if q < 23094539 then (if q < 23017250 then (q == 23014348) else (if q < 23084934 then (q == 23017250) else (q == 23084934))) else (if q < 23101945 then (q == 23094539) else (if q < 23125348 then (q == 23101945) else (q == 23125348)))) else (if q < 23193058 then (if q < 23176909 then (q == 23128893) else (if q < 23184446 then (q == 23176909) else (q == 23184446))) else (if q < 23193636 then (q == 23193058) else (if q < 23206182 then (q == 23193636) else (q == 23206182)))))) else (if q < 23539229 then (if q < 23412907 then (if q < 23274376 then (if q < 23245711 then (q == 23211578) else (q == 23245711)) else (if q < 23295446 then (q == 23274376) else (if q < 23296089 then (q == 23295446) else (q == 23296089)))) else (if q < 23449877 then (if q < 23440039 then (q == 23412907) else (if q < 23440256 then (q == 23440039) else (q == 23440256))) else (if q < 23527166 then (q == 23449877) else (if q < 23536619 then (q == 23527166) else (q == 23536619))))) else (if q < 23761240 then (if q < 23696497 then (if q < 23610137 then (q == 23539229) else (if q < 23644422 then (q == 23610137) else (q == 23644422))) else (if q < 23706519 then (q == 23696497) else (if q < 23757248 then (q == 23706519) else (q == 23757248)))) else (if q < 23832469 then (if q < 23764785 then (q == 23761240) else (if q < 23831891 then (q == 23764785) else (q == 23831891))) else (if q < 23872883 then (q == 23832469) else (if q < 23874990 then (q == 23872883) else (q == 23874990)))))))) else (if q < 25298545 then (if q < 24616396 then (if q < 24197412 then (if q < 24042981 then (if q < 23940593 then (if q < 23893727 then (q == 23875785) else (q == 23893727)) else (if q < 24027028 then (q == 23940593) else (if q < 24029638 then (q == 24027028) else (q == 24029638)))) else (if q < 24106927 then (if q < 24045591 then (q == 24042981) else (if q < 24097322 then (q == 24045591) else (q == 24097322))) else (if q < 24132026 then (q == 24106927) else (if q < 24196834 then (q == 24132026) else (q == 24196834))))) else (if q < 24376122 then (if q < 24286764 then (if q < 24206024 then (q == 24197412) else (if q < 24267420 then (q == 24206024) else (q == 24267420))) else (if q < 24307834 then (q == 24286764) else (if q < 24326354 then (q == 24307834) else (q == 24326354)))) else (if q < 24462265 then (if q < 24394064 then (q == 24376122) else (if q < 24459655 then (q == 24394064) else (q == 24459655))) else (if q < 24539554 then (q == 24462265) else (if q < 24542456 then (q == 24539554) else (q == 24542456)))))) else (if q < 24879561 then (if q < 24709652 then (if q < 24632363 then (if q < 24622525 then (q == 24616396) else (q == 24622525)) else (if q < 24659495 then (q == 24632363) else (if q < 24659712 then (q == 24659495) else (q == 24659712)))) else (if q < 24777173 then (if q < 24760381 then (q == 24709652) else (if q < 24776530 then (q == 24760381) else (q == 24776530))) else (if q < 24826908 then (q == 24777173) else (if q < 24844857 then (q == 24826908) else (q == 24844857))))) else (if q < 25144414 then (if q < 25014955 then (if q < 24888173 then (q == 24879561) else (if q < 24943726 then (q == 24888173) else (q == 24943726))) else (if q < 25055369 then (q == 25014955) else (if q < 25092339 then (q == 25055369) else (q == 25092339)))) else (if q < 25212702 then (if q < 25209157 then (q == 25144414) else (if q < 25209800 then (q == 25209157) else (q == 25209800))) else (if q < 25279808 then (q == 25212702) else (if q < 25289991 then (q == 25279808) else (q == 25289991))))))) else (if q < 25977536 then (if q < 25644751 then (if q < 25407247 then (if q < 25379898 then (if q < 25341644 then (q == 25298545) else (q == 25341644)) else (if q < 25388510 then (q == 25379898) else (if q < 25407030 then (q == 25388510) else (q == 25407030)))) else (if q < 25524065 then (if q < 25474945 then (q == 25407247) else (if q < 25508840 then (q == 25474945) else (q == 25508840))) else (if q < 25554844 then (q == 25524065) else (if q < 25642141 then (q == 25554844) else (q == 25642141))))) else (if q < 25780306 then (if q < 25728231 then (if q < 25663488 then (q == 25644751) else (if q < 25722040 then (q == 25663488) else (q == 25722040))) else (if q < 25731172 then (q == 25728231) else (if q < 25772769 then (q == 25731172) else (q == 25772769)))) else (if q < 25841981 then (if q < 25798882 then (q == 25780306) else (if q < 25839874 then (q == 25798882) else (q == 25839874))) else (if q < 25891949 then (q == 25841981) else (if q < 25956692 then (q == 25891949) else (q == 25956692)))))) else (if q < 26392286 then (if q < 26221581 then (if q < 26064313 then (if q < 26027343 then (q == 25977536) else (q == 26027343)) else (if q < 26073918 then (q == 26064313) else (if q < 26089179 then (q == 26073918) else (q == 26089179)))) else (if q < 26274825 then (if q < 26222480 then (q == 26221581) else (if q < 26225090 then (q == 26222480) else (q == 26225090))) else (if q < 26302379 then (q == 26274825) else (if q < 26391643 then (q == 26302379) else (q == 26391643))))) else (if q < 26740619 then (if q < 26412990 then (if q < 26410163 then (q == 26392286) else (if q < 26410380 then (q == 26410163) else (q == 26410380))) else (if q < 26506545 then (q == 26412990) else (if q < 26589516 then (q == 26506545) else (q == 26589516)))) else (if q < 26811848 then (if q < 26743521 then (q == 26740619) else (if q < 26746462 then (q == 26743521) else (q == 26746462))) else (if q < 26855164 then (q == 26811848) else (if q < 26910717 then (q == 26855164) else (q == 26910717)))))))))) else (if q < 35134879 then (if q < 30404832 then (if q < 28503444 then (if q < 27669498 then (if q < 27246799 then (if q < 27111405 then (if q < 26971982 then (if q < 26971083 then (q == 26913658) else (q == 26971083)) else (if q < 26989924 then (q == 26971982) else (if q < 27022360 then (q == 26989924) else (q == 27022360)))) else (if q < 27176148 then (if q < 27139178 then (q == 27111405) else (if q < 27160525 then (q == 27139178) else (q == 27160525))) else (if q < 27188694 then (q == 27176148) else (if q < 27228223 then (q == 27188694) else (q == 27228223))))) else (if q < 27425453 then (if q < 27404067 then (if q < 27382354 then (q == 27246799) else (q == 27382354)) else (if q < 27422551 then (q == 27404067) else (if q < 27422768 then (q == 27422551) else (q == 27422768)))) else (if q < 27521835 then (if q < 27491056 then (q == 27425453) else (if q < 27493997 then (q == 27491056) else (q == 27493997))) else (if q < 27592649 then (q == 27521835) else (if q < 27664796 then (q == 27592649) else (q == 27664796)))))) else (if q < 27975758 then (if q < 27755909 then (if q < 27718618 then (if q < 27689031 then (q == 27669498) else (q == 27689031)) else (if q < 27739760 then (q == 27718618) else (if q < 27747297 then (q == 27739760) else (q == 27747297)))) else (if q < 27858940 then (if q < 27814981 then (q == 27755909) else (if q < 27858297 then (q == 27814981) else (q == 27858297))) else (if q < 27923105 then (q == 27858940) else (if q < 27923683 then (q == 27923105) else (q == 27923683))))) else (if q < 28297853 then (if q < 28172988 then (if q < 27994334 then (q == 27975758) else (if q < 28153569 then (q == 27994334) else (q == 28153569))) else (if q < 28188536 then (q == 28172988) else (if q < 28269370 then (q == 28188536) else (q == 28269370)))) else (if q < 28394742 then (if q < 28305390 then (q == 28297853) else (if q < 28358634 then (q == 28305390) else (q == 28358634))) else (if q < 28417033 then (q == 28394742) else (if q < 28437841 then (q == 28417033) else (q == 28437841))))))) else (if q < 29389759 then (if q < 28938074 then (if q < 28827369 then (if q < 28605832 then (if q < 28605037 then (q == 28503444) else (q == 28605037)) else (if q < 28608442 then (q == 28605832) else (if q < 28759685 then (q == 28608442) else (q == 28759685)))) else (if q < 28870685 then (if q < 28830271 then (q == 28827369) else (if q < 28851984 then (q == 28830271) else (q == 28851984))) else (if q < 28901104 then (q == 28870685) else (if q < 28936071 then (q == 28901104) else (q == 28936071))))) else (if q < 29185376 then (if q < 28997467 then (if q < 28938973 then (q == 28938074) else (if q < 28956915 then (q == 28938973) else (q == 28956915))) else (if q < 29106169 then (q == 28997467) else (if q < 29166535 then (q == 29106169) else (q == 29166535)))) else (if q < 29317778 then (if q < 29195214 then (q == 29185376) else (if q < 29272503 then (q == 29195214) else (q == 29272503))) else (if q < 29371022 then (q == 29317778) else (if q < 29389542 then (q == 29371022) else (q == 29389542)))))) else (if q < 29947852 then (if q < 29599519 then (if q < 29487876 then (if q < 29480339 then (q == 29389759) else (q == 29480339)) else (if q < 29506577 then (q == 29487876) else (if q < 29577806 then (q == 29506577) else (q == 29577806)))) else (if q < 29753307 then (if q < 29618220 then (q == 29599519) else (if q < 29685609 then (q == 29618220) else (q == 29685609))) else (if q < 29842659 then (q == 29753307) else (if q < 29942749 then (q == 29842659) else (q == 29942749))))) else (if q < 30120560 then (if q < 30009855 then (if q < 29950462 then (q == 29947852) else (if q < 29951361 then (q == 29950462) else (q == 29951361))) else (if q < 30071691 then (q == 30009855) else (if q < 30118557 then (q == 30071691) else (q == 30118557)))) else (if q < 30284891 then (if q < 30204992 then (q == 30120560) else (if q < 30207602 then (q == 30204992) else (q == 30207602))) else (if q < 30349021 then (q == 30284891) else (if q < 30361733 then (q == 30349021) else (q == 30361733)))))))) else (if q < 32732686 then (if q < 31585211 then (if q < 30954494 then (if q < 30697997 then (if q < 30500842 then (if q < 30500264 then (q == 30404832) else (q == 30500264)) else (if q < 30572028 then (q == 30500842) else (if q < 30590194 then (q == 30572028) else (q == 30590194)))) else (if q < 30837676 then (if q < 30765695 then (q == 30697997) else (if q < 30794360 then (q == 30765695) else (q == 30794360))) else (if q < 30868095 then (q == 30837676) else (if q < 30935793 then (q == 30868095) else (q == 30935793))))) else (if q < 31152367 then (if q < 31130338 then (if q < 30955137 then (q == 30954494) else (q == 30955137)) else (if q < 31132948 then (q == 31130338) else (if q < 31133526 then (q == 31132948) else (q == 31133526)))) else (if q < 31473568 then (if q < 31284769 then (q == 31152367) else (if q < 31395769 then (q == 31284769) else (q == 31395769))) else (if q < 31476509 then (q == 31473568) else (if q < 31513230 then (q == 31476509) else (q == 31513230)))))) else (if q < 32143304 then (if q < 31880483 then (if q < 31701130 then (if q < 31683328 then (q == 31585211) else (q == 31683328)) else (if q < 31702029 then (q == 31701130) else (if q < 31809650 then (q == 31702029) else (q == 31809650)))) else (if q < 31976846 then (if q < 31948181 then (q == 31880483) else (if q < 31966918 then (q == 31948181) else (q == 31966918))) else (if q < 32031661 then (q == 31976846) else (if q < 32034271 then (q == 32031661) else (q == 32034271))))) else (if q < 32467255 then (if q < 32251882 then (if q < 32145914 then (q == 32143304) else (if q < 32155500 then (q == 32145914) else (q == 32155500))) else (if q < 32316012 then (q == 32251882) else (if q < 32399545 then (q == 32316012) else (q == 32399545)))) else (if q < 32578255 then (if q < 32485956 then (q == 32467255) else (if q < 32557185 then (q == 32485956) else (q == 32557185))) else (if q < 32695716 then (q == 32578255) else (if q < 32716420 then (q == 32695716) else (q == 32716420))))))) else (if q < 33964292 then (if q < 33328400 then (if q < 33044049 then (if q < 32809975 then (if q < 32781806 then (q == 32732686) else (q == 32781806)) else (if q < 32883616 then (q == 32809975) else (if q < 32921485 then (q == 32883616) else (q == 32921485)))) else (if q < 33214147 then (if q < 33149047 then (q == 33044049) else (if q < 33167888 then (q == 33149047) else (q == 33167888))) else (if q < 33216757 then (q == 33214147) else (if q < 33325790 then (q == 33216757) else (q == 33325790))))) else (if q < 33582031 then (if q < 33479578 then (if q < 33414835 then (q == 33328400) else (if q < 33463955 then (q == 33414835) else (q == 33463955))) else (if q < 33480221 then (q == 33479578) else (if q < 33560318 then (q == 33480221) else (q == 33560318)))) else (if q < 33896582 then (if q < 33668121 then (q == 33582031) else (if q < 33669020 then (q == 33668121) else (q == 33669020))) else (if q < 33915172 then (q == 33896582) else (if q < 33933873 then (q == 33915172) else (q == 33933873)))))) else (if q < 34572706 then (if q < 34226535 then (if q < 34043190 then (if q < 33992461 then (q == 33964292) else (q == 33992461)) else (if q < 34050727 then (q == 34043190) else (if q < 34162370 then (q == 34050727) else (q == 34162370)))) else (if q < 34331533 then (if q < 34227113 then (q == 34226535) else (if q < 34229723 then (q == 34227113) else (q == 34229723))) else (if q < 34483354 then (q == 34331533) else (if q < 34491966 then (q == 34483354) else (q == 34491966))))) else (if q < 34850607 then (if q < 34680509 then (if q < 34662064 then (q == 34572706) else (if q < 34662707 then (q == 34662064) else (q == 34662707))) else (if q < 34681408 then (q == 34680509) else (if q < 34683411 then (q == 34681408) else (q == 34683411)))) else (if q < 35063115 then (if q < 34911872 then (q == 34850607) else (if q < 35011040 then (q == 34911872) else (q == 35011040))) else (if q < 35079068 then (q == 35063115) else (if q < 35116038 then (q == 35079068) else (q == 35116038))))))))) else (if q < 42601954 then (if q < 38058447 then (if q < 36511032 then (if q < 35695799 then (if q < 35495742 then (if q < 35409599 then (if q < 35239501 then (q == 35134879) else (q == 35239501)) else (if q < 35412209 then (q == 35409599) else (if q < 35430946 then (q == 35412209) else (q == 35430946)))) else (if q < 35674452 then (if q < 35498644 then (q == 35495742) else (if q < 35665840 then (q == 35498644) else (q == 35665840))) else (if q < 35692972 then (q == 35674452) else (if q < 35693189 then (q == 35692972) else (q == 35693189))))) else (if q < 36193526 then (if q < 35863573 then (if q < 35862995 then (q == 35695799) else (q == 35862995)) else (if q < 36125816 then (q == 35863573) else (if q < 36128426 then (q == 36125816) else (q == 36128426)))) else (if q < 36421987 then (if q < 36246179 then (q == 36193526) else (if q < 36298524 then (q == 36246179) else (q == 36298524))) else (if q < 36443334 then (q == 36421987) else (if q < 36458957 then (q == 36443334) else (q == 36458957)))))) else (if q < 37206492 then (if q < 36875961 then (if q < 36678228 then (if q < 36539697 then (q == 36511032) else (q == 36539697)) else (if q < 36764318 then (q == 36678228) else (if q < 36875458 then (q == 36764318) else (q == 36875458)))) else (if q < 37046059 then (if q < 36878863 then (q == 36875961) else (if q < 37030106 then (q == 36878863) else (q == 37030106))) else (if q < 37097790 then (q == 37046059) else (if q < 37141106 then (q == 37097790) else (q == 37141106))))) else (if q < 37641443 then (if q < 37310912 then (if q < 37258567 then (q == 37206492) else (if q < 37308302 then (q == 37258567) else (q == 37308302))) else (if q < 37446467 then (q == 37310912) else (if q < 37462733 then (q == 37446467) else (q == 37462733)))) else (if q < 37888641 then (if q < 37776998 then (q == 37641443) else (if q < 37779608 then (q == 37776998) else (q == 37779608))) else (if q < 37891251 then (q == 37888641) else (if q < 37946804 then (q == 37891251) else (q == 37946804))))))) else (if q < 40142256 then (if q < 38894384 then (if q < 38388978 then (if q < 38209625 then (if q < 38144882 then (q == 38058447) else (q == 38144882)) else (if q < 38212235 then (q == 38209625) else (if q < 38280276 then (q == 38212235) else (q == 38280276)))) else (if q < 38555312 then (if q < 38478023 then (q == 38388978) else (if q < 38527143 then (q == 38478023) else (q == 38527143))) else (if q < 38645219 then (q == 38555312) else (if q < 38789386 then (q == 38645219) else (q == 38789386))))) else (if q < 39394721 then (if q < 39224915 then (if q < 38959770 then (q == 38894384) else (if q < 39222013 then (q == 38959770) else (q == 39222013))) else (if q < 39225558 then (q == 39224915) else (if q < 39392111 then (q == 39225558) else (q == 39392111)))) else (if q < 39971551 then (if q < 39413458 then (q == 39394721) else (if q < 39641919 then (q == 39413458) else (q == 39641919))) else (if q < 39972450 then (q == 39971551) else (if q < 39975060 then (q == 39972450) else (q == 39975060)))))) else (if q < 41241079 then (if q < 40756377 then (if q < 40237303 then (if q < 40228691 then (q == 40142256) else (q == 40228691)) else (if q < 40404499 then (q == 40237303) else (if q < 40425846 then (q == 40404499) else (q == 40425846)))) else (if q < 40984838 then (if q < 40861375 then (q == 40756377) else (if q < 40983939 then (q == 40861375) else (q == 40983939))) else (if q < 41154037 then (q == 40984838) else (if q < 41189004 then (q == 41154037) else (q == 41189004))))) else (if q < 42166425 then (if q < 41608910 then (if q < 41419468 then (q == 41241079) else (if q < 41438309 then (q == 41419468) else (q == 41438309))) else (if q < 41871153 then (q == 41608910) else (if q < 41873763 then (q == 41871153) else (q == 41873763)))) else (if q < 42371490 then (if q < 42167003 then (q == 42166425) else (if q < 42204294 then (q == 42167003) else (q == 42204294))) else (if q < 42431856 then (q == 42371490) else (if q < 42509655 then (q == 42431856) else (q == 42509655)))))))) else (if q < 48344389 then (if q < 45263200 then (if q < 43954962 then (if q < 43067748 then (if q < 42843127 then (if q < 42621298 then (q == 42601954) else (q == 42621298)) else (if q < 42950930 then (q == 42843127) else (if q < 42951829 then (q == 42950930) else (q == 42951829)))) else (if q < 43349489 then (if q < 43179391 then (q == 43067748) else (if q < 43208070 then (q == 43179391) else (q == 43208070))) else (if q < 43614342 then (q == 43349489) else (if q < 43766163 then (q == 43614342) else (q == 43766163))))) else (if q < 44515665 then (if q < 44250234 then (if q < 43957572 then (q == 43954962) else (if q < 44133416 then (q == 43957572) else (q == 44133416))) else (if q < 44361877 then (q == 44250234) else (if q < 44398847 then (q == 44361877) else (q == 44398847)))) else (if q < 44967350 then (if q < 44705107 then (q == 44515665) else (if q < 44948649 then (q == 44705107) else (q == 44948649))) else (if q < 45034739 then (q == 44967350) else (if q < 45146382 then (q == 45034739) else (q == 45146382)))))) else (if q < 46934341 then (if q < 46149515 then (if q < 45698151 then (if q < 45581333 then (q == 45263200) else (q == 45581333)) else (if q < 45716888 then (q == 45698151) else (if q < 46047127 then (q == 45716888) else (q == 46047127)))) else (if q < 46445686 then (if q < 46217225 then (q == 46149515) else (if q < 46328868 then (q == 46217225) else (q == 46328868))) else (if q < 46482656 then (q == 46445686) else (if q < 46729276 then (q == 46482656) else (q == 46729276))))) else (if q < 47492434 then (if q < 47229613 then (if q < 47161903 then (q == 46934341) else (if q < 47164805 then (q == 47161903) else (q == 47164805))) else (if q < 47230191 then (q == 47229613) else (if q < 47332001 then (q == 47230191) else (q == 47332001)))) else (if q < 47912340 then (if q < 47495044 then (q == 47492434) else (if q < 47665142 then (q == 47495044) else (q == 47665142))) else (if q < 48177193 then (q == 47912340) else (if q < 48242579 then (q == 48177193) else (q == 48242579))))))) else (if q < 52395189 then (if q < 50144184 then (if q < 48813085 then (if q < 48674920 then (if q < 48412677 then (q == 48344389) else (q == 48412677)) else (if q < 48677530 then (q == 48674920) else (if q < 48696267 then (q == 48677530) else (q == 48696267)))) else (if q < 49245712 then (if q < 48924728 then (q == 48813085) else (if q < 49128894 then (q == 48924728) else (q == 49128894))) else (if q < 49425065 then (q == 49245712) else (if q < 49511500 then (q == 49425065) else (q == 49511500))))) else (if q < 51008537 then (if q < 50428198 then (if q < 50261002 then (q == 50144184) else (if q < 50311380 then (q == 50261002) else (q == 50311380))) else (if q < 50780076 then (q == 50428198) else (if q < 50891719 then (q == 50780076) else (q == 50891719)))) else (if q < 51894852 then (if q < 51212703 then (q == 51008537) else (if q < 51792464 then (q == 51212703) else (q == 51792464))) else (if q < 52225091 then (q == 51894852) else (if q < 52227993 then (q == 52225091) else (q == 52227993)))))) else (if q < 56958040 then (if q < 53407577 then (if q < 52975528 then (if q < 52907240 then (q == 52395189) else (q == 52907240)) else (if q < 53237771 then (q == 52975528) else (if q < 53240381 then (q == 53237771) else (q == 53240381)))) else (if q < 54991049 then (if q < 53987916 then (q == 53407577) else (if q < 54874231 then (q == 53987916) else (q == 54874231))) else (if q < 55432324 then (q == 54991049) else (if q < 56614810 then (q == 55432324) else (q == 56614810))))) else (if q < 60495512 then (if q < 58528521 then (if q < 57516133 then (q == 56958040) else (if q < 57970428 then (q == 57516133) else (q == 57970428))) else (if q < 58698619 then (q == 58528521) else (if q < 59711007 then (q == 58698619) else (q == 59711007)))) else (if q < 63261470 then (if q < 61177661 then (q == 60495512) else (if q < 61677998 then (q == 61177661) else (q == 61677998))) else (if q < 64273858 then (q == 63261470) else (if q < 66240849 then (q == 64273858) else (q == 66240849)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 248191262 17295624 hit5) (upCost.drop 0) 5 81534597 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 16) 2 66240849 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 16) 1 46708896 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 15) 2 66240849 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 66240849 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 66240849 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 15) 1 47008415 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 14) 2 66240849 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 66240849 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 66240849 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 14) 1 47499868 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 13) 2 66240849 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 2 66240849 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 2 66240849 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 13) 1 48045204 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 12) 2 66240849 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 13) 2 66240849 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 13) 2 66240849 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 12) 1 48239610 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 11) 2 66240849 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 12) 2 66240849 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 12) 2 66240849 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 11) 1 49312861 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 10) 2 66240849 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 11) 2 66240849 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 11) 2 66240849 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 10) 1 49548797 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 9) 2 66240849 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 10) 2 66240849 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 10) 2 66240849 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 9) 1 50043174 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 8) 2 66240849 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 9) 2 66240849 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 9) 2 66240849 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 8) 1 50301927 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 7) 2 66240849 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 8) 2 66240849 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 8) 2 66240849 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 7) 1 52026428 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 6) 2 66240849 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 7) 2 66240849 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 7) 2 66240849 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 6) 1 54071653 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 5) 2 66240849 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 6) 2 66240849 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 6) 2 66240849 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 5) 1 54831088 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 4) 2 66240849 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 5) 2 66240849 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 5) 2 66240849 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 4) 1 55226174 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 3) 2 66240849 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 4) 2 66240849 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 4) 2 66240849 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 3) 1 56047995 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 2) 2 66240849 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 3) 2 66240849 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 3) 2 66240849 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 2) 1 57362633 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 1) 2 66240849 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 2) 2 66240849 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 2) 2 66240849 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 1) 1 57823441 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 2 66240849 0 = false := by
  change scan (hit5) (8417408 :: downCost.drop 1) 2 66240849 0 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 1) 2 66240849 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 248191262 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 248191262 98830221 2 5 17295624 32589372 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := SparseExchangePoints.answer
