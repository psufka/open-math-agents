import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 252235976+77511705 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 30311880 then (if q < 25029857 then (if q < 22822990 then (if q < 22072845 then (if q < 21698264 then (if q < 21458377 then (if q < 21336112 then (if q < 21291957 then (if q < 21261147 then (q == 21258823) else (q == 21261147)) else (if q < 21325445 then (q == 21291957) else (if q < 21325953 then (q == 21325445) else (q == 21325953)))) else (if q < 21412288 then (if q < 21348943 then (q == 21336112) else (q == 21348943)) else (if q < 21436953 then (q == 21412288) else (if q < 21446723 then (q == 21436953) else (q == 21446723))))) else (if q < 21570186 then (if q < 21489187 then (if q < 21469803 then (q == 21458377) else (q == 21469803)) else (if q < 21489577 then (q == 21489187) else (if q < 21554414 then (q == 21489577) else (q == 21554414)))) else (if q < 21670144 then (if q < 21590298 then (q == 21570186) else (if q < 21600188 then (q == 21590298) else (q == 21600188))) else (if q < 21672754 then (q == 21670144) else (if q < 21675184 then (q == 21672754) else (q == 21675184)))))) else (if q < 21812998 then (if q < 21781787 then (if q < 21723651 then (if q < 21700267 then (q == 21698264) else (q == 21700267)) else (if q < 21751644 then (q == 21723651) else (if q < 21779578 then (q == 21751644) else (q == 21779578)))) else (if q < 21784397 then (if q < 21782188 then (q == 21781787) else (q == 21782188)) else (if q < 21795363 then (q == 21784397) else (if q < 21810388 then (q == 21795363) else (q == 21810388))))) else (if q < 21922031 then (if q < 21828649 then (if q < 21826427 then (q == 21812998) else (q == 21826427)) else (if q < 21891221 then (q == 21828649) else (if q < 21893831 then (q == 21891221) else (q == 21893831)))) else (if q < 22005715 then (if q < 21924641 then (q == 21922031) else (if q < 21979892 then (q == 21924641) else (q == 21979892))) else (if q < 22006226 then (q == 22005715) else (if q < 22023657 then (q == 22006226) else (q == 22023657))))))) else (if q < 22447802 then (if q < 22194258 then (if q < 22151735 then (if q < 22114928 then (if q < 22075455 then (q == 22072845) else (q == 22075455)) else (if q < 22115660 then (q == 22114928) else (if q < 22146470 then (q == 22115660) else (q == 22146470)))) else (if q < 22177122 then (if q < 22159180 then (q == 22151735) else (q == 22159180)) else (if q < 22184488 then (q == 22177122) else (if q < 22187098 then (q == 22184488) else (q == 22187098))))) else (if q < 22347723 then (if q < 22255172 then (if q < 22224362 then (q == 22194258) else (q == 22224362)) else (if q < 22261956 then (q == 22255172) else (if q < 22337833 then (q == 22261956) else (q == 22337833)))) else (if q < 22415421 then (if q < 22371169 then (q == 22347723) else (if q < 22408927 then (q == 22371169) else (q == 22408927))) else (if q < 22420289 then (q == 22415421) else (if q < 22434196 then (q == 22420289) else (q == 22434196)))))) else (if q < 22588702 then (if q < 22511413 then (if q < 22456501 then (if q < 22448458 then (q == 22447802) else (q == 22448458)) else (if q < 22459111 then (q == 22456501) else (if q < 22480603 then (q == 22459111) else (q == 22480603)))) else (if q < 22542898 then (if q < 22517629 then (q == 22511413) else (if q < 22529723 then (q == 22517629) else (q == 22529723))) else (if q < 22557892 then (q == 22542898) else (if q < 22560533 then (q == 22557892) else (q == 22560533))))) else (if q < 22753761 then (if q < 22612576 then (if q < 22609966 then (q == 22588702) else (q == 22609966)) else (if q < 22682532 then (q == 22612576) else (if q < 22712655 then (q == 22682532) else (q == 22712655)))) else (if q < 22789642 then (if q < 22773362 then (q == 22753761) else (if q < 22773870 then (q == 22773362) else (q == 22773870))) else (if q < 22791966 then (q == 22789642) else (if q < 22822776 then (q == 22791966) else (q == 22822776)))))))) else (if q < 23904418 then (if q < 23360111 then (if q < 23118061 then (if q < 22924605 then (if q < 22863195 then (if q < 22851159 then (q == 22822990) else (q == 22851159)) else (if q < 22894005 then (q == 22863195) else (if q < 22917720 then (q == 22894005) else (q == 22917720)))) else (if q < 23009491 then (if q < 22943107 then (q == 22924605) else (q == 22943107)) else (if q < 23018103 then (q == 23009491) else (if q < 23085233 then (q == 23018103) else (q == 23085233))))) else (if q < 23206646 then (if q < 23156462 then (if q < 23118704 then (q == 23118061) else (q == 23118704)) else (if q < 23162956 then (q == 23156462) else (if q < 23171568 then (q == 23162956) else (q == 23171568)))) else (if q < 23258305 then (if q < 23227495 then (q == 23206646) else (if q < 23228138 then (q == 23227495) else (q == 23228138))) else (if q < 23258948 then (q == 23258305) else (if q < 23274344 then (q == 23258948) else (q == 23274344)))))) else (if q < 23625039 then (if q < 23520762 then (if q < 23428475 then (if q < 23427809 then (q == 23360111) else (q == 23427809)) else (if q < 23460190 then (q == 23428475) else (if q < 23471574 then (q == 23460190) else (q == 23471574)))) else (if q < 23556553 then (if q < 23521405 then (q == 23520762) else (if q < 23537177 then (q == 23521405) else (q == 23537177))) else (if q < 23557289 then (q == 23556553) else (if q < 23581940 then (q == 23557289) else (q == 23581940))))) else (if q < 23785750 then (if q < 23665255 then (if q < 23642175 then (q == 23625039) else (q == 23642175)) else (if q < 23674107 then (q == 23665255) else (if q < 23690642 then (q == 23674107) else (q == 23690642)))) else (if q < 23865596 then (if q < 23793418 then (q == 23785750) else (if q < 23795640 then (q == 23793418) else (q == 23795640))) else (if q < 23868206 then (q == 23865596) else (if q < 23895719 then (q == 23868206) else (q == 23895719))))))) else (if q < 24540310 then (if q < 24175344 then (if q < 24008450 then (if q < 23975030 then (if q < 23946883 then (q == 23904418) else (q == 23946883)) else (if q < 23977640 then (q == 23975030) else (if q < 24005840 then (q == 23977640) else (q == 24005840)))) else (if q < 24046962 then (if q < 24021879 then (q == 24008450) else (q == 24021879)) else (if q < 24057883 then (q == 24046962) else (if q < 24130449 then (q == 24057883) else (q == 24130449))))) else (if q < 24270907 then (if q < 24239883 then (if q < 24219109 then (q == 24175344) else (q == 24219109)) else (if q < 24268297 then (q == 24239883) else (if q < 24270693 then (q == 24268297) else (q == 24270693)))) else (if q < 24372574 then (if q < 24304824 then (q == 24270907) else (if q < 24372522 then (q == 24304824) else (q == 24372522))) else (if q < 24421642 then (q == 24372574) else (if q < 24533150 then (q == 24421642) else (q == 24533150)))))) else (if q < 24805418 then (if q < 24679646 then (if q < 24649523 then (if q < 24542920 then (q == 24540310) else (q == 24542920)) else (if q < 24651953 then (q == 24649523) else (if q < 24654563 then (q == 24651953) else (q == 24654563)))) else (if q < 24758957 then (if q < 24693775 then (q == 24679646) else (if q < 24696385 then (q == 24693775) else (q == 24696385))) else (if q < 24789767 then (q == 24758957) else (if q < 24796464 then (q == 24789767) else (q == 24796464))))) else (if q < 24908107 then (if q < 24876392 then (if q < 24808028 then (q == 24805418) else (q == 24808028)) else (if q < 24877984 then (q == 24876392) else (if q < 24879987 then (q == 24877984) else (q == 24879987)))) else (if q < 24989421 then (if q < 24985094 then (q == 24908107) else (if q < 24987418 then (q == 24985094) else (q == 24987418))) else (if q < 25018228 then (q == 24989421) else (if q < 25020231 then (q == 25018228) else (q == 25020231))))))))) else (if q < 27750153 then (if q < 26320345 then (if q < 25627522 then (if q < 25331455 then (if q < 25280685 then (if q < 25120057 then (if q < 25052224 then (q == 25029857) else (q == 25052224)) else (if q < 25138559 then (q == 25120057) else (if q < 25241335 then (q == 25138559) else (q == 25241335)))) else (if q < 25290455 then (if q < 25282688 then (q == 25280685) else (q == 25282688)) else (if q < 25307957 then (q == 25290455) else (if q < 25318624 then (q == 25307957) else (q == 25318624))))) else (if q < 25471699 then (if q < 25427181 then (if q < 25394800 then (q == 25331455) else (q == 25394800)) else (if q < 25440889 then (q == 25427181) else (if q < 25443920 then (q == 25440889) else (q == 25443920)))) else (if q < 25543999 then (if q < 25472089 then (q == 25471699) else (if q < 25494879 then (q == 25472089) else (q == 25494879))) else (if q < 25552698 then (q == 25543999) else (if q < 25623927 then (q == 25552698) else (q == 25623927)))))) else (if q < 25988870 then (if q < 25752741 then (if q < 25706163 then (if q < 25641098 then (q == 25627522) else (q == 25641098)) else (if q < 25734156 then (q == 25706163) else (if q < 25736956 then (q == 25734156) else (q == 25736956)))) else (if q < 25869559 then (if q < 25767766 then (q == 25752741) else (if q < 25777392 then (q == 25767766) else (q == 25777392))) else (if q < 25892375 then (q == 25869559) else (if q < 25988227 then (q == 25892375) else (q == 25988227))))) else (if q < 26141692 then (if q < 26030223 then (if q < 26001809 then (q == 25988870) else (q == 26001809)) else (if q < 26032619 then (q == 26030223) else (if q < 26097440 then (q == 26032619) else (q == 26097440)))) else (if q < 26237684 then (if q < 26142335 then (q == 26141692) else (if q < 26206874 then (q == 26142335) else (q == 26206874))) else (if q < 26242414 then (q == 26237684) else (if q < 26295076 then (q == 26242414) else (q == 26295076))))))) else (if q < 26985219 then (if q < 26749344 then (if q < 26650876 then (if q < 26430314 then (if q < 26388633 then (q == 26320345) else (q == 26388633)) else (if q < 26500141 then (q == 26430314) else (if q < 26639910 then (q == 26500141) else (q == 26639910)))) else (if q < 26735762 then (if q < 26653486 then (q == 26650876) else (q == 26653486)) else (if q < 26736273 then (q == 26735762) else (if q < 26738372 then (q == 26736273) else (q == 26738372))))) else (if q < 26845707 then (if q < 26763455 then (if q < 26755874 then (q == 26749344) else (q == 26755874)) else (if q < 26780154 then (q == 26763455) else (if q < 26844975 then (q == 26780154) else (q == 26844975)))) else (if q < 26889227 then (if q < 26875098 then (q == 26845707) else (if q < 26876517 then (q == 26875098) else (q == 26876517))) else (if q < 26891837 then (q == 26889227) else (if q < 26954409 then (q == 26891837) else (q == 26954409)))))) else (if q < 27336116 then (if q < 27138974 then (if q < 27000615 then (if q < 26991916 then (q == 26985219) else (q == 26991916)) else (if q < 27042611 then (q == 27000615) else (if q < 27075439 then (q == 27042611) else (q == 27075439)))) else (if q < 27215683 then (if q < 27154080 then (q == 27138974) else (if q < 27184873 then (q == 27154080) else (q == 27184873))) else (if q < 27226682 then (q == 27215683) else (if q < 27247676 then (q == 27226682) else (q == 27247676))))) else (if q < 27503409 then (if q < 27401021 then (if q < 27366926 then (q == 27336116) else (q == 27366926)) else (if q < 27442702 then (q == 27401021) else (if q < 27478140 then (q == 27442702) else (q == 27478140)))) else (if q < 27629383 then (if q < 27510990 then (q == 27503409) else (if q < 27519689 then (q == 27510990) else (q == 27519689))) else (if q < 27673154 then (q == 27629383) else (if q < 27748150 then (q == 27673154) else (q == 27748150)))))))) else (if q < 28916006 then (if q < 28355086 then (if q < 27976184 then (if q < 27859366 then (if q < 27773233 then (if q < 27768262 then (q == 27750153) else (q == 27768262)) else (if q < 27775843 then (q == 27773233) else (if q < 27836550 then (q == 27775843) else (q == 27836550)))) else (if q < 27901615 then (if q < 27878231 then (q == 27859366) else (q == 27878231)) else (if q < 27903618 then (q == 27901615) else (if q < 27968800 then (q == 27903618) else (q == 27968800))))) else (if q < 28116428 then (if q < 28085618 then (if q < 27999610 then (q == 27976184) else (q == 27999610)) else (if q < 28087827 then (q == 28085618) else (if q < 28098793 then (q == 28087827) else (q == 28098793)))) else (if q < 28228071 then (if q < 28197261 then (q == 28116428) else (if q < 28201621 then (q == 28197261) else (q == 28201621))) else (if q < 28262067 then (q == 28228071) else (if q < 28287336 then (q == 28262067) else (q == 28287336)))))) else (if q < 28716335 then (if q < 28515797 then (if q < 28404154 then (if q < 28378885 then (q == 28355086) else (q == 28378885)) else (if q < 28490528 then (q == 28404154) else (if q < 28497688 then (q == 28490528) else (q == 28497688)))) else (if q < 28625766 then (if q < 28523378 then (q == 28515797) else (if q < 28606901 then (q == 28523378) else (q == 28606901))) else (if q < 28651153 then (q == 28625766) else (if q < 28674599 then (q == 28651153) else (q == 28674599))))) else (if q < 28814843 then (if q < 28747145 then (if q < 28723719 then (q == 28716335) else (q == 28723719)) else (if q < 28762541 then (q == 28747145) else (if q < 28784033 then (q == 28762541) else (q == 28784033)))) else (if q < 28848938 then (if q < 28833153 then (q == 28814843) else (if q < 28846328 then (q == 28833153) else (q == 28846328))) else (if q < 28863963 then (q == 28848938) else (if q < 28890619 then (q == 28863963) else (q == 28890619))))))) else (if q < 29735253 then (if q < 29422134 then (if q < 29102569 then (if q < 28967606 then (if q < 28958907 then (q == 28916006) else (q == 28958907)) else (if q < 29009602 then (q == 28967606) else (if q < 29077300 then (q == 29009602) else (q == 29077300)))) else (if q < 29126420 then (if q < 29121071 then (q == 29102569) else (q == 29121071)) else (if q < 29221150 then (q == 29126420) else (if q < 29409693 then (q == 29221150) else (q == 29409693))))) else (if q < 29606439 then (if q < 29526511 then (if q < 29510076 then (q == 29422134) else (q == 29510076)) else (if q < 29531568 then (q == 29526511) else (if q < 29562378 then (q == 29531568) else (q == 29562378)))) else (if q < 29663541 then (if q < 29610034 then (q == 29606439) else (if q < 29638154 then (q == 29610034) else (q == 29638154))) else (if q < 29715141 then (q == 29663541) else (if q < 29719468 then (q == 29715141) else (q == 29719468)))))) else (if q < 30052609 then (if q < 29868606 then (if q < 29759904 then (if q < 29750278 then (q == 29735253) else (q == 29750278)) else (if q < 29824835 then (q == 29759904) else (if q < 29852071 then (q == 29824835) else (q == 29852071)))) else (if q < 29968685 then (if q < 29943175 then (q == 29868606) else (if q < 29945605 then (q == 29943175) else (q == 29945605))) else (if q < 29971295 then (q == 29968685) else (if q < 30012735 then (q == 29971295) else (q == 30012735))))) else (if q < 30164252 then (if q < 30083419 then (if q < 30054818 then (q == 30052609) else (q == 30054818)) else (if q < 30096848 then (q == 30083419) else (if q < 30099070 then (q == 30096848) else (q == 30099070)))) else (if q < 30224926 then (if q < 30171636 then (q == 30164252) else (if q < 30195062 then (q == 30171636) else (q == 30195062))) else (if q < 30250313 then (q == 30224926) else (if q < 30281070 then (q == 30250313) else (q == 30281070)))))))))) else (if q < 36523840 then (if q < 32966806 then (if q < 31703098 then (if q < 30999815 then (if q < 30731856 then (if q < 30574337 then (if q < 30371145 then (if q < 30345876 then (q == 30311880) else (q == 30345876)) else (if q < 30457519 then (q == 30371145) else (if q < 30482788 then (q == 30457519) else (q == 30482788)))) else (if q < 30622422 then (if q < 30599606 then (q == 30574337) else (q == 30599606)) else (if q < 30690710 then (q == 30622422) else (if q < 30729532 then (q == 30690710) else (q == 30729532))))) else (if q < 30857610 then (if q < 30800144 then (if q < 30762666 then (q == 30731856) else (q == 30762666)) else (if q < 30830954 then (q == 30800144) else (if q < 30846350 then (q == 30830954) else (q == 30846350)))) else (if q < 30955563 then (if q < 30882997 then (q == 30857610) else (if q < 30952953 then (q == 30882997) else (q == 30952953))) else (if q < 30957993 then (q == 30955563) else (if q < 30974428 then (q == 30957993) else (q == 30974428)))))) else (if q < 31355654 then (if q < 31093197 then (if q < 31057951 then (if q < 31025123 then (q == 30999815) else (q == 31025123)) else (if q < 31062387 then (q == 31057951) else (if q < 31064997 then (q == 31062387) else (q == 31064997)))) else (if q < 31111458 then (if q < 31093411 then (q == 31093197) else (if q < 31095807 then (q == 31093411) else (q == 31095807))) else (if q < 31167385 then (q == 31111458) else (if q < 31198195 then (q == 31167385) else (q == 31198195))))) else (if q < 31493502 then (if q < 31383533 then (if q < 31358264 then (q == 31355654) else (q == 31358264)) else (if q < 31460652 then (q == 31383533) else (if q < 31477067 then (q == 31460652) else (q == 31477067)))) else (if q < 31605145 then (if q < 31544765 then (q == 31493502) else (if q < 31593885 then (q == 31544765) else (q == 31593885))) else (if q < 31630532 then (q == 31605145) else (if q < 31698230 then (q == 31630532) else (q == 31698230))))))) else (if q < 32480200 then (if q < 32105799 then (if q < 31819062 then (if q < 31747350 then (if q < 31721963 then (q == 31703098) else (q == 31721963)) else (if q < 31805486 then (q == 31747350) else (if q < 31812532 then (q == 31805486) else (q == 31812532)))) else (if q < 31914920 then (if q < 31843342 then (q == 31819062) else (q == 31843342)) else (if q < 31945730 then (q == 31914920) else (if q < 32070339 then (q == 31945730) else (q == 32070339))))) else (if q < 32248061 then (if q < 32179773 then (if q < 32138627 then (q == 32105799) else (q == 32138627)) else (if q < 32208187 then (q == 32179773) else (if q < 32210583 then (q == 32208187) else (q == 32210583)))) else (if q < 32400870 then (if q < 32278871 then (q == 32248061) else (if q < 32292300 then (q == 32278871) else (q == 32292300))) else (if q < 32445765 then (q == 32400870) else (if q < 32473040 then (q == 32445765) else (q == 32473040)))))) else (if q < 32803571 then (if q < 32566597 then (if q < 32510304 then (if q < 32505890 then (q == 32480200) else (q == 32505890)) else (if q < 32541114 then (q == 32510304) else (if q < 32541328 then (q == 32541114) else (q == 32541328)))) else (if q < 32698847 then (if q < 32589413 then (q == 32566597) else (if q < 32633665 then (q == 32589413) else (q == 32633665))) else (if q < 32706231 then (q == 32698847) else (if q < 32729657 then (q == 32706231) else (q == 32729657))))) else (if q < 32831450 then (if q < 32815665 then (if q < 32813341 then (q == 32803571) else (q == 32813341)) else (if q < 32817874 then (q == 32815665) else (if q < 32828840 then (q == 32817874) else (q == 32828840)))) else (if q < 32927308 then (if q < 32846475 then (q == 32831450) else (if q < 32924984 then (q == 32846475) else (q == 32924984))) else (if q < 32941419 then (q == 32927308) else (if q < 32958118 then (q == 32941419) else (q == 32958118)))))))) else (if q < 34673222 then (if q < 33646053 then (if q < 33260449 then (if q < 33148405 then (if q < 33041802 then (if q < 32992114 then (q == 32966806) else (q == 32992114)) else (if q < 33078449 then (q == 33041802) else (if q < 33108932 then (q == 33078449) else (q == 33108932)))) else (if q < 33195267 then (if q < 33151015 then (q == 33148405) else (q == 33151015)) else (if q < 33220575 then (q == 33195267) else (if q < 33257839 then (q == 33220575) else (q == 33257839))))) else (if q < 33514080 then (if q < 33291259 then (if q < 33288649 then (q == 33260449) else (q == 33288649)) else (if q < 33404646 then (q == 33291259) else (if q < 33492588 then (q == 33404646) else (q == 33492588)))) else (if q < 33553716 then (if q < 33544890 then (q == 33514080) else (if q < 33551106 then (q == 33544890) else (q == 33551106))) else (if q < 33560876 then (q == 33553716) else (if q < 33578985 then (q == 33560876) else (q == 33578985)))))) else (if q < 34037330 then (if q < 33825729 then (if q < 33714341 then (if q < 33688954 then (q == 33646053) else (q == 33688954)) else (if q < 33807347 then (q == 33714341) else (if q < 33823119 then (q == 33807347) else (q == 33823119)))) else (if q < 33953807 then (if q < 33928117 then (q == 33825729) else (if q < 33951197 then (q == 33928117) else (q == 33951197))) else (if q < 33976584 then (q == 33953807) else (if q < 33979194 then (q == 33976584) else (q == 33979194))))) else (if q < 34263582 then (if q < 34146764 then (if q < 34081582 then (q == 34037330) else (q == 34081582)) else (if q < 34154148 then (q == 34146764) else (if q < 34177574 then (q == 34154148) else (q == 34177574)))) else (if q < 34556849 then (if q < 34294392 then (q == 34263582) else (if q < 34440031 then (q == 34294392) else (q == 34440031))) else (if q < 34573264 then (q == 34556849) else (if q < 34590766 then (q == 34573264) else (q == 34590766))))))) else (if q < 35424501 then (if q < 34925109 then (if q < 34784865 then (if q < 34701342 then (if q < 34675652 then (q == 34673222) else (q == 34675652)) else (if q < 34726729 then (q == 34701342) else (if q < 34782656 then (q == 34726729) else (q == 34782656)))) else (if q < 34829117 then (if q < 34813466 then (q == 34784865) else (q == 34813466)) else (if q < 34894299 then (q == 34829117) else (if q < 34901683 then (q == 34894299) else (q == 34901683))))) else (if q < 35075923 then (if q < 35008793 then (if q < 34940505 then (q == 34925109) else (q == 34940505)) else (if q < 35011117 then (q == 35008793) else (if q < 35041927 then (q == 35011117) else (q == 35041927)))) else (if q < 35187566 then (if q < 35093970 then (q == 35075923) else (if q < 35162258 then (q == 35093970) else (q == 35162258))) else (if q < 35271036 then (q == 35187566) else (if q < 35304384 then (q == 35271036) else (q == 35304384)))))) else (if q < 36018571 then (if q < 35688040 then (if q < 35576397 then (if q < 35459579 then (q == 35424501) else (q == 35459579)) else (if q < 35613044 then (q == 35576397) else (if q < 35685610 then (q == 35613044) else (q == 35685610)))) else (if q < 35795044 then (if q < 35713123 then (q == 35688040) else (if q < 35729862 then (q == 35713123) else (q == 35729862))) else (if q < 35825854 then (q == 35795044) else (if q < 35841505 then (q == 35825854) else (q == 35841505))))) else (if q < 36172036 then (if q < 36038683 then (if q < 36021181 then (q == 36018571) else (q == 36021181)) else (if q < 36088311 then (q == 36038683) else (if q < 36121139 then (q == 36088311) else (q == 36121139)))) else (if q < 36261383 then (if q < 36174646 then (q == 36172036) else (if q < 36230573 then (q == 36174646) else (q == 36230573))) else (if q < 36274812 then (q == 36261383) else (if q < 36428277 then (q == 36274812) else (q == 36428277))))))))) else (if q < 42827270 then (if q < 39144770 then (if q < 37655031 then (if q < 37133527 then (if q < 36978108 then (if q < 36786218 then (if q < 36674575 then (q == 36523840) else (q == 36674575)) else (if q < 36868674 then (q == 36786218) else (if q < 36907496 then (q == 36868674) else (q == 36907496)))) else (if q < 37024314 then (if q < 37008918 then (q == 36978108) else (q == 37008918)) else (if q < 37060961 then (q == 37024314) else (if q < 37130917 then (q == 37060961) else (q == 37130917))))) else (if q < 37271161 then (if q < 37177779 then (if q < 37161040 then (q == 37133527) else (q == 37161040)) else (if q < 37240351 then (q == 37177779) else (if q < 37242961 then (q == 37240351) else (q == 37242961)))) else (if q < 37533618 then (if q < 37271375 then (q == 37271161) else (if q < 37273771 then (q == 37271375) else (q == 37273771))) else (if q < 37536228 then (q == 37533618) else (if q < 37543388 then (q == 37536228) else (q == 37543388)))))) else (if q < 38122492 then (if q < 37808496 then (if q < 37696853 then (if q < 37686963 then (q == 37655031) else (q == 37686963)) else (if q < 37771849 then (q == 37696853) else (if q < 37796932 then (q == 37771849) else (q == 37796932)))) else (if q < 37925314 then (if q < 37881062 then (q == 37808496) else (if q < 37908575 then (q == 37881062) else (q == 37908575))) else (if q < 37990496 then (q == 37925314) else (if q < 38021306 then (q == 37990496) else (q == 38021306))))) else (if q < 38870027 then (if q < 38555776 then (if q < 38283763 then (q == 38122492) else (q == 38283763)) else (if q < 38709241 then (q == 38555776) else (if q < 38809320 then (q == 38709241) else (q == 38809320)))) else (if q < 39002277 then (if q < 38892843 then (q == 38870027) else (if q < 38991305 then (q == 38892843) else (q == 38991305))) else (if q < 39033087 then (q == 39002277) else (if q < 39134880 then (q == 39033087) else (q == 39134880))))))) else (if q < 40976652 then (if q < 40154548 then (if q < 39882415 then (if q < 39295544 then (if q < 39244849 then (q == 39144770) else (q == 39244849)) else (if q < 39653954 then (q == 39295544) else (if q < 39738840 then (q == 39653954) else (q == 39738840)))) else (if q < 39992384 then (if q < 39892305 then (q == 39882415) else (q == 39892305)) else (if q < 40001083 then (q == 39992384) else (if q < 40003693 then (q == 40001083) else (q == 40003693))))) else (if q < 40481004 then (if q < 40257237 then (if q < 40157158 then (q == 40154548) else (q == 40157158)) else (if q < 40340760 then (q == 40257237) else (if q < 40450194 then (q == 40340760) else (q == 40450194)))) else (if q < 40768730 then (if q < 40743461 then (q == 40481004) else (if q < 40751228 then (q == 40743461) else (q == 40751228))) else (if q < 40776311 then (q == 40768730) else (if q < 40904693 then (q == 40776311) else (q == 40904693)))))) else (if q < 41849406 then (if q < 41116896 then (if q < 41086086 then (if q < 41004772 then (q == 40976652) else (q == 41004772)) else (if q < 41088295 then (q == 41086086) else (if q < 41101871 then (q == 41088295) else (q == 41101871)))) else (if q < 41379353 then (if q < 41197729 then (q == 41116896) else (if q < 41228539 then (q == 41197729) else (q == 41228539))) else (if q < 41490996 then (q == 41379353) else (if q < 41763009 then (q == 41490996) else (q == 41763009))))) else (if q < 42129284 then (if q < 41916474 then (if q < 41891087 then (q == 41849406) else (q == 41891087)) else (if q < 41989040 then (q == 41916474) else (if q < 42098474 then (q == 41989040) else (q == 42098474)))) else (if q < 42424569 then (if q < 42224228 then (q == 42129284) else (if q < 42391741 then (q == 42224228) else (q == 42391741))) else (if q < 42534003 then (q == 42424569) else (if q < 42564813 then (q == 42534003) else (q == 42564813)))))))) else (if q < 46195735 then (if q < 44111926 then (if q < 43574805 then (if q < 43281538 then (if q < 42971763 then (if q < 42852539 then (q == 42827270) else (q == 42852539)) else (if q < 43172104 then (q == 42971763) else (if q < 43210926 then (q == 43172104) else (q == 43210926)))) else (if q < 43364391 then (if q < 43312348 then (q == 43281538) else (q == 43312348)) else (if q < 43436957 then (q == 43364391) else (if q < 43546391 then (q == 43436957) else (q == 43546391))))) else (if q < 43956031 then (if q < 43839658 then (if q < 43577201 then (q == 43574805) else (q == 43577201)) else (if q < 43846818 then (q == 43839658) else (if q < 43864927 then (q == 43846818) else (q == 43864927)))) else (if q < 44000283 then (if q < 43958461 then (q == 43956031) else (if q < 43974896 then (q == 43958461) else (q == 43974896))) else (if q < 44065465 then (q == 44000283) else (if q < 44096275 then (q == 44065465) else (q == 44096275)))))) else (if q < 45211051 then (if q < 44587193 then (if q < 44293926 then (if q < 44184492 then (q == 44111926) else (q == 44184492)) else (if q < 44324736 then (q == 44293926) else (if q < 44358732 then (q == 44324736) else (q == 44358732)))) else (if q < 45012671 then (if q < 44859206 then (q == 44587193) else (if q < 44987284 then (q == 44859206) else (q == 44987284))) else (if q < 45070807 then (q == 45012671) else (if q < 45180241 then (q == 45070807) else (q == 45180241))))) else (if q < 45513382 then (if q < 45403948 then (if q < 45294735 then (q == 45211051) else (q == 45294735)) else (if q < 45448200 then (q == 45403948) else (if q < 45473508 then (q == 45448200) else (q == 45473508)))) else (if q < 45831918 then (if q < 45544192 then (q == 45513382) else (if q < 45806649 then (q == 45544192) else (q == 45806649))) else (if q < 46042270 then (q == 45831918) else (if q < 46151483 then (q == 46042270) else (q == 46151483))))))) else (if q < 48427579 then (if q < 47154616 then (if q < 46554184 then (if q < 46291727 then (if q < 46260917 then (q == 46195735) else (q == 46260917)) else (if q < 46307123 then (q == 46291727) else (if q < 46460588 then (q == 46307123) else (q == 46460588)))) else (if q < 46954275 then (if q < 46826197 then (q == 46554184) else (q == 46826197)) else (if q < 46979662 then (q == 46954275) else (if q < 47054658 then (q == 46979662) else (q == 47054658))))) else (if q < 47940973 then (if q < 47264050 then (if q < 47208123 then (q == 47154616) else (q == 47208123)) else (if q < 47294860 then (q == 47264050) else (if q < 47557317 then (q == 47294860) else (q == 47557317)))) else (if q < 48274114 then (if q < 48094438 then (q == 47940973) else (if q < 48167004 then (q == 48094438) else (q == 48167004))) else (if q < 48276438 then (q == 48274114) else (if q < 48307248 then (q == 48276438) else (q == 48307248)))))) else (if q < 51190635 then (if q < 50133995 then (if q < 49021649 then (if q < 48569705 then (q == 48427579) else (q == 48569705)) else (if q < 49175114 then (q == 49021649) else (if q < 50024782 then (q == 49175114) else (q == 50024782)))) else (if q < 50274239 then (if q < 50178247 then (q == 50133995) else (if q < 50243429 then (q == 50178247) else (q == 50243429))) else (if q < 50536696 then (q == 50274239) else (if q < 51037170 then (q == 50536696) else (q == 51037170))))) else (if q < 56437425 then (if q < 53004161 then (if q < 52135348 then (q == 51190635) else (q == 52135348)) else (if q < 53157626 then (q == 53004161) else (if q < 53257705 then (q == 53157626) else (q == 53257705)))) else (if q < 56840126 then (if q < 56546859 then (q == 56437425) else (if q < 56577669 then (q == 56546859) else (q == 56577669))) else (if q < 59307591 then (q == 56840126) else (if q < 59461056 then (q == 59307591) else (q == 59461056)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 252235976 21207529 hit4) (upCost.drop 0) 4 56304176 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 14) 2 59461056 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 14) 1 39929103 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 13) 2 59461056 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 59461056 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 59461056 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 13) 1 40228622 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 12) 2 59461056 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 59461056 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 59461056 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 12) 1 40720075 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 11) 2 59461056 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 59461056 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 59461056 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 11) 1 41265411 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 10) 2 59461056 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 59461056 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 59461056 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 10) 1 41459817 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 9) 2 59461056 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 59461056 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 59461056 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 9) 1 42533068 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 8) 2 59461056 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 59461056 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 59461056 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 8) 1 42769004 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 7) 2 59461056 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 59461056 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 59461056 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 7) 1 43263381 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 6) 2 59461056 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 59461056 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 59461056 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 6) 1 43522134 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 5) 2 59461056 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 59461056 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 59461056 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 5) 1 45246635 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 4) 2 59461056 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 2 59461056 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 2 59461056 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 4) 1 47291860 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 3) 2 59461056 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 4) 2 59461056 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 4) 2 59461056 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 3) 1 48051295 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 2) 2 59461056 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 3) 2 59461056 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 3) 2 59461056 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 2) 1 48446381 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 1) 2 59461056 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 2) 2 59461056 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 2) 2 59461056 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 1) 1 49268202 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 2 59461056 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 1) 2 59461056 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 1) 2 59461056 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 252235976 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 252235976 77511705 2 4 21207529 18050649 downCost upCost queries hit4 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3 := SparseExchangePoints.answer
