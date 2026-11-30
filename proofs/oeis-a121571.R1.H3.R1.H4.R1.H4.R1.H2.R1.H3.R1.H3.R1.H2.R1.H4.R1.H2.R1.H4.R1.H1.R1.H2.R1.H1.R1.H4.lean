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
private theorem qBound : ∀ q ∈ queries, q ≤ 242256035+104765448 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 38979276 then (if q < 33793524 then (if q < 31775101 then (if q < 30950182 then (if q < 30551623 then (if q < 30261581 then (if q < 30202647 then (if q < 30132639 then (q == 30132061) else (if q < 30141251 then (q == 30132639) else (q == 30141251))) else (if q < 30221991 then (q == 30202647) else (if q < 30243061 then (q == 30221991) else (q == 30243061)))) else (if q < 30394882 then (if q < 30311349 then (q == 30261581) else (if q < 30329291 then (q == 30311349) else (q == 30329291))) else (if q < 30474781 then (if q < 30397492 then (q == 30394882) else (q == 30397492)) else (if q < 30477683 then (q == 30474781) else (q == 30477683))))) else (if q < 30711757 then (if q < 30594722 then (if q < 30557752 then (q == 30551623) else (if q < 30567590 then (q == 30557752) else (q == 30567590))) else (if q < 30644879 then (if q < 30594939 then (q == 30594722) else (q == 30594939)) else (if q < 30695608 then (q == 30644879) else (q == 30695608)))) else (if q < 30780084 then (if q < 30712400 then (q == 30711757) else (if q < 30762135 then (q == 30712400) else (q == 30762135))) else (if q < 30823400 then (if q < 30814788 then (q == 30780084) else (q == 30814788)) else (if q < 30878953 then (q == 30823400) else (q == 30878953)))))) else (if q < 31342474 then (if q < 31215035 then (if q < 31079641 then (if q < 30990596 then (q == 30950182) else (if q < 31027566 then (q == 30990596) else (q == 31027566))) else (if q < 31145027 then (if q < 31144384 then (q == 31079641) else (q == 31144384)) else (if q < 31147929 then (q == 31145027) else (q == 31147929)))) else (if q < 31276871 then (if q < 31225218 then (q == 31215035) else (if q < 31233772 then (q == 31225218) else (q == 31233772))) else (if q < 31323737 then (if q < 31315125 then (q == 31276871) else (q == 31315125)) else (if q < 31342257 then (q == 31323737) else (q == 31342257))))) else (if q < 31598715 then (if q < 31459292 then (if q < 31410172 then (q == 31342474) else (if q < 31444067 then (q == 31410172) else (q == 31444067))) else (if q < 31577368 then (if q < 31490071 then (q == 31459292) else (q == 31490071)) else (if q < 31579978 then (q == 31577368) else (q == 31579978)))) else (if q < 31666399 then (if q < 31657267 then (q == 31598715) else (if q < 31663458 then (q == 31657267) else (q == 31663458))) else (if q < 31715533 then (if q < 31707996 then (q == 31666399) else (q == 31707996)) else (if q < 31734109 then (q == 31715533) else (q == 31734109))))))) else (if q < 32906310 then (if q < 32326870 then (if q < 32009145 then (if q < 31891919 then (if q < 31777208 then (q == 31775101) else (if q < 31827176 then (q == 31777208) else (q == 31827176))) else (if q < 31962570 then (if q < 31912763 then (q == 31891919) else (q == 31912763)) else (if q < 31999540 then (q == 31962570) else (q == 31999540)))) else (if q < 32157707 then (if q < 32024406 then (q == 32009145) else (if q < 32156808 then (q == 32024406) else (q == 32156808))) else (if q < 32210052 then (if q < 32160317 then (q == 32157707) else (q == 32160317)) else (if q < 32237606 then (q == 32210052) else (q == 32237606))))) else (if q < 32675846 then (if q < 32345607 then (if q < 32327513 then (q == 32326870) else (if q < 32345390 then (q == 32327513) else (q == 32345390))) else (if q < 32441772 then (if q < 32348217 then (q == 32345607) else (q == 32348217)) else (if q < 32524743 then (q == 32441772) else (q == 32524743)))) else (if q < 32747075 then (if q < 32678748 then (q == 32675846) else (if q < 32681689 then (q == 32678748) else (q == 32681689))) else (if q < 32845944 then (if q < 32790391 then (q == 32747075) else (q == 32790391)) else (if q < 32848885 then (q == 32845944) else (q == 32848885)))))) else (if q < 33357995 then (if q < 33111375 then (if q < 32957587 then (if q < 32907209 then (q == 32906310) else (if q < 32925151 then (q == 32907209) else (q == 32925151))) else (if q < 33074405 then (if q < 33046632 then (q == 32957587) else (q == 33046632)) else (if q < 33095752 then (q == 33074405) else (q == 33095752)))) else (if q < 33182026 then (if q < 33123921 then (q == 33111375) else (if q < 33163450 then (q == 33123921) else (q == 33163450))) else (if q < 33339294 then (if q < 33317581 then (q == 33182026) else (q == 33317581)) else (if q < 33357778 then (q == 33339294) else (q == 33357778))))) else (if q < 33604725 then (if q < 33429224 then (if q < 33360680 then (q == 33357995) else (if q < 33426283 then (q == 33360680) else (q == 33426283))) else (if q < 33527876 then (if q < 33457062 then (q == 33429224) else (q == 33457062)) else (if q < 33600023 then (q == 33527876) else (q == 33600023)))) else (if q < 33674987 then (if q < 33624258 then (q == 33604725) else (if q < 33653845 then (q == 33624258) else (q == 33653845))) else (if q < 33691136 then (if q < 33682524 then (q == 33674987) else (q == 33682524)) else (if q < 33750208 then (q == 33691136) else (q == 33750208)))))))) else (if q < 36055787 then (if q < 34874200 then (if q < 34352260 then (if q < 34108215 then (if q < 33858910 then (if q < 33794167 then (q == 33793524) else (if q < 33858332 then (q == 33794167) else (q == 33858332))) else (if q < 33929561 then (if q < 33910985 then (q == 33858910) else (q == 33910985)) else (if q < 34088796 then (q == 33929561) else (q == 34088796)))) else (if q < 34233080 then (if q < 34123763 then (q == 34108215) else (if q < 34204597 then (q == 34123763) else (q == 34204597))) else (if q < 34293861 then (if q < 34240617 then (q == 34233080) else (q == 34240617)) else (if q < 34329969 then (q == 34293861) else (q == 34329969))))) else (if q < 34762596 then (if q < 34540264 then (if q < 34373068 then (q == 34352260) else (if q < 34438671 then (q == 34373068) else (q == 34438671))) else (if q < 34543669 then (if q < 34541059 then (q == 34540264) else (q == 34541059)) else (if q < 34694912 then (q == 34543669) else (q == 34694912)))) else (if q < 34805912 then (if q < 34765498 then (q == 34762596) else (if q < 34787211 then (q == 34765498) else (q == 34787211))) else (if q < 34871298 then (if q < 34836331 then (q == 34805912) else (q == 34836331)) else (if q < 34873301 then (q == 34871298) else (q == 34873301)))))) else (if q < 35441804 then (if q < 35207730 then (if q < 35041396 then (if q < 34892142 then (q == 34874200) else (if q < 34932694 then (q == 34892142) else (q == 34932694))) else (if q < 35120603 then (if q < 35101762 then (q == 35041396) else (q == 35101762)) else (if q < 35130441 then (q == 35120603) else (q == 35130441)))) else (if q < 35324769 then (if q < 35253005 then (q == 35207730) else (if q < 35306249 then (q == 35253005) else (q == 35306249))) else (if q < 35415566 then (if q < 35324986 then (q == 35324769) else (q == 35324986)) else (if q < 35423103 then (q == 35415566) else (q == 35423103))))) else (if q < 35877976 then (if q < 35553447 then (if q < 35513033 then (q == 35441804) else (if q < 35534746 then (q == 35513033) else (q == 35534746))) else (if q < 35688534 then (if q < 35620836 then (q == 35553447) else (q == 35620836)) else (if q < 35777886 then (q == 35688534) else (q == 35777886)))) else (if q < 35886588 then (if q < 35883079 then (q == 35877976) else (if q < 35885689 then (q == 35883079) else (q == 35885689))) else (if q < 36006918 then (if q < 35945082 then (q == 35886588) else (q == 35945082)) else (if q < 36053784 then (q == 36006918) else (q == 36053784))))))) else (if q < 37520438 then (if q < 36772903 then (if q < 36435491 then (if q < 36220118 then (if q < 36140219 then (q == 36055787) else (if q < 36142829 then (q == 36140219) else (q == 36142829))) else (if q < 36296960 then (if q < 36284248 then (q == 36220118) else (q == 36284248)) else (if q < 36340059 then (q == 36296960) else (q == 36340059)))) else (if q < 36525421 then (if q < 36436069 then (q == 36435491) else (if q < 36507255 then (q == 36436069) else (q == 36507255))) else (if q < 36700922 then (if q < 36633224 then (q == 36525421) else (q == 36633224)) else (if q < 36729587 then (q == 36700922) else (q == 36729587))))) else (if q < 37068753 then (if q < 36889721 then (if q < 36803322 then (q == 36772903) else (if q < 36871020 then (q == 36803322) else (q == 36871020))) else (if q < 37065565 then (if q < 36890364 then (q == 36889721) else (q == 36890364)) else (if q < 37068175 then (q == 37065565) else (q == 37068175)))) else (if q < 37330996 then (if q < 37087594 then (q == 37068753) else (if q < 37219996 then (q == 37087594) else (q == 37219996))) else (if q < 37411736 then (if q < 37408795 then (q == 37330996) else (q == 37408795)) else (if q < 37448457 then (q == 37411736) else (q == 37448457)))))) else (if q < 38187109 then (if q < 37902145 then (if q < 37637256 then (if q < 37618555 then (q == 37520438) else (if q < 37636357 then (q == 37618555) else (q == 37636357))) else (if q < 37815710 then (if q < 37744877 then (q == 37637256) else (q == 37744877)) else (if q < 37883408 then (q == 37815710) else (q == 37883408)))) else (if q < 37969498 then (if q < 37912073 then (q == 37902145) else (if q < 37966888 then (q == 37912073) else (q == 37966888))) else (if q < 38081141 then (if q < 38078531 then (q == 37969498) else (q == 38078531)) else (if q < 38090727 then (q == 38081141) else (q == 38090727))))) else (if q < 38630943 then (if q < 38402482 then (if q < 38251239 then (q == 38187109) else (if q < 38334772 then (q == 38251239) else (q == 38334772))) else (if q < 38492412 then (if q < 38421183 then (q == 38402482) else (q == 38421183)) else (if q < 38513482 then (q == 38492412) else (q == 38513482)))) else (if q < 38717033 then (if q < 38651647 then (q == 38630943) else (if q < 38667913 then (q == 38651647) else (q == 38667913))) else (if q < 38818843 then (if q < 38745202 then (q == 38717033) else (q == 38745202)) else (if q < 38856712 then (q == 38818843) else (q == 38856712))))))))) else (if q < 46339726 then (if q < 42063653 then (if q < 40427193 then (if q < 39604247 then (if q < 39350062 then (if q < 39149374 then (if q < 39084274 then (q == 38979276) else (if q < 39103115 then (q == 39084274) else (q == 39103115))) else (if q < 39261017 then (if q < 39151984 then (q == 39149374) else (q == 39151984)) else (if q < 39263627 then (q == 39261017) else (q == 39263627)))) else (if q < 39415448 then (if q < 39399182 then (q == 39350062) else (if q < 39414805 then (q == 39399182) else (q == 39414805))) else (if q < 39517258 then (if q < 39495545 then (q == 39415448) else (q == 39495545)) else (if q < 39603348 then (q == 39517258) else (q == 39603348))))) else (if q < 39985954 then (if q < 39869100 then (if q < 39831809 then (q == 39604247) else (if q < 39850399 then (q == 39831809) else (q == 39850399))) else (if q < 39927688 then (if q < 39899519 then (q == 39869100) else (q == 39899519)) else (if q < 39978417 then (q == 39927688) else (q == 39978417)))) else (if q < 40162340 then (if q < 40097597 then (q == 39985954) else (if q < 40161762 then (q == 40097597) else (q == 40161762))) else (if q < 40266760 then (if q < 40164950 then (q == 40162340) else (q == 40164950)) else (if q < 40418581 then (q == 40266760) else (q == 40418581)))))) else (if q < 41174728 then (if q < 40785834 then (if q < 40597934 then (if q < 40507933 then (q == 40427193) else (if q < 40597291 then (q == 40507933) else (q == 40597291))) else (if q < 40616635 then (if q < 40615736 then (q == 40597934) else (q == 40615736)) else (if q < 40618638 then (q == 40616635) else (q == 40618638)))) else (if q < 40998342 then (if q < 40847099 then (q == 40785834) else (if q < 40946267 then (q == 40847099) else (q == 40946267))) else (if q < 41051265 then (if q < 41014295 then (q == 40998342) else (q == 41014295)) else (if q < 41070106 then (q == 41051265) else (q == 41070106))))) else (if q < 41609679 then (if q < 41366173 then (if q < 41344826 then (q == 41174728) else (if q < 41347436 then (q == 41344826) else (q == 41347436))) else (if q < 41433871 then (if q < 41430969 then (q == 41366173) else (q == 41430969)) else (if q < 41601067 then (q == 41433871) else (q == 41601067)))) else (if q < 41631026 then (if q < 41628199 then (q == 41609679) else (if q < 41628416 then (q == 41628199) else (q == 41628416))) else (if q < 41798800 then (if q < 41798222 then (q == 41631026) else (q == 41798222)) else (if q < 42061043 then (q == 41798800) else (q == 42061043))))))) else (if q < 43826478 then (if q < 42965333 then (if q < 42446259 then (if q < 42233751 then (if q < 42128753 then (q == 42063653) else (if q < 42181406 then (q == 42128753) else (q == 42181406))) else (if q < 42378561 then (if q < 42357214 then (q == 42233751) else (q == 42357214)) else (if q < 42394184 then (q == 42378561) else (q == 42394184)))) else (if q < 42699545 then (if q < 42474924 then (q == 42446259) else (if q < 42613455 then (q == 42474924) else (q == 42613455))) else (if q < 42811188 then (if q < 42810685 then (q == 42699545) else (q == 42810685)) else (if q < 42814090 then (q == 42811188) else (q == 42814090))))) else (if q < 43246139 then (if q < 43076333 then (if q < 42981286 then (q == 42965333) else (if q < 43033017 then (q == 42981286) else (q == 43033017))) else (if q < 43193794 then (if q < 43141719 then (q == 43076333) else (q == 43141719)) else (if q < 43243529 then (q == 43193794) else (q == 43243529)))) else (if q < 43576670 then (if q < 43381694 then (q == 43246139) else (if q < 43397960 then (q == 43381694) else (q == 43397960))) else (if q < 43714835 then (if q < 43712225 then (q == 43576670) else (q == 43712225)) else (if q < 43823868 then (q == 43714835) else (q == 43823868)))))) else (if q < 44894997 then (if q < 44324205 then (if q < 44080109 then (if q < 43882031 then (q == 43826478) else (if q < 43993674 then (q == 43882031) else (q == 43993674))) else (if q < 44147462 then (if q < 44144852 then (q == 44080109) else (q == 44144852)) else (if q < 44215503 then (q == 44147462) else (q == 44215503)))) else (if q < 44490539 then (if q < 44413250 then (q == 44324205) else (if q < 44462370 then (q == 44413250) else (q == 44462370))) else (if q < 44724613 then (if q < 44580446 then (q == 44490539) else (q == 44580446)) else (if q < 44829611 then (q == 44724613) else (q == 44829611))))) else (if q < 45577146 then (if q < 45160785 then (if q < 45157240 then (q == 44894997) else (if q < 45160142 then (q == 45157240) else (q == 45160142))) else (if q < 45329948 then (if q < 45327338 then (q == 45160785) else (q == 45327338)) else (if q < 45348685 then (q == 45329948) else (q == 45348685)))) else (if q < 45910287 then (if q < 45906778 then (q == 45577146) else (if q < 45907677 then (q == 45906778) else (q == 45907677))) else (if q < 46163918 then (if q < 46077483 then (q == 45910287) else (q == 46077483)) else (if q < 46172530 then (q == 46163918) else (q == 46172530)))))))) else (if q < 53100032 then (if q < 49284716 then (if q < 48101652 then (if q < 47124231 then (if q < 46796602 then (if q < 46361073 then (q == 46339726) else (if q < 46691604 then (q == 46361073) else (q == 46691604))) else (if q < 46920065 then (if q < 46919166 then (q == 46796602) else (q == 46919166)) else (if q < 47089264 then (q == 46920065) else (q == 47089264)))) else (if q < 47373536 then (if q < 47176306 then (q == 47124231) else (if q < 47354695 then (q == 47176306) else (q == 47354695))) else (if q < 47806380 then (if q < 47544137 then (q == 47373536) else (q == 47544137)) else (if q < 47808990 then (q == 47806380) else (q == 47808990))))) else (if q < 48556525 then (if q < 48306717 then (if q < 48102230 then (q == 48101652) else (if q < 48139521 then (q == 48102230) else (q == 48139521))) else (if q < 48444882 then (if q < 48367083 then (q == 48306717) else (q == 48367083)) else (if q < 48537181 then (q == 48444882) else (q == 48537181)))) else (if q < 48887056 then (if q < 48778354 then (q == 48556525) else (if q < 48886157 then (q == 48778354) else (q == 48886157))) else (if q < 49114618 then (if q < 49002975 then (q == 48887056) else (q == 49002975)) else (if q < 49143297 then (q == 49114618) else (q == 49143297)))))) else (if q < 51081609 then (if q < 50297104 then (if q < 49890189 then (if q < 49549569 then (q == 49284716) else (if q < 49701390 then (q == 49549569) else (q == 49701390))) else (if q < 50068643 then (if q < 49892799 then (q == 49890189) else (q == 49892799)) else (if q < 50185461 then (q == 50068643) else (q == 50185461)))) else (if q < 50640334 then (if q < 50334074 then (q == 50297104) else (if q < 50450892 then (q == 50334074) else (q == 50450892))) else (if q < 50902577 then (if q < 50883876 then (q == 50640334) else (q == 50883876)) else (if q < 50969966 then (q == 50902577) else (q == 50969966))))) else (if q < 52152452 then (if q < 51633378 then (if q < 51198427 then (q == 51081609) else (if q < 51516560 then (q == 51198427) else (q == 51516560))) else (if q < 51982354 then (if q < 51652115 then (q == 51633378) else (q == 51652115)) else (if q < 52084742 then (q == 51982354) else (q == 52084742)))) else (if q < 52417883 then (if q < 52264095 then (q == 52152452) else (if q < 52380913 then (q == 52264095) else (q == 52380913))) else (if q < 52869568 then (if q < 52664503 then (q == 52417883) else (q == 52664503)) else (if q < 53097130 then (q == 52869568) else (q == 53097130))))))) else (if q < 57147930 then (if q < 54631494 then (if q < 53847567 then (if q < 53267228 then (if q < 53164840 then (q == 53100032) else (if q < 53165418 then (q == 53164840) else (q == 53165418))) else (if q < 53430271 then (if q < 53427661 then (q == 53267228) else (q == 53427661)) else (if q < 53600369 then (q == 53430271) else (q == 53600369)))) else (if q < 54279616 then (if q < 54112420 then (q == 53847567) else (if q < 54177806 then (q == 54112420) else (q == 54177806))) else (if q < 54610147 then (if q < 54347904 then (q == 54279616) else (q == 54347904)) else (if q < 54612757 then (q == 54610147) else (q == 54612757))))) else (if q < 56079411 then (if q < 55064121 then (if q < 54748312 then (q == 54631494) else (if q < 54859955 then (q == 54748312) else (q == 54859955))) else (if q < 55360292 then (if q < 55180939 then (q == 55064121) else (q == 55180939)) else (if q < 55446727 then (q == 55360292) else (q == 55446727)))) else (if q < 56363425 then (if q < 56196229 then (q == 56079411) else (if q < 56246607 then (q == 56196229) else (q == 56246607))) else (if q < 56826946 then (if q < 56715303 then (q == 56363425) else (q == 56715303)) else (if q < 56943764 then (q == 56826946) else (q == 56943764)))))) else (if q < 61367551 then (if q < 58910755 then (if q < 58160318 then (if q < 57727691 then (q == 57147930) else (if q < 57830079 then (q == 57727691) else (q == 57830079))) else (if q < 58330416 then (if q < 58163220 then (q == 58160318) else (q == 58163220)) else (if q < 58842467 then (q == 58330416) else (q == 58842467)))) else (if q < 59342804 then (if q < 59172998 then (q == 58910755) else (if q < 59175608 then (q == 59172998) else (q == 59175608))) else (if q < 60809458 then (if q < 59923143 then (q == 59342804) else (q == 59923143)) else (if q < 60926276 then (q == 60809458) else (q == 60926276))))) else (if q < 65646234 then (if q < 63451360 then (if q < 62550037 then (q == 61367551) else (if q < 62893267 then (q == 62550037) else (q == 62893267))) else (if q < 64463748 then (if q < 63905655 then (q == 63451360) else (q == 63905655)) else (if q < 64633846 then (q == 64463748) else (q == 64633846)))) else (if q < 67613225 then (if q < 66430739 then (q == 65646234) else (if q < 67112888 then (q == 66430739) else (q == 67112888))) else (if q < 70209085 then (if q < 69196697 then (q == 67613225) else (q == 69196697)) else (if q < 72176076 then (q == 70209085) else (q == 72176076))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 242256035 30085745 hit5) (upCost.drop 0) 5 74679703 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 34) 3 72176076 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 34) 2 49786787 22389289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 33) 3 72176076 0 = false := by
  change scan (hit5) (22389289 :: downCost.drop 34) 3 72176076 0 = false
  exact scan_reassemble (hit5) 22389289 (downCost.drop 34) 3 72176076 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 33) 2 49808706 22367370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 32) 3 72176076 0 = false := by
  change scan (hit5) (22367370 :: downCost.drop 33) 3 72176076 0 = false
  exact scan_reassemble (hit5) 22367370 (downCost.drop 33) 3 72176076 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 32) 2 49821150 22354926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 31) 3 72176076 0 = false := by
  change scan (hit5) (22354926 :: downCost.drop 32) 3 72176076 0 = false
  exact scan_reassemble (hit5) 22354926 (downCost.drop 32) 3 72176076 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 31) 2 49865116 22310960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 30) 3 72176076 0 = false := by
  change scan (hit5) (22310960 :: downCost.drop 31) 3 72176076 0 = false
  exact scan_reassemble (hit5) 22310960 (downCost.drop 31) 3 72176076 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 30) 2 49900567 22275509 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 29) 3 72176076 0 = false := by
  change scan (hit5) (22275509 :: downCost.drop 30) 3 72176076 0 = false
  exact scan_reassemble (hit5) 22275509 (downCost.drop 30) 3 72176076 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 29) 2 49964250 22211826 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 28) 3 72176076 0 = false := by
  change scan (hit5) (22211826 :: downCost.drop 29) 3 72176076 0 = false
  exact scan_reassemble (hit5) 22211826 (downCost.drop 29) 3 72176076 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 28) 2 50071696 22104380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 27) 3 72176076 0 = false := by
  change scan (hit5) (22104380 :: downCost.drop 28) 3 72176076 0 = false
  exact scan_reassemble (hit5) 22104380 (downCost.drop 28) 3 72176076 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 27) 2 50136409 22039667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 26) 3 72176076 0 = false := by
  change scan (hit5) (22039667 :: downCost.drop 27) 3 72176076 0 = false
  exact scan_reassemble (hit5) 22039667 (downCost.drop 27) 3 72176076 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 26) 2 50171786 22004290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 25) 3 72176076 0 = false := by
  change scan (hit5) (22004290 :: downCost.drop 26) 3 72176076 0 = false
  exact scan_reassemble (hit5) 22004290 (downCost.drop 26) 3 72176076 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 25) 2 50248989 21927087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 24) 3 72176076 0 = false := by
  change scan (hit5) (21927087 :: downCost.drop 25) 3 72176076 0 = false
  exact scan_reassemble (hit5) 21927087 (downCost.drop 25) 3 72176076 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 24) 2 50290983 21885093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 23) 3 72176076 0 = false := by
  change scan (hit5) (21885093 :: downCost.drop 24) 3 72176076 0 = false
  exact scan_reassemble (hit5) 21885093 (downCost.drop 24) 3 72176076 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 23) 2 50382188 21793888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 22) 3 72176076 0 = false := by
  change scan (hit5) (21793888 :: downCost.drop 23) 3 72176076 0 = false
  exact scan_reassemble (hit5) 21793888 (downCost.drop 23) 3 72176076 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 22) 2 50786760 21389316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 21) 3 72176076 0 = false := by
  change scan (hit5) (21389316 :: downCost.drop 22) 3 72176076 0 = false
  exact scan_reassemble (hit5) 21389316 (downCost.drop 22) 3 72176076 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 21) 2 50929907 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 20) 3 72176076 0 = false := by
  change scan (hit5) (21246169 :: downCost.drop 21) 3 72176076 0 = false
  exact scan_reassemble (hit5) 21246169 (downCost.drop 21) 3 72176076 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 20) 2 51170638 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 19) 3 72176076 0 = false := by
  change scan (hit5) (21005438 :: downCost.drop 20) 3 72176076 0 = false
  exact scan_reassemble (hit5) 21005438 (downCost.drop 20) 3 72176076 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 19) 2 51258245 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 18) 3 72176076 0 = false := by
  change scan (hit5) (20917831 :: downCost.drop 19) 3 72176076 0 = false
  exact scan_reassemble (hit5) 20917831 (downCost.drop 19) 3 72176076 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 18) 2 51756509 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 17) 3 72176076 0 = false := by
  change scan (hit5) (20419567 :: downCost.drop 18) 3 72176076 0 = false
  exact scan_reassemble (hit5) 20419567 (downCost.drop 18) 3 72176076 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 17) 2 51869014 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 16) 3 72176076 0 = false := by
  change scan (hit5) (20307062 :: downCost.drop 17) 3 72176076 0 = false
  exact scan_reassemble (hit5) 20307062 (downCost.drop 17) 3 72176076 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 16) 2 52234379 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 15) 3 72176076 0 = false := by
  change scan (hit5) (19941697 :: downCost.drop 16) 3 72176076 0 = false
  exact scan_reassemble (hit5) 19941697 (downCost.drop 16) 3 72176076 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 15) 2 52644123 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 14) 3 72176076 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 3 72176076 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 3 72176076 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 15) 2 52943642 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 15) 1 33411689 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 14) 2 52943642 19232434 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 52943642 19232434 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 52943642 19232434
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 13) 3 72176076 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 3 72176076 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 3 72176076 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 15) 2 53435095 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 15) 1 33903142 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 14) 2 53435095 18740981 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 53435095 18740981 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 53435095 18740981
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 14) 1 34202661 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 13) 2 53435095 18740981 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 53435095 18740981 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 53435095 18740981
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 12) 3 72176076 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 3 72176076 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 3 72176076 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 15) 2 53980431 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 15) 1 34448478 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 14) 2 53980431 18195645 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 53980431 18195645 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 53980431 18195645
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 14) 1 34747997 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 13) 2 53980431 18195645 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 53980431 18195645 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 53980431 18195645
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 13) 1 35239450 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 12) 2 53980431 18195645 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 53980431 18195645 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 53980431 18195645
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 11) 3 72176076 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 3 72176076 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 3 72176076 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 15) 2 54174837 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 15) 1 34642884 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 14) 2 54174837 18001239 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 54174837 18001239 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 54174837 18001239
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 14) 1 34942403 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 13) 2 54174837 18001239 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 54174837 18001239 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 54174837 18001239
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 13) 1 35433856 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 12) 2 54174837 18001239 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 54174837 18001239 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 54174837 18001239
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 12) 1 35979192 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 11) 2 54174837 18001239 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 54174837 18001239 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 54174837 18001239
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 10) 3 72176076 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 3 72176076 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 3 72176076 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 15) 2 55248088 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 15) 1 35716135 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 14) 2 55248088 16927988 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 55248088 16927988 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 55248088 16927988
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 14) 1 36015654 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 13) 2 55248088 16927988 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 55248088 16927988 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 55248088 16927988
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 13) 1 36507107 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 12) 2 55248088 16927988 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 55248088 16927988 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 55248088 16927988
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 12) 1 37052443 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 11) 2 55248088 16927988 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 55248088 16927988 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 55248088 16927988
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 11) 1 37246849 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 10) 2 55248088 16927988 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 55248088 16927988 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 55248088 16927988
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 9) 3 72176076 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 3 72176076 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 3 72176076 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 15) 2 55484024 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 15) 1 35952071 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 14) 2 55484024 16692052 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 55484024 16692052 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 55484024 16692052
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 14) 1 36251590 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 13) 2 55484024 16692052 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 55484024 16692052 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 55484024 16692052
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 13) 1 36743043 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 12) 2 55484024 16692052 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 55484024 16692052 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 55484024 16692052
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 12) 1 37288379 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 11) 2 55484024 16692052 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 55484024 16692052 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 55484024 16692052
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 11) 1 37482785 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 10) 2 55484024 16692052 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 55484024 16692052 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 55484024 16692052
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 10) 1 38556036 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 9) 2 55484024 16692052 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 55484024 16692052 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 55484024 16692052
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 8) 3 72176076 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 3 72176076 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 3 72176076 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 15) 2 55978401 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 15) 1 36446448 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 14) 2 55978401 16197675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 55978401 16197675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 55978401 16197675
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 14) 1 36745967 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 13) 2 55978401 16197675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 55978401 16197675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 55978401 16197675
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 13) 1 37237420 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 12) 2 55978401 16197675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 55978401 16197675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 55978401 16197675
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 12) 1 37782756 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 11) 2 55978401 16197675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 55978401 16197675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 55978401 16197675
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 11) 1 37977162 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 10) 2 55978401 16197675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 55978401 16197675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 55978401 16197675
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 10) 1 39050413 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 9) 2 55978401 16197675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 55978401 16197675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 55978401 16197675
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 9) 1 39286349 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 8) 2 55978401 16197675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 55978401 16197675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 55978401 16197675
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 7) 3 72176076 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 3 72176076 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 3 72176076 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 15) 2 56237154 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 15) 1 36705201 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 14) 2 56237154 15938922 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 56237154 15938922 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 56237154 15938922
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 14) 1 37004720 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 13) 2 56237154 15938922 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 56237154 15938922 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 56237154 15938922
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 13) 1 37496173 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 12) 2 56237154 15938922 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 56237154 15938922 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 56237154 15938922
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 12) 1 38041509 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 11) 2 56237154 15938922 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 56237154 15938922 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 56237154 15938922
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 11) 1 38235915 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 10) 2 56237154 15938922 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 56237154 15938922 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 56237154 15938922
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 10) 1 39309166 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 9) 2 56237154 15938922 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 56237154 15938922 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 56237154 15938922
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 9) 1 39545102 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 8) 2 56237154 15938922 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 56237154 15938922 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 56237154 15938922
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 8) 1 40039479 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 7) 2 56237154 15938922 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 56237154 15938922 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 56237154 15938922
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 6) 3 72176076 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 3 72176076 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 3 72176076 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 15) 2 57961655 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 15) 1 38429702 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 14) 2 57961655 14214421 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 57961655 14214421 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 57961655 14214421
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 14) 1 38729221 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 13) 2 57961655 14214421 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 57961655 14214421 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 57961655 14214421
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 13) 1 39220674 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 12) 2 57961655 14214421 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 57961655 14214421 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 57961655 14214421
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 12) 1 39766010 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 11) 2 57961655 14214421 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 57961655 14214421 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 57961655 14214421
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 11) 1 39960416 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 10) 2 57961655 14214421 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 57961655 14214421 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 57961655 14214421
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 10) 1 41033667 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 9) 2 57961655 14214421 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 57961655 14214421 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 57961655 14214421
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 9) 1 41269603 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 8) 2 57961655 14214421 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 57961655 14214421 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 57961655 14214421
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 8) 1 41763980 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 7) 2 57961655 14214421 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 57961655 14214421 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 57961655 14214421
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 7) 1 42022733 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 6) 2 57961655 14214421 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 57961655 14214421 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 57961655 14214421
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 5) 3 72176076 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 3 72176076 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 3 72176076 0
    (by decide) (by decide) down5Chunk128 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 15) 2 60006880 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 15) 1 40474927 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 14) 2 60006880 12169196 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 60006880 12169196 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 60006880 12169196
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 14) 1 40774446 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 13) 2 60006880 12169196 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 60006880 12169196 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 60006880 12169196
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 13) 1 41265899 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 12) 2 60006880 12169196 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 60006880 12169196 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 60006880 12169196
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 12) 1 41811235 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 11) 2 60006880 12169196 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 60006880 12169196 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 60006880 12169196
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 11) 1 42005641 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 10) 2 60006880 12169196 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 60006880 12169196 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 60006880 12169196
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 10) 1 43078892 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 9) 2 60006880 12169196 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 60006880 12169196 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 60006880 12169196
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 9) 1 43314828 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 8) 2 60006880 12169196 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 60006880 12169196 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 60006880 12169196
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 8) 1 43809205 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 7) 2 60006880 12169196 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 60006880 12169196 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 60006880 12169196
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 7) 1 44067958 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 6) 2 60006880 12169196 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 60006880 12169196 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 60006880 12169196
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 6) 1 45792459 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 5) 2 60006880 12169196 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 60006880 12169196 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 60006880 12169196
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 4) 3 72176076 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 3 72176076 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 3 72176076 0
    (by decide) (by decide) down5Chunk148 down5Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 15) 2 60766315 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 15) 1 41234362 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 14) 2 60766315 11409761 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 60766315 11409761 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 60766315 11409761
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 14) 1 41533881 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 13) 2 60766315 11409761 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 60766315 11409761 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 60766315 11409761
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 13) 1 42025334 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 12) 2 60766315 11409761 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 60766315 11409761 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 60766315 11409761
    (by decide) (by decide) down5Chunk175 down5Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 12) 1 42570670 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 11) 2 60766315 11409761 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 60766315 11409761 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 60766315 11409761
    (by decide) (by decide) down5Chunk177 down5Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 11) 1 42765076 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 10) 2 60766315 11409761 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 60766315 11409761 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 60766315 11409761
    (by decide) (by decide) down5Chunk179 down5Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan (hit5) (downCost.drop 10) 1 43838327 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan (hit5) (downCost.drop 9) 2 60766315 11409761 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 60766315 11409761 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 60766315 11409761
    (by decide) (by decide) down5Chunk181 down5Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan (hit5) (downCost.drop 9) 1 44074263 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan (hit5) (downCost.drop 8) 2 60766315 11409761 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 60766315 11409761 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 60766315 11409761
    (by decide) (by decide) down5Chunk183 down5Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan (hit5) (downCost.drop 8) 1 44568640 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan (hit5) (downCost.drop 7) 2 60766315 11409761 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 60766315 11409761 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 60766315 11409761
    (by decide) (by decide) down5Chunk185 down5Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk188 : scan (hit5) (downCost.drop 7) 1 44827393 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk189 : scan (hit5) (downCost.drop 6) 2 60766315 11409761 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 60766315 11409761 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 60766315 11409761
    (by decide) (by decide) down5Chunk187 down5Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk190 : scan (hit5) (downCost.drop 6) 1 46551894 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk191 : scan (hit5) (downCost.drop 5) 2 60766315 11409761 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 60766315 11409761 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 60766315 11409761
    (by decide) (by decide) down5Chunk189 down5Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk192 : scan (hit5) (downCost.drop 5) 1 48597119 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk193 : scan (hit5) (downCost.drop 4) 2 60766315 11409761 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 60766315 11409761 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 60766315 11409761
    (by decide) (by decide) down5Chunk191 down5Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk194 : scan (hit5) (downCost.drop 3) 3 72176076 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 3 72176076 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 3 72176076 0
    (by decide) (by decide) down5Chunk170 down5Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk195 : scan (hit5) (downCost.drop 15) 2 61161401 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk196 : scan (hit5) (downCost.drop 15) 1 41629448 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk197 : scan (hit5) (downCost.drop 14) 2 61161401 11014675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 61161401 11014675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 61161401 11014675
    (by decide) (by decide) down5Chunk195 down5Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk198 : scan (hit5) (downCost.drop 14) 1 41928967 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk199 : scan (hit5) (downCost.drop 13) 2 61161401 11014675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 61161401 11014675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 61161401 11014675
    (by decide) (by decide) down5Chunk197 down5Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk200 : scan (hit5) (downCost.drop 13) 1 42420420 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk201 : scan (hit5) (downCost.drop 12) 2 61161401 11014675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 61161401 11014675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 61161401 11014675
    (by decide) (by decide) down5Chunk199 down5Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk202 : scan (hit5) (downCost.drop 12) 1 42965756 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk203 : scan (hit5) (downCost.drop 11) 2 61161401 11014675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 61161401 11014675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 61161401 11014675
    (by decide) (by decide) down5Chunk201 down5Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk204 : scan (hit5) (downCost.drop 11) 1 43160162 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk205 : scan (hit5) (downCost.drop 10) 2 61161401 11014675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 61161401 11014675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 61161401 11014675
    (by decide) (by decide) down5Chunk203 down5Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk206 : scan (hit5) (downCost.drop 10) 1 44233413 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk207 : scan (hit5) (downCost.drop 9) 2 61161401 11014675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 61161401 11014675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 61161401 11014675
    (by decide) (by decide) down5Chunk205 down5Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk208 : scan (hit5) (downCost.drop 9) 1 44469349 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk209 : scan (hit5) (downCost.drop 8) 2 61161401 11014675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 61161401 11014675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 61161401 11014675
    (by decide) (by decide) down5Chunk207 down5Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk210 : scan (hit5) (downCost.drop 8) 1 44963726 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk211 : scan (hit5) (downCost.drop 7) 2 61161401 11014675 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 61161401 11014675 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 61161401 11014675
    (by decide) (by decide) down5Chunk209 down5Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk212 : scan (hit5) (downCost.drop 7) 1 45222479 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk213 : scan (hit5) (downCost.drop 6) 2 61161401 11014675 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 61161401 11014675 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 61161401 11014675
    (by decide) (by decide) down5Chunk211 down5Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk214 : scan (hit5) (downCost.drop 6) 1 46946980 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk215 : scan (hit5) (downCost.drop 5) 2 61161401 11014675 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 61161401 11014675 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 61161401 11014675
    (by decide) (by decide) down5Chunk213 down5Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk216 : scan (hit5) (downCost.drop 5) 1 48992205 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk217 : scan (hit5) (downCost.drop 4) 2 61161401 11014675 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 61161401 11014675 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 61161401 11014675
    (by decide) (by decide) down5Chunk215 down5Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk218 : scan (hit5) (downCost.drop 4) 1 49751640 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk219 : scan (hit5) (downCost.drop 3) 2 61161401 11014675 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 2 61161401 11014675 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 2 61161401 11014675
    (by decide) (by decide) down5Chunk217 down5Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk220 : scan (hit5) (downCost.drop 2) 3 72176076 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 3 72176076 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 3 72176076 0
    (by decide) (by decide) down5Chunk194 down5Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk221 : scan (hit5) (downCost.drop 15) 2 61983222 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk222 : scan (hit5) (downCost.drop 15) 1 42451269 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk223 : scan (hit5) (downCost.drop 14) 2 61983222 10192854 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 61983222 10192854 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 61983222 10192854
    (by decide) (by decide) down5Chunk221 down5Chunk222

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk224 : scan (hit5) (downCost.drop 14) 1 42750788 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk225 : scan (hit5) (downCost.drop 13) 2 61983222 10192854 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 61983222 10192854 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 61983222 10192854
    (by decide) (by decide) down5Chunk223 down5Chunk224

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk226 : scan (hit5) (downCost.drop 13) 1 43242241 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk227 : scan (hit5) (downCost.drop 12) 2 61983222 10192854 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 61983222 10192854 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 61983222 10192854
    (by decide) (by decide) down5Chunk225 down5Chunk226

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk228 : scan (hit5) (downCost.drop 12) 1 43787577 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk229 : scan (hit5) (downCost.drop 11) 2 61983222 10192854 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 61983222 10192854 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 61983222 10192854
    (by decide) (by decide) down5Chunk227 down5Chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk230 : scan (hit5) (downCost.drop 11) 1 43981983 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk231 : scan (hit5) (downCost.drop 10) 2 61983222 10192854 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 61983222 10192854 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 61983222 10192854
    (by decide) (by decide) down5Chunk229 down5Chunk230

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk232 : scan (hit5) (downCost.drop 10) 1 45055234 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk233 : scan (hit5) (downCost.drop 9) 2 61983222 10192854 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 61983222 10192854 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 61983222 10192854
    (by decide) (by decide) down5Chunk231 down5Chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk234 : scan (hit5) (downCost.drop 9) 1 45291170 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk235 : scan (hit5) (downCost.drop 8) 2 61983222 10192854 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 61983222 10192854 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 61983222 10192854
    (by decide) (by decide) down5Chunk233 down5Chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk236 : scan (hit5) (downCost.drop 8) 1 45785547 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk237 : scan (hit5) (downCost.drop 7) 2 61983222 10192854 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 61983222 10192854 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 61983222 10192854
    (by decide) (by decide) down5Chunk235 down5Chunk236

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk238 : scan (hit5) (downCost.drop 7) 1 46044300 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk239 : scan (hit5) (downCost.drop 6) 2 61983222 10192854 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 61983222 10192854 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 61983222 10192854
    (by decide) (by decide) down5Chunk237 down5Chunk238

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk240 : scan (hit5) (downCost.drop 6) 1 47768801 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk241 : scan (hit5) (downCost.drop 5) 2 61983222 10192854 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 61983222 10192854 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 61983222 10192854
    (by decide) (by decide) down5Chunk239 down5Chunk240

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk242 : scan (hit5) (downCost.drop 5) 1 49814026 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk243 : scan (hit5) (downCost.drop 4) 2 61983222 10192854 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 61983222 10192854 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 61983222 10192854
    (by decide) (by decide) down5Chunk241 down5Chunk242

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk244 : scan (hit5) (downCost.drop 4) 1 50573461 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk245 : scan (hit5) (downCost.drop 3) 2 61983222 10192854 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 2 61983222 10192854 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 2 61983222 10192854
    (by decide) (by decide) down5Chunk243 down5Chunk244

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk246 : scan (hit5) (downCost.drop 3) 1 50968547 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk247 : scan (hit5) (downCost.drop 2) 2 61983222 10192854 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 2 61983222 10192854 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 2 61983222 10192854
    (by decide) (by decide) down5Chunk245 down5Chunk246

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk248 : scan (hit5) (downCost.drop 1) 3 72176076 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 2) 3 72176076 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 2) 3 72176076 0
    (by decide) (by decide) down5Chunk220 down5Chunk247

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk249 : scan (hit5) (downCost.drop 15) 2 63297860 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk250 : scan (hit5) (downCost.drop 15) 1 43765907 28410169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk251 : scan (hit5) (downCost.drop 14) 2 63297860 8878216 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 63297860 8878216 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 63297860 8878216
    (by decide) (by decide) down5Chunk249 down5Chunk250

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk252 : scan (hit5) (downCost.drop 14) 1 44065426 28110650 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk253 : scan (hit5) (downCost.drop 13) 2 63297860 8878216 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 63297860 8878216 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 63297860 8878216
    (by decide) (by decide) down5Chunk251 down5Chunk252

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk254 : scan (hit5) (downCost.drop 13) 1 44556879 27619197 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk255 : scan (hit5) (downCost.drop 12) 2 63297860 8878216 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 63297860 8878216 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 63297860 8878216
    (by decide) (by decide) down5Chunk253 down5Chunk254

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk256 : scan (hit5) (downCost.drop 12) 1 45102215 27073861 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk257 : scan (hit5) (downCost.drop 11) 2 63297860 8878216 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 63297860 8878216 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 63297860 8878216
    (by decide) (by decide) down5Chunk255 down5Chunk256

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk258 : scan (hit5) (downCost.drop 11) 1 45296621 26879455 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk259 : scan (hit5) (downCost.drop 10) 2 63297860 8878216 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 63297860 8878216 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 63297860 8878216
    (by decide) (by decide) down5Chunk257 down5Chunk258

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk260 : scan (hit5) (downCost.drop 10) 1 46369872 25806204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk261 : scan (hit5) (downCost.drop 9) 2 63297860 8878216 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 63297860 8878216 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 63297860 8878216
    (by decide) (by decide) down5Chunk259 down5Chunk260

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk262 : scan (hit5) (downCost.drop 9) 1 46605808 25570268 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk263 : scan (hit5) (downCost.drop 8) 2 63297860 8878216 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 63297860 8878216 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 63297860 8878216
    (by decide) (by decide) down5Chunk261 down5Chunk262

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk264 : scan (hit5) (downCost.drop 8) 1 47100185 25075891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk265 : scan (hit5) (downCost.drop 7) 2 63297860 8878216 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 63297860 8878216 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 63297860 8878216
    (by decide) (by decide) down5Chunk263 down5Chunk264

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk266 : scan (hit5) (downCost.drop 7) 1 47358938 24817138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk267 : scan (hit5) (downCost.drop 6) 2 63297860 8878216 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 63297860 8878216 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 63297860 8878216
    (by decide) (by decide) down5Chunk265 down5Chunk266

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk268 : scan (hit5) (downCost.drop 6) 1 49083439 23092637 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk269 : scan (hit5) (downCost.drop 5) 2 63297860 8878216 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 63297860 8878216 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 63297860 8878216
    (by decide) (by decide) down5Chunk267 down5Chunk268

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk270 : scan (hit5) (downCost.drop 5) 1 51128664 21047412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk271 : scan (hit5) (downCost.drop 4) 2 63297860 8878216 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 63297860 8878216 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 63297860 8878216
    (by decide) (by decide) down5Chunk269 down5Chunk270

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk272 : scan (hit5) (downCost.drop 4) 1 51888099 20287977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk273 : scan (hit5) (downCost.drop 3) 2 63297860 8878216 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 2 63297860 8878216 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 2 63297860 8878216
    (by decide) (by decide) down5Chunk271 down5Chunk272

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk274 : scan (hit5) (downCost.drop 3) 1 52283185 19892891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk275 : scan (hit5) (downCost.drop 2) 2 63297860 8878216 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 2 63297860 8878216 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 2 63297860 8878216
    (by decide) (by decide) down5Chunk273 down5Chunk274

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk276 : scan (hit5) (downCost.drop 2) 1 53105006 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk277 : scan (hit5) (downCost.drop 1) 2 63297860 8878216 = false := by
  change scan (hit5) (10192854 :: downCost.drop 2) 2 63297860 8878216 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 2) 2 63297860 8878216
    (by decide) (by decide) down5Chunk275 down5Chunk276

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 72176076 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 1) 3 72176076 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 1) 3 72176076 0
    (by decide) (by decide) down5Chunk248 down5Chunk277

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 242256035 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 242256035 104765448 3 5 30085745 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([8878216,10192854,11014675] : List ℕ).toFinset downCost.toFinset 3 11014675 30085745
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H4 := SparseExchangePoints.answer
