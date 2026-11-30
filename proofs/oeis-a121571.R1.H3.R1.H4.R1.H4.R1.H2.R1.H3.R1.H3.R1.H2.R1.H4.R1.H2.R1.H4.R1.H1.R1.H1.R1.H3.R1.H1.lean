import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 249292987+97728496 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 26638035 then (if q < 21524118 then (if q < 19375418 then (if q < 18229151 then (if q < 17872043 then (if q < 17483018 then (if q < 17429963 then (if q < 17352674 then (if q < 17345137 then (q == 17303805) else (q == 17345137)) else (if q < 17371375 then (q == 17352674) else (if q < 17374316 then (q == 17371375) else (q == 17374316)))) else (if q < 17442604 then (if q < 17439702 then (q == 17429963) else (q == 17439702)) else (if q < 17464317 then (q == 17442604) else (if q < 17480692 then (q == 17464317) else (q == 17480692))))) else (if q < 17609800 then (if q < 17581135 then (if q < 17541606 then (q == 17483018) else (q == 17541606)) else (if q < 17592335 then (q == 17581135) else (if q < 17599872 then (q == 17592335) else (q == 17599872)))) else (if q < 17775680 then (if q < 17695394 then (q == 17609800) else (if q < 17704847 then (q == 17695394) else (q == 17704847))) else (if q < 17812650 then (q == 17775680) else (if q < 17864725 then (q == 17812650) else (q == 17864725)))))) else (if q < 18032499 then (if q < 17929468 then (if q < 17884836 then (if q < 17874653 then (q == 17872043) else (q == 17874653)) else (if q < 17893390 then (q == 17884836) else (if q < 17913319 then (q == 17893390) else (q == 17913319)))) else (if q < 17936489 then (if q < 17930111 then (q == 17929468) else (q == 17930111)) else (if q < 18010208 then (q == 17936489) else (if q < 18031921 then (q == 18010208) else (q == 18031921))))) else (if q < 18100209 then (if q < 18053307 then (if q < 18041111 then (q == 18032499) else (q == 18041111)) else (if q < 18069790 then (q == 18053307) else (if q < 18092672 then (q == 18069790) else (q == 18092672)))) else (if q < 18147079 then (if q < 18118910 then (q == 18100209) else (if q < 18121851 then (q == 18118910) else (q == 18121851))) else (if q < 18149689 then (q == 18147079) else (if q < 18211209 then (q == 18149689) else (q == 18211209))))))) else (if q < 18707782 then (if q < 18454992 then (if q < 18365640 then (if q < 18297352 then (if q < 18292650 then (q == 18229151) else (q == 18292650)) else (if q < 18362452 then (q == 18297352) else (if q < 18365062 then (q == 18362452) else (q == 18365062)))) else (if q < 18442929 then (if q < 18442351 then (q == 18365640) else (q == 18442351)) else (if q < 18451483 then (q == 18442929) else (if q < 18452382 then (q == 18451483) else (q == 18452382))))) else (if q < 18572381 then (if q < 18493080 then (if q < 18467450 then (q == 18454992) else (q == 18467450)) else (if q < 18494582 then (q == 18493080) else (if q < 18560185 then (q == 18494582) else (q == 18560185)))) else (if q < 18627883 then (if q < 18612260 then (q == 18572381) else (if q < 18622188 then (q == 18612260) else (q == 18622188))) else (if q < 18677003 then (q == 18627883) else (if q < 18684024 then (q == 18677003) else (q == 18684024)))))) else (if q < 19044887 then (if q < 18877880 then (if q < 18800842 then (if q < 18708623 then (q == 18707782) else (q == 18708623)) else (if q < 18816426 then (q == 18800842) else (if q < 18817325 then (q == 18816426) else (q == 18817325)))) else (if q < 18928609 then (if q < 18897224 then (q == 18877880) else (if q < 18925707 then (q == 18897224) else (q == 18925707))) else (if q < 18933244 then (q == 18928609) else (if q < 18995136 then (q == 18933244) else (q == 18995136))))) else (if q < 19130474 then (if q < 19095805 then (if q < 19047789 then (q == 19044887) else (q == 19047789)) else (if q < 19111954 then (q == 19095805) else (if q < 19112597 then (q == 19111954) else (q == 19112597)))) else (if q < 19226856 then (if q < 19214985 then (q == 19130474) else (if q < 19223597 then (q == 19214985) else (q == 19223597))) else (if q < 19242117 then (q == 19226856) else (if q < 19341307 then (q == 19242117) else (q == 19341307)))))))) else (if q < 20409342 then (if q < 19909005 then (if q < 19625415 then (if q < 19548126 then (if q < 19455317 then (if q < 19378028 then (q == 19375418) else (q == 19378028)) else (if q < 19458125 then (q == 19455317) else (if q < 19479838 then (q == 19458125) else (q == 19479838)))) else (if q < 19565928 then (if q < 19563318 then (q == 19548126) else (q == 19563318)) else (if q < 19566827 then (q == 19565928) else (if q < 19584769 then (q == 19566827) else (q == 19584769))))) else (if q < 19810369 then (if q < 19676144 then (if q < 19633969 then (q == 19625415) else (q == 19633969)) else (if q < 19677068 then (q == 19676144) else (if q < 19742671 then (q == 19677068) else (q == 19742671)))) else (if q < 19890268 then (if q < 19831716 then (q == 19810369) else (if q < 19859489 then (q == 19831716) else (q == 19859489))) else (if q < 19896459 then (q == 19890268) else (if q < 19899400 then (q == 19896459) else (q == 19899400)))))) else (if q < 20115730 then (if q < 20008102 then (if q < 19948534 then (if q < 19940997 then (q == 19909005) else (q == 19940997)) else (if q < 19977199 then (q == 19948534) else (if q < 19998912 then (q == 19977199) else (q == 19998912)))) else (if q < 20060177 then (if q < 20020298 then (q == 20008102) else (q == 20020298)) else (if q < 20088842 then (q == 20060177) else (if q < 20108193 then (q == 20088842) else (q == 20108193))))) else (if q < 20259641 then (if q < 20142862 then (if q < 20124920 then (q == 20115730) else (q == 20124920)) else (if q < 20205660 then (q == 20142862) else (if q < 20227373 then (q == 20205660) else (q == 20227373)))) else (if q < 20313463 then (if q < 20264343 then (q == 20259641) else (if q < 20312960 then (q == 20264343) else (q == 20312960))) else (if q < 20341632 then (q == 20313463) else (if q < 20381161 then (q == 20341632) else (q == 20381161))))))) else (if q < 20900235 then (if q < 20637803 then (if q < 20560514 then (if q < 20460071 then (if q < 20424603 then (q == 20409342) else (q == 20424603)) else (if q < 20535292 then (q == 20460071) else (if q < 20557904 then (q == 20535292) else (q == 20557904)))) else (if q < 20578391 then (if q < 20575706 then (q == 20560514) else (q == 20575706)) else (if q < 20578608 then (q == 20578391) else (if q < 20579251 then (q == 20578608) else (q == 20579251))))) else (if q < 20696069 then (if q < 20646935 then (if q < 20643994 then (q == 20637803) else (q == 20643994)) else (if q < 20674773 then (q == 20646935) else (if q < 20688532 then (q == 20674773) else (q == 20688532)))) else (if q < 20767833 then (if q < 20745804 then (q == 20696069) else (if q < 20748414 then (q == 20745804) else (q == 20748414))) else (if q < 20817734 then (q == 20767833) else (if q < 20892698 then (q == 20817734) else (q == 20892698)))))) else (if q < 21307406 then (if q < 21030076 then (if q < 20989587 then (if q < 20908847 then (q == 20900235) else (q == 20908847)) else (if q < 21011235 then (q == 20989587) else (if q < 21011878 then (q == 21011235) else (q == 21011878)))) else (if q < 21081886 then (if q < 21032686 then (q == 21030076) else (if q < 21078945 then (q == 21032686) else (q == 21078945))) else (if q < 21128696 then (q == 21081886) else (if q < 21190588 then (q == 21128696) else (q == 21190588))))) else (if q < 21356922 then (if q < 21325926 then (if q < 21325348 then (q == 21307406) else (q == 21325348)) else (if q < 21326143 then (q == 21325926) else (if q < 21328753 then (q == 21326143) else (q == 21328753)))) else (if q < 21446829 then (if q < 21422308 then (q == 21356922) else (if q < 21425116 then (q == 21422308) else (q == 21425116))) else (if q < 21495949 then (q == 21446829) else (if q < 21497438 then (q == 21495949) else (q == 21497438))))))))) else (if q < 23725183 then (if q < 22508412 then (if q < 21992814 then (if q < 21758770 then (if q < 21590779 then (if q < 21563647 then (if q < 21547680 then (q == 21524118) else (q == 21547680)) else (if q < 21574847 then (q == 21563647) else (if q < 21582384 then (q == 21574847) else (q == 21582384)))) else (if q < 21656382 then (if q < 21590996 then (q == 21590779) else (q == 21590996)) else (if q < 21717778 then (q == 21656382) else (if q < 21758192 then (q == 21717778) else (q == 21758192))))) else (if q < 21829421 then (if q < 21761380 then (if q < 21760877 then (q == 21758770) else (q == 21760877)) else (if q < 21780221 then (q == 21761380) else (if q < 21826480 then (q == 21780221) else (q == 21826480)))) else (if q < 21912623 then (if q < 21857259 then (q == 21829421) else (if q < 21907988 then (q == 21857259) else (q == 21907988))) else (if q < 21915525 then (q == 21912623) else (if q < 21983209 then (q == 21915525) else (q == 21983209)))))) else (if q < 22143986 then (if q < 22082721 then (if q < 22023623 then (if q < 22000220 then (q == 21992814) else (q == 22000220)) else (if q < 22027168 then (q == 22023623) else (if q < 22075184 then (q == 22027168) else (q == 22075184)))) else (if q < 22091911 then (if q < 22091333 then (q == 22082721) else (q == 22091333)) else (if q < 22104457 then (q == 22091911) else (if q < 22109853 then (q == 22104457) else (q == 22109853))))) else (if q < 22338314 then (if q < 22193721 then (if q < 22172651 then (q == 22143986) else (q == 22172651)) else (if q < 22194364 then (q == 22193721) else (if q < 22311182 then (q == 22194364) else (q == 22311182)))) else (if q < 22425441 then (if q < 22338531 then (q == 22338314) else (if q < 22348152 then (q == 22338531) else (q == 22348152))) else (if q < 22434894 then (q == 22425441) else (if q < 22437504 then (q == 22434894) else (q == 22437504))))))) else (if q < 23095109 then (if q < 22773265 then (if q < 22659515 then (if q < 22594772 then (if q < 22542697 then (q == 22508412) else (q == 22542697)) else (if q < 22604794 then (q == 22594772) else (if q < 22655523 then (q == 22604794) else (q == 22655523)))) else (if q < 22730166 then (if q < 22663060 then (q == 22659515) else (q == 22663060)) else (if q < 22730744 then (q == 22730166) else (if q < 22771158 then (q == 22730744) else (q == 22771158))))) else (if q < 22927913 then (if q < 22792002 then (if q < 22774060 then (q == 22773265) else (q == 22774060)) else (if q < 22838868 then (q == 22792002) else (if q < 22925303 then (q == 22838868) else (q == 22925303)))) else (if q < 22995597 then (if q < 22941256 then (q == 22927913) else (if q < 22943866 then (q == 22941256) else (q == 22943866))) else (if q < 23005202 then (q == 22995597) else (if q < 23030301 then (q == 23005202) else (q == 23030301)))))) else (if q < 23437829 then (if q < 23206109 then (if q < 23104299 then (if q < 23095687 then (q == 23095109) else (q == 23095687)) else (if q < 23165695 then (q == 23104299) else (if q < 23185039 then (q == 23165695) else (q == 23185039)))) else (if q < 23292339 then (if q < 23224629 then (q == 23206109) else (if q < 23274397 then (q == 23224629) else (q == 23274397))) else (if q < 23357930 then (q == 23292339) else (if q < 23360540 then (q == 23357930) else (q == 23360540))))) else (if q < 23557770 then (if q < 23514671 then (if q < 23440731 then (q == 23437829) else (q == 23440731)) else (if q < 23520800 then (q == 23514671) else (if q < 23530638 then (q == 23520800) else (q == 23530638)))) else (if q < 23658656 then (if q < 23557987 then (q == 23557770) else (if q < 23607927 then (q == 23557987) else (q == 23607927))) else (if q < 23674805 then (q == 23658656) else (if q < 23675448 then (q == 23674805) else (q == 23675448)))))))) else (if q < 25119856 then (if q < 24407115 then (if q < 24108075 then (if q < 23913230 then (if q < 23777836 then (if q < 23743132 then (q == 23725183) else (q == 23743132)) else (if q < 23786448 then (q == 23777836) else (if q < 23842001 then (q == 23786448) else (q == 23842001)))) else (if q < 23990614 then (if q < 23953644 then (q == 23913230) else (q == 23953644)) else (if q < 24042689 then (q == 23990614) else (if q < 24107432 then (q == 24042689) else (q == 24107432))))) else (if q < 24239919 then (if q < 24178083 then (if q < 24110977 then (q == 24108075) else (q == 24110977)) else (if q < 24188266 then (q == 24178083) else (if q < 24196820 then (q == 24188266) else (q == 24196820)))) else (if q < 24305305 then (if q < 24278173 then (q == 24239919) else (if q < 24286785 then (q == 24278173) else (q == 24286785))) else (if q < 24305522 then (q == 24305305) else (if q < 24373220 then (q == 24305522) else (q == 24373220)))))) else (if q < 24678581 then (if q < 24561763 then (if q < 24453119 then (if q < 24422340 then (q == 24407115) else (q == 24422340)) else (if q < 24540416 then (q == 24453119) else (if q < 24543026 then (q == 24540416) else (q == 24543026)))) else (if q < 24626506 then (if q < 24620315 then (q == 24561763) else (q == 24620315)) else (if q < 24629447 then (q == 24626506) else (if q < 24671044 then (q == 24629447) else (q == 24671044))))) else (if q < 24854967 then (if q < 24738149 then (if q < 24697157 then (q == 24678581) else (q == 24697157)) else (if q < 24740256 then (q == 24738149) else (if q < 24790224 then (q == 24740256) else (q == 24790224)))) else (if q < 24962588 then (if q < 24875811 then (q == 24854967) else (if q < 24925618 then (q == 24875811) else (q == 24925618))) else (if q < 24972193 then (q == 24962588) else (if q < 24987454 then (q == 24972193) else (q == 24987454))))))) else (if q < 25888199 then (if q < 25404820 then (if q < 25289918 then (if q < 25123365 then (if q < 25120755 then (q == 25119856) else (q == 25120755)) else (if q < 25173100 then (q == 25123365) else (if q < 25200654 then (q == 25173100) else (q == 25200654)))) else (if q < 25308438 then (if q < 25290561 then (q == 25289918) else (q == 25290561)) else (if q < 25308655 then (q == 25308438) else (if q < 25311265 then (q == 25308655) else (q == 25311265))))) else (if q < 25710123 then (if q < 25638894 then (if q < 25487791 then (q == 25404820) else (q == 25487791)) else (if q < 25641796 then (q == 25638894) else (if q < 25644737 then (q == 25641796) else (q == 25644737)))) else (if q < 25811933 then (if q < 25753439 then (q == 25710123) else (if q < 25808992 then (q == 25753439) else (q == 25808992))) else (if q < 25869358 then (q == 25811933) else (if q < 25870257 then (q == 25869358) else (q == 25870257)))))) else (if q < 26320826 then (if q < 26074423 then (if q < 26009680 then (if q < 25920635 then (q == 25888199) else (q == 25920635)) else (if q < 26037453 then (q == 26009680) else (if q < 26058800 then (q == 26037453) else (q == 26058800)))) else (if q < 26145074 then (if q < 26086969 then (q == 26074423) else (if q < 26126498 then (q == 26086969) else (q == 26126498))) else (if q < 26280629 then (q == 26145074) else (if q < 26302342 then (q == 26280629) else (q == 26302342))))) else (if q < 26420110 then (if q < 26323728 then (if q < 26321043 then (q == 26320826) else (q == 26321043)) else (if q < 26389331 then (q == 26323728) else (if q < 26392272 then (q == 26389331) else (q == 26392272)))) else (if q < 26567773 then (if q < 26490924 then (q == 26420110) else (if q < 26563071 then (q == 26490924) else (q == 26563071))) else (if q < 26587306 then (q == 26567773) else (if q < 26616893 then (q == 26587306) else (q == 26616893)))))))))) else (if q < 34761848 then (if q < 30371843 then (if q < 28287817 then (if q < 27503312 then (if q < 27051844 then (if q < 26757215 then (if q < 26654184 then (if q < 26645572 then (q == 26638035) else (q == 26645572)) else (if q < 26713256 then (q == 26654184) else (if q < 26756572 then (q == 26713256) else (q == 26756572)))) else (if q < 26821958 then (if q < 26821380 then (q == 26757215) else (q == 26821380)) else (if q < 26874033 then (q == 26821958) else (if q < 26892609 then (q == 26874033) else (q == 26892609))))) else (if q < 27203665 then (if q < 27086811 then (if q < 27071263 then (q == 27051844) else (q == 27071263)) else (if q < 27167645 then (q == 27086811) else (if q < 27196128 then (q == 27167645) else (q == 27196128)))) else (if q < 27315308 then (if q < 27256909 then (q == 27203665) else (if q < 27293017 then (q == 27256909) else (q == 27293017))) else (if q < 27336116 then (q == 27315308) else (if q < 27401719 then (q == 27336116) else (q == 27401719)))))) else (if q < 27836349 then (if q < 27728546 then (if q < 27506717 then (if q < 27504107 then (q == 27503312) else (q == 27504107)) else (if q < 27657960 then (q == 27506717) else (if q < 27725644 then (q == 27657960) else (q == 27725644)))) else (if q < 27768960 then (if q < 27750259 then (q == 27728546) else (q == 27750259)) else (if q < 27799379 then (q == 27768960) else (if q < 27834346 then (q == 27799379) else (q == 27834346))))) else (if q < 28064810 then (if q < 27855190 then (if q < 27837248 then (q == 27836349) else (q == 27837248)) else (if q < 27895742 then (q == 27855190) else (if q < 28004444 then (q == 27895742) else (q == 28004444)))) else (if q < 28170778 then (if q < 28083651 then (q == 28064810) else (if q < 28093489 then (q == 28083651) else (q == 28093489))) else (if q < 28216053 then (q == 28170778) else (if q < 28269297 then (q == 28216053) else (q == 28269297))))))) else (if q < 29183166 then (if q < 28740934 then (if q < 28476081 then (if q < 28378614 then (if q < 28288034 then (q == 28287817) else (q == 28288034)) else (if q < 28386151 then (q == 28378614) else (if q < 28404852 then (q == 28386151) else (q == 28404852)))) else (if q < 28516495 then (if q < 28497794 then (q == 28476081) else (q == 28497794)) else (if q < 28583884 then (q == 28516495) else (if q < 28651582 then (q == 28583884) else (q == 28651582))))) else (if q < 28908130 then (if q < 28846127 then (if q < 28841024 then (q == 28740934) else (q == 28841024)) else (if q < 28848737 then (q == 28846127) else (if q < 28849636 then (q == 28848737) else (q == 28849636)))) else (if q < 29018835 then (if q < 28969966 then (q == 28908130) else (if q < 29016832 then (q == 28969966) else (q == 29016832))) else (if q < 29103267 then (q == 29018835) else (if q < 29105877 then (q == 29103267) else (q == 29105877)))))) else (if q < 29735951 then (if q < 29399117 then (if q < 29260008 then (if q < 29247296 then (q == 29183166) else (q == 29247296)) else (if q < 29303107 then (q == 29260008) else (if q < 29398539 then (q == 29303107) else (q == 29398539)))) else (if q < 29596272 then (if q < 29470303 then (q == 29399117) else (if q < 29488469 then (q == 29470303) else (q == 29488469))) else (if q < 29663970 then (q == 29596272) else (if q < 29692635 then (q == 29663970) else (q == 29692635))))) else (if q < 30028613 then (if q < 29834068 then (if q < 29766370 then (q == 29735951) else (q == 29766370)) else (if q < 29852769 then (q == 29834068) else (if q < 29853412 then (q == 29852769) else (q == 29853412)))) else (if q < 30050642 then (if q < 30031223 then (q == 30028613) else (if q < 30031801 then (q == 30031223) else (q == 30031801))) else (if q < 30183044 then (q == 30050642) else (if q < 30294044 then (q == 30183044) else (q == 30294044)))))))) else (if q < 32458593 then (if q < 31384231 then (if q < 30865193 then (if q < 30599405 then (if q < 30411505 then (if q < 30374784 then (q == 30371843) else (q == 30374784)) else (if q < 30483486 then (q == 30411505) else (if q < 30581603 then (q == 30483486) else (q == 30581603)))) else (if q < 30707925 then (if q < 30600304 then (q == 30599405) else (q == 30600304)) else (if q < 30778758 then (q == 30707925) else (if q < 30846456 then (q == 30778758) else (q == 30846456))))) else (if q < 31044189 then (if q < 30929936 then (if q < 30875121 then (q == 30865193) else (q == 30875121)) else (if q < 30932546 then (q == 30929936) else (if q < 31041579 then (q == 30932546) else (q == 31041579)))) else (if q < 31214287 then (if q < 31053775 then (q == 31044189) else (if q < 31150157 then (q == 31053775) else (q == 31150157))) else (if q < 31297820 then (q == 31214287) else (if q < 31365530 then (q == 31297820) else (q == 31365530)))))) else (if q < 31942324 then (if q < 31630961 then (if q < 31476530 then (if q < 31455460 then (q == 31384231) else (q == 31455460)) else (if q < 31593991 then (q == 31476530) else (if q < 31614695 then (q == 31593991) else (q == 31614695)))) else (if q < 31708250 then (if q < 31680081 then (q == 31630961) else (q == 31680081)) else (if q < 31781891 then (q == 31708250) else (if q < 31819760 then (q == 31781891) else (q == 31819760))))) else (if q < 32224065 then (if q < 32066163 then (if q < 32047322 then (q == 31942324) else (q == 32047322)) else (if q < 32112422 then (q == 32066163) else (if q < 32115032 then (q == 32112422) else (q == 32115032)))) else (if q < 32362230 then (if q < 32226675 then (q == 32224065) else (if q < 32313110 then (q == 32226675) else (q == 32313110))) else (if q < 32377853 then (q == 32362230) else (if q < 32378496 then (q == 32377853) else (q == 32378496))))))) else (if q < 33578784 then (if q < 32949002 then (if q < 32813447 then (if q < 32566396 then (if q < 32480306 then (q == 32458593) else (q == 32480306)) else (if q < 32567295 then (q == 32566396) else (if q < 32794857 then (q == 32567295) else (q == 32794857)))) else (if q < 32862567 then (if q < 32832148 then (q == 32813447) else (q == 32832148)) else (if q < 32890736 then (q == 32862567) else (if q < 32941465 then (q == 32890736) else (q == 32941465))))) else (if q < 33229808 then (if q < 33124810 then (if q < 33060645 then (q == 32949002) else (q == 33060645)) else (if q < 33125388 then (q == 33124810) else (if q < 33127998 then (q == 33125388) else (q == 33127998)))) else (if q < 33470981 then (if q < 33381629 then (q == 33229808) else (if q < 33390241 then (q == 33381629) else (q == 33390241))) else (if q < 33560339 then (q == 33470981) else (if q < 33560982 then (q == 33560339) else (q == 33560982)))))) else (if q < 34307874 then (if q < 33909315 then (if q < 33581686 then (if q < 33579683 then (q == 33578784) else (q == 33579683)) else (if q < 33748882 then (q == 33581686) else (if q < 33810147 then (q == 33748882) else (q == 33810147)))) else (if q < 34014313 then (if q < 33961390 then (q == 33909315) else (if q < 33977343 then (q == 33961390) else (q == 33977343))) else (if q < 34033154 then (q == 34014313) else (if q < 34137776 then (q == 34033154) else (q == 34137776))))) else (if q < 34564115 then (if q < 34329221 then (if q < 34310484 then (q == 34307874) else (q == 34310484)) else (if q < 34394017 then (q == 34329221) else (if q < 34396919 then (q == 34394017) else (q == 34396919)))) else (if q < 34591464 then (if q < 34572727 then (q == 34564115) else (if q < 34591247 then (q == 34572727) else (q == 34591247))) else (if q < 34594074 then (q == 34591464) else (if q < 34761270 then (q == 34594074) else (q == 34761270))))))))) else (if q < 42106345 then (if q < 37687661 then (if q < 36156842 then (if q < 35437972 then (if q < 35196799 then (if q < 35026701 then (if q < 35024091 then (q == 34761848) else (q == 35024091)) else (if q < 35091801 then (q == 35026701) else (if q < 35144454 then (q == 35091801) else (q == 35144454)))) else (if q < 35341609 then (if q < 35320262 then (q == 35196799) else (q == 35320262)) else (if q < 35357232 then (q == 35341609) else (if q < 35409307 then (q == 35357232) else (q == 35409307))))) else (if q < 35777138 then (if q < 35662593 then (if q < 35576503 then (q == 35437972) else (q == 35576503)) else (if q < 35773733 then (q == 35662593) else (if q < 35774236 then (q == 35773733) else (q == 35774236)))) else (if q < 35996065 then (if q < 35928381 then (q == 35777138) else (if q < 35944334 then (q == 35928381) else (q == 35944334))) else (if q < 36039381 then (q == 35996065) else (if q < 36104767 then (q == 36039381) else (q == 36104767)))))) else (if q < 36845079 then (if q < 36539718 then (if q < 36209187 then (if q < 36206577 then (q == 36156842) else (q == 36206577)) else (if q < 36344742 then (q == 36209187) else (if q < 36361008 then (q == 36344742) else (q == 36361008)))) else (if q < 36677883 then (if q < 36675273 then (q == 36539718) else (q == 36675273)) else (if q < 36786916 then (q == 36677883) else (if q < 36789526 then (q == 36786916) else (q == 36789526))))) else (if q < 37178551 then (if q < 37043157 then (if q < 36956722 then (q == 36845079) else (q == 36956722)) else (if q < 37107900 then (q == 37043157) else (if q < 37110510 then (q == 37107900) else (q == 37110510)))) else (if q < 37425418 then (if q < 37287253 then (q == 37178551) else (if q < 37376298 then (q == 37287253) else (q == 37376298))) else (if q < 37453587 then (q == 37425418) else (if q < 37543494 then (q == 37453587) else (q == 37543494))))))) else (if q < 39883113 then (if q < 38869826 then (if q < 38123833 then (if q < 37858045 then (if q < 37792659 then (q == 37687661) else (q == 37792659)) else (if q < 38120288 then (q == 37858045) else (if q < 38123190 then (q == 38120288) else (q == 38123190)))) else (if q < 38292996 then (if q < 38290386 then (q == 38123833) else (q == 38290386)) else (if q < 38311733 then (q == 38292996) else (if q < 38540194 then (q == 38311733) else (q == 38540194))))) else (if q < 39135578 then (if q < 38873335 then (if q < 38870725 then (q == 38869826) else (q == 38870725)) else (if q < 39040531 then (q == 38873335) else (if q < 39126966 then (q == 39040531) else (q == 39126966)))) else (if q < 39654652 then (if q < 39302774 then (q == 39135578) else (if q < 39324121 then (q == 39302774) else (q == 39324121))) else (if q < 39759650 then (q == 39654652) else (if q < 39882214 then (q == 39759650) else (q == 39882214)))))) else (if q < 41102569 then (if q < 40336584 then (if q < 40087279 then (if q < 40052312 then (q == 39883113) else (q == 40052312)) else (if q < 40139354 then (q == 40087279) else (if q < 40317743 then (q == 40139354) else (q == 40317743)))) else (if q < 40772038 then (if q < 40507185 then (q == 40336584) else (if q < 40769428 then (q == 40507185) else (q == 40769428))) else (if q < 41064700 then (q == 40772038) else (if q < 41065278 then (q == 41064700) else (q == 41065278))))) else (if q < 41519573 then (if q < 41330131 then (if q < 41269765 then (q == 41102569) else (q == 41269765)) else (if q < 41407930 then (q == 41330131) else (if q < 41500229 then (q == 41407930) else (q == 41500229)))) else (if q < 41850104 then (if q < 41741402 then (q == 41519573) else (if q < 41849205 then (q == 41741402) else (q == 41849205))) else (if q < 41966023 then (q == 41850104) else (if q < 42077666 then (q == 41966023) else (q == 42077666)))))))) else (if q < 47575805 then (if q < 45047790 then (if q < 43413940 then (if q < 42855847 then (if q < 42512617 then (if q < 42247764 then (q == 42106345) else (q == 42247764)) else (if q < 42664438 then (q == 42512617) else (if q < 42853237 then (q == 42664438) else (q == 42853237)))) else (if q < 43148509 then (if q < 43031691 then (q == 42855847) else (q == 43031691)) else (if q < 43260152 then (q == 43148509) else (if q < 43297122 then (q == 43260152) else (q == 43297122))))) else (if q < 44044657 then (if q < 43846924 then (if q < 43603382 then (q == 43413940) else (q == 43603382)) else (if q < 43865625 then (q == 43846924) else (if q < 43933014 then (q == 43865625) else (q == 43933014)))) else (if q < 44596426 then (if q < 44161475 then (q == 44044657) else (if q < 44479608 then (q == 44161475) else (q == 44479608))) else (if q < 44615163 then (q == 44596426) else (if q < 44945402 then (q == 44615163) else (q == 44945402)))))) else (if q < 46128466 then (if q < 45627551 then (if q < 45227143 then (if q < 45115500 then (q == 45047790) else (q == 45115500)) else (if q < 45343961 then (q == 45227143) else (if q < 45380931 then (q == 45343961) else (q == 45380931)))) else (if q < 46060178 then (if q < 45832616 then (q == 45627551) else (q == 45832616)) else (if q < 46063080 then (q == 46060178) else (if q < 46127888 then (q == 46063080) else (q == 46127888))))) else (if q < 46810615 then (if q < 46390709 then (if q < 46230276 then (q == 46128466) else (q == 46230276)) else (if q < 46393319 then (q == 46390709) else (if q < 46563417 then (q == 46393319) else (q == 46563417)))) else (if q < 47242664 then (if q < 47075468 then (q == 46810615) else (if q < 47140854 then (q == 47075468) else (q == 47140854))) else (if q < 47310952 then (q == 47242664) else (if q < 47573195 then (q == 47310952) else (q == 47573195))))))) else (if q < 51805515 then (if q < 49209655 then (if q < 48143987 then (if q < 47711360 then (if q < 47594542 then (q == 47575805) else (q == 47594542)) else (if q < 47823003 then (q == 47711360) else (if q < 48027169 then (q == 47823003) else (q == 48027169)))) else (if q < 48409775 then (if q < 48323340 then (q == 48143987) else (q == 48323340)) else (if q < 49042459 then (q == 48409775) else (if q < 49159277 then (q == 49042459) else (q == 49159277))))) else (if q < 50110978 then (if q < 49678351 then (if q < 49326473 then (q == 49209655) else (q == 49326473)) else (if q < 49789994 then (q == 49678351) else (if q < 49906812 then (q == 49789994) else (q == 49906812)))) else (if q < 51123366 then (if q < 50690739 then (q == 50110978) else (if q < 50793127 then (q == 50690739) else (q == 50793127))) else (if q < 51126268 then (q == 51123366) else (if q < 51293464 then (q == 51126268) else (q == 51293464)))))) else (if q < 56414408 then (if q < 52886191 then (if q < 52136046 then (if q < 51873803 then (q == 51805515) else (q == 51873803)) else (if q < 52138656 then (q == 52136046) else (if q < 52305852 then (q == 52138656) else (q == 52305852)))) else (if q < 54330599 then (if q < 53772506 then (q == 52886191) else (if q < 53889324 then (q == 53772506) else (q == 53889324))) else (if q < 55513085 then (q == 54330599) else (if q < 55856315 then (q == 55513085) else (q == 55856315))))) else (if q < 59393787 then (if q < 57426796 then (if q < 56868703 then (q == 56414408) else (q == 56868703)) else (if q < 57596894 then (q == 57426796) else (if q < 58609282 then (q == 57596894) else (q == 58609282)))) else (if q < 62159745 then (if q < 60075936 then (q == 59393787) else (if q < 60576273 then (q == 60075936) else (q == 60576273))) else (if q < 63172133 then (q == 62159745) else (if q < 65139124 then (q == 63172133) else (q == 65139124)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 249292987 17295624 hit5) (upCost.drop 0) 5 80432872 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 16) 2 65139124 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 16) 1 45607171 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 15) 2 65139124 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 65139124 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 65139124 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 15) 1 45906690 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 14) 2 65139124 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 65139124 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 65139124 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 14) 1 46398143 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 13) 2 65139124 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 2 65139124 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 2 65139124 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 13) 1 46943479 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 12) 2 65139124 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 13) 2 65139124 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 13) 2 65139124 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 12) 1 47137885 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 11) 2 65139124 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 12) 2 65139124 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 12) 2 65139124 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 11) 1 48211136 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 10) 2 65139124 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 11) 2 65139124 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 11) 2 65139124 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 10) 1 48447072 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 9) 2 65139124 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 10) 2 65139124 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 10) 2 65139124 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 9) 1 48941449 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 8) 2 65139124 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 9) 2 65139124 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 9) 2 65139124 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 8) 1 49200202 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 7) 2 65139124 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 8) 2 65139124 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 8) 2 65139124 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 7) 1 50924703 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 6) 2 65139124 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 7) 2 65139124 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 7) 2 65139124 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 6) 1 52969928 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 5) 2 65139124 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 6) 2 65139124 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 6) 2 65139124 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 5) 1 53729363 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 4) 2 65139124 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 5) 2 65139124 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 5) 2 65139124 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 4) 1 54124449 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 3) 2 65139124 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 4) 2 65139124 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 4) 2 65139124 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 3) 1 54946270 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 2) 2 65139124 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 3) 2 65139124 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 3) 2 65139124 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 2) 1 56260908 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 1) 2 65139124 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 2) 2 65139124 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 2) 2 65139124 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 1) 1 56721716 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 2 65139124 0 = false := by
  change scan (hit5) (8417408 :: downCost.drop 1) 2 65139124 0 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 1) 2 65139124 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 249292987 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 249292987 97728496 2 5 17295624 32589372 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := SparseExchangePoints.answer
