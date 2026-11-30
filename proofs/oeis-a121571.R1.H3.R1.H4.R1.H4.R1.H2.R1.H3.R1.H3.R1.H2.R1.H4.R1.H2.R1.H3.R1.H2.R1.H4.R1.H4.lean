import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1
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



private def downCost : List ℕ := [11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 239717577+107303906 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 45971392 then (if q < 39401699 then (if q < 36805839 then (if q < 35623353 then (if q < 35080876 then (if q < 34838848 then (if q < 34720889 then (if q < 34645925 then (if q < 34628336 then (q == 34604774) else (q == 34628336)) else (if q < 34655503 then (q == 34645925) else (if q < 34663040 then (q == 34655503) else (q == 34663040)))) else (if q < 34745290 then (if q < 34728426 then (q == 34720889) else (if q < 34737038 then (q == 34728426) else (q == 34737038))) else (if q < 34798434 then (q == 34745290) else (if q < 34817778 then (q == 34798434) else (q == 34817778))))) else (if q < 34907136 then (if q < 34857368 then (if q < 34839426 then (q == 34838848) else (q == 34839426)) else (if q < 34858267 then (q == 34857368) else (if q < 34860877 then (q == 34858267) else (q == 34860877)))) else (if q < 34993279 then (if q < 34910077 then (q == 34907136) else (if q < 34990669 then (q == 34910077) else (q == 34990669))) else (if q < 35070568 then (q == 34993279) else (if q < 35073470 then (q == 35070568) else (q == 35073470)))))) else (if q < 35352309 then (if q < 35190509 then (if q < 35155840 then (if q < 35153539 then (q == 35080876) else (q == 35153539)) else (if q < 35163377 then (q == 35155840) else (if q < 35185113 then (q == 35163377) else (q == 35185113)))) else (if q < 35275020 then (if q < 35240666 then (q == 35190509) else (if q < 35253307 then (q == 35240666) else (q == 35253307))) else (if q < 35291395 then (q == 35275020) else (if q < 35325629 then (q == 35291395) else (q == 35325629))))) else (if q < 35419187 then (if q < 35403038 then (if q < 35375871 then (q == 35352309) else (if q < 35391838 then (q == 35375871) else (q == 35391838))) else (if q < 35410575 then (q == 35403038) else (if q < 35418970 then (q == 35410575) else (q == 35418970)))) else (if q < 35545969 then (if q < 35506097 then (q == 35419187) else (if q < 35515550 then (q == 35506097) else (q == 35515550))) else (if q < 35586383 then (q == 35545969) else (if q < 35589068 then (q == 35586383) else (q == 35589068))))))) else (if q < 36175765 then (if q < 35851814 then (if q < 35740814 then (if q < 35685450 then (if q < 35675428 then (q == 35623353) else (q == 35675428)) else (if q < 35736179 then (q == 35685450) else (if q < 35740171 then (q == 35736179) else (q == 35740171)))) else (if q < 35811400 then (if q < 35743716 then (q == 35740814) else (if q < 35810822 then (q == 35743716) else (q == 35810822))) else (if q < 35821005 then (q == 35811400) else (if q < 35828411 then (q == 35821005) else (q == 35828411))))) else (if q < 35938044 then (if q < 35903375 then (if q < 35872658 then (q == 35851814) else (q == 35872658)) else (if q < 35910912 then (q == 35903375) else (if q < 35919524 then (q == 35910912) else (q == 35919524)))) else (if q < 36039854 then (if q < 36005959 then (q == 35938044) else (if q < 36021912 then (q == 36005959) else (q == 36021912))) else (if q < 36085858 then (q == 36039854) else (if q < 36173155 then (q == 36085858) else (q == 36173155)))))) else (if q < 36422963 then (if q < 36263085 then (if q < 36253054 then (if q < 36176343 then (q == 36175765) else (q == 36176343)) else (if q < 36253632 then (q == 36253054) else (if q < 36262186 then (q == 36253632) else (q == 36262186)))) else (if q < 36305285 then (if q < 36265695 then (q == 36263085) else (if q < 36303783 then (q == 36265695) else (q == 36303783))) else (if q < 36370888 then (q == 36305285) else (if q < 36372995 then (q == 36370888) else (q == 36372995))))) else (if q < 36601456 then (if q < 36518485 then (if q < 36438586 then (q == 36422963) else (if q < 36487706 then (q == 36438586) else (q == 36487706))) else (if q < 36558357 then (q == 36518485) else (if q < 36595327 then (q == 36558357) else (q == 36595327)))) else (if q < 36739312 then (if q < 36620193 then (q == 36601456) else (if q < 36688583 then (q == 36620193) else (q == 36688583))) else (if q < 36753494 then (q == 36739312) else (if q < 36756104 then (q == 36753494) else (q == 36756104)))))))) else (if q < 38068110 then (if q < 37444672 then (if q < 37120530 then (if q < 36923300 then (if q < 36833393 then (if q < 36823788 then (q == 36805839) else (q == 36823788)) else (if q < 36858492 then (q == 36833393) else (if q < 36922657 then (q == 36858492) else (q == 36922657)))) else (if q < 37034300 then (if q < 36941177 then (q == 36923300) else (if q < 36993886 then (q == 36941177) else (q == 36993886))) else (if q < 37037559 then (q == 37034300) else (if q < 37052820 then (q == 37037559) else (q == 37052820))))) else (if q < 37277476 then (if q < 37188731 then (if q < 37186121 then (q == 37120530) else (q == 37186121)) else (if q < 37266020 then (q == 37188731) else (if q < 37268922 then (q == 37266020) else (q == 37268922)))) else (if q < 37385961 then (if q < 37342862 then (q == 37277476) else (if q < 37358829 then (q == 37342862) else (q == 37358829))) else (if q < 37386178 then (q == 37385961) else (if q < 37436118 then (q == 37386178) else (q == 37436118)))))) else (if q < 37719708 then (if q < 37621072 then (if q < 37487771 then (if q < 37486847 then (q == 37444672) else (q == 37486847)) else (if q < 37502996 then (q == 37487771) else (if q < 37553374 then (q == 37502996) else (q == 37553374)))) else (if q < 37700971 then (if q < 37642419 then (q == 37621072) else (if q < 37670192 then (q == 37642419) else (q == 37670192))) else (if q < 37707162 then (q == 37700971) else (if q < 37710103 then (q == 37707162) else (q == 37710103))))) else (if q < 37935623 then (if q < 37777813 then (if q < 37751700 then (q == 37719708) else (if q < 37759237 then (q == 37751700) else (q == 37759237))) else (if q < 37818805 then (q == 37777813) else (if q < 37870880 then (q == 37818805) else (q == 37870880)))) else (if q < 38006274 then (if q < 37953565 then (q == 37935623) else (if q < 37956467 then (q == 37953565) else (q == 37956467))) else (if q < 38025011 then (q == 38006274) else (if q < 38052849 then (q == 38025011) else (q == 38052849))))))) else (if q < 38628437 then (if q < 38371217 then (if q < 38220045 then (if q < 38195810 then (if q < 38123663 then (q == 38068110) else (q == 38123663)) else (if q < 38200512 then (q == 38195810) else (if q < 38201411 then (q == 38200512) else (q == 38201411)))) else (if q < 38281310 then (if q < 38235306 then (q == 38220045) else (if q < 38270774 then (q == 38235306) else (q == 38270774))) else (if q < 38345995 then (q == 38281310) else (if q < 38368607 then (q == 38345995) else (q == 38368607))))) else (if q < 38457638 then (if q < 38389954 then (if q < 38389094 then (q == 38371217) else (if q < 38389311 then (q == 38389094) else (q == 38389311))) else (if q < 38448506 then (q == 38389954) else (if q < 38454697 then (q == 38448506) else (q == 38454697)))) else (if q < 38506772 then (if q < 38485476 then (q == 38457638) else (if q < 38499235 then (q == 38485476) else (q == 38499235))) else (if q < 38525348 then (q == 38506772) else (if q < 38568447 then (q == 38525348) else (q == 38568447)))))) else (if q < 39118109 then (if q < 38828867 then (if q < 38719550 then (if q < 38704002 then (q == 38628437) else (q == 38704002)) else (if q < 38790779 then (q == 38719550) else (if q < 38800384 then (q == 38790779) else (q == 38800384)))) else (if q < 38948047 then (if q < 38889648 then (q == 38828867) else (if q < 38892589 then (q == 38889648) else (q == 38892589))) else (if q < 38968855 then (q == 38948047) else (if q < 39001291 then (q == 38968855) else (q == 39001291))))) else (if q < 39233011 then (if q < 39136846 then (if q < 39136051 then (q == 39118109) else (if q < 39136629 then (q == 39136051) else (q == 39136629))) else (if q < 39139456 then (q == 39136846) else (if q < 39167625 then (q == 39139456) else (q == 39167625)))) else (if q < 39361285 then (if q < 39308141 then (q == 39233011) else (if q < 39358383 then (q == 39308141) else (q == 39358383))) else (if q < 39382998 then (q == 39361285) else (if q < 39401482 then (q == 39382998) else (q == 39401482))))))))) else (if q < 42214342 then (if q < 40602705 then (if q < 39954689 then (if q < 39716390 then (if q < 39571580 then (if q < 39469987 then (if q < 39467085 then (q == 39401699) else (q == 39467085)) else (if q < 39472928 then (q == 39469987) else (if q < 39528481 then (q == 39472928) else (q == 39528481)))) else (if q < 39643727 then (if q < 39637183 then (q == 39571580) else (if q < 39640124 then (q == 39637183) else (q == 39640124))) else (if q < 39667962 then (q == 39643727) else (if q < 39697549 then (q == 39667962) else (q == 39697549))))) else (if q < 39810923 then (if q < 39726228 then (if q < 39718691 then (q == 39716390) else (q == 39718691)) else (if q < 39793912 then (q == 39726228) else (if q < 39803517 then (q == 39793912) else (q == 39803517)))) else (if q < 39902614 then (if q < 39837871 then (q == 39810923) else (if q < 39902036 then (q == 39837871) else (q == 39902036))) else (if q < 39915160 then (q == 39902614) else (if q < 39920556 then (q == 39915160) else (q == 39920556)))))) else (if q < 40319115 then (if q < 40149017 then (if q < 40011353 then (if q < 39973265 then (q == 39954689) else (q == 39973265)) else (if q < 40108820 then (q == 40011353) else (if q < 40130533 then (q == 40108820) else (q == 40130533)))) else (if q < 40248301 then (if q < 40149234 then (q == 40149017) else (if q < 40151919 then (q == 40149234) else (q == 40151919))) else (if q < 40276784 then (q == 40248301) else (if q < 40284321 then (q == 40276784) else (q == 40284321))))) else (if q < 40473763 then (if q < 40395964 then (if q < 40373673 then (q == 40319115) else (if q < 40391262 then (q == 40373673) else (q == 40391262))) else (if q < 40415497 then (q == 40395964) else (if q < 40466226 then (q == 40415497) else (q == 40466226)))) else (if q < 40541447 then (if q < 40482375 then (q == 40473763) else (if q < 40540869 then (q == 40482375) else (q == 40540869))) else (if q < 40583968 then (q == 40541447) else (if q < 40584763 then (q == 40583968) else (q == 40584763))))))) else (if q < 41459270 then (if q < 41031856 then (if q < 40815905 then (if q < 40736006 then (if q < 40649571 then (q == 40602705) else (q == 40649571)) else (if q < 40738616 then (q == 40736006) else (if q < 40806300 then (q == 40738616) else (q == 40806300)))) else (if q < 40935846 then (if q < 40880035 then (q == 40815905) else (if q < 40915002 then (q == 40880035) else (q == 40915002))) else (if q < 40976398 then (q == 40935846) else (if q < 41024319 then (q == 40976398) else (q == 41024319))))) else (if q < 41251434 then (if q < 41103042 then (if q < 41085100 then (q == 41031856) else (q == 41085100)) else (if q < 41121208 then (q == 41103042) else (if q < 41164307 then (q == 41121208) else (q == 41164307)))) else (if q < 41331503 then (if q < 41296709 then (q == 41251434) else (if q < 41325374 then (q == 41296709) else (q == 41325374))) else (if q < 41368473 then (q == 41331503) else (if q < 41368690 then (q == 41368473) else (q == 41368690)))))) else (if q < 41921680 then (if q < 41556737 then (if q < 41485508 then (if q < 41466807 then (q == 41459270) else (q == 41466807)) else (if q < 41486151 then (q == 41485508) else (if q < 41553835 then (q == 41486151) else (q == 41553835)))) else (if q < 41664540 then (if q < 41578450 then (q == 41556737) else (if q < 41597151 then (q == 41578450) else (q == 41597151))) else (if q < 41683381 then (q == 41664540) else (if q < 41723933 then (q == 41683381) else (q == 41723933))))) else (if q < 42050622 then (if q < 41998969 then (if q < 41926783 then (q == 41921680) else (if q < 41988786 then (q == 41926783) else (q == 41988786))) else (if q < 42007523 then (q == 41998969) else (if q < 42044244 then (q == 42007523) else (q == 42044244)))) else (if q < 42116225 then (if q < 42097488 then (q == 42050622) else (if q < 42116008 then (q == 42097488) else (q == 42116008))) else (if q < 42183923 then (q == 42116225) else (if q < 42206805 then (q == 42183923) else (q == 42206805)))))))) else (if q < 44122235 then (if q < 43109269 then (if q < 42686514 then (if q < 42479773 then (if q < 42263822 then (if q < 42233043 then (q == 42214342) else (q == 42233043)) else (if q < 42340664 then (q == 42263822) else (if q < 42479195 then (q == 42340664) else (q == 42479195)))) else (if q < 42569125 then (if q < 42507860 then (q == 42479773) else (if q < 42550959 then (q == 42507860) else (q == 42550959))) else (if q < 42674318 then (q == 42569125) else (if q < 42676928 then (q == 42674318) else (q == 42676928))))) else (if q < 42847026 then (if q < 42773291 then (if q < 42736321 then (q == 42686514) else (q == 42736321)) else (if q < 42782896 then (q == 42773291) else (if q < 42798157 then (q == 42782896) else (q == 42798157)))) else (if q < 42934068 then (if q < 42930559 then (q == 42847026) else (if q < 42931458 then (q == 42930559) else (q == 42931458))) else (if q < 43011357 then (q == 42934068) else (if q < 43088199 then (q == 43011357) else (q == 43088199)))))) else (if q < 43662259 then (if q < 43340989 then (if q < 43226730 then (if q < 43131298 then (q == 43109269) else (q == 43131298)) else (if q < 43263700 then (q == 43226730) else (if q < 43298494 then (q == 43263700) else (q == 43298494)))) else (if q < 43492161 then (if q < 43452499 then (q == 43340989) else (if q < 43455440 then (q == 43452499) else (q == 43455440))) else (if q < 43520826 then (q == 43492161) else (if q < 43564142 then (q == 43520826) else (q == 43564142))))) else (if q < 43945849 then (if q < 43698902 then (if q < 43680061 then (q == 43662259) else (if q < 43680960 then (q == 43680061) else (q == 43680960))) else (if q < 43856804 then (q == 43698902) else (if q < 43859414 then (q == 43856804) else (q == 43859414)))) else (if q < 44011235 then (if q < 43955777 then (q == 43945849) else (if q < 44010592 then (q == 43955777) else (q == 44010592))) else (if q < 44091332 then (q == 44011235) else (if q < 44113045 then (q == 44091332) else (q == 44113045))))))) else (if q < 45014368 then (if q < 44536116 then (if q < 44373774 then (if q < 44200034 then (if q < 44134431 then (q == 44122235) else (q == 44134431)) else (if q < 44202975 then (q == 44200034) else (if q < 44230813 then (q == 44202975) else (q == 44230813)))) else (if q < 44446186 then (if q < 44378476 then (q == 44373774) else (if q < 44427596 then (q == 44378476) else (q == 44427596))) else (if q < 44464887 then (q == 44446186) else (if q < 44523475 then (q == 44464887) else (q == 44523475))))) else (if q < 44760737 then (if q < 44693384 then (if q < 44574204 then (q == 44536116) else (if q < 44674647 then (q == 44574204) else (q == 44674647))) else (if q < 44703312 then (q == 44693384) else (if q < 44758127 then (q == 44703312) else (q == 44758127)))) else (if q < 44881966 then (if q < 44788906 then (q == 44760737) else (if q < 44862547 then (q == 44788906) else (q == 44862547))) else (if q < 44978348 then (q == 44881966) else (if q < 45006831 then (q == 44978348) else (q == 45006831)))))) else (if q < 45536441 then (if q < 45193078 then (if q < 45103720 then (if q < 45022980 then (q == 45014368) else (q == 45022980)) else (if q < 45126011 then (q == 45103720) else (if q < 45146819 then (q == 45126011) else (q == 45146819)))) else (if q < 45304721 then (if q < 45193721 then (q == 45193078) else (if q < 45212422 then (q == 45193721) else (q == 45212422))) else (if q < 45442886 then (q == 45304721) else (if q < 45459152 then (q == 45442886) else (q == 45459152))))) else (if q < 45665893 then (if q < 45610082 then (if q < 45539249 then (q == 45536441) else (if q < 45560962 then (q == 45539249) else (q == 45560962))) else (if q < 45647052 then (q == 45610082) else (if q < 45647951 then (q == 45647052) else (q == 45647951)))) else (if q < 45894354 then (if q < 45770515 then (q == 45665893) else (if q < 45875513 then (q == 45770515) else (q == 45875513))) else (if q < 45940613 then (q == 45894354) else (if q < 45943223 then (q == 45940613) else (q == 45943223)))))))))) else (if q < 55498364 then (if q < 49923125 then (if q < 47839316 then (if q < 46829538 then (if q < 46308497 then (if q < 46189317 then (if q < 46026756 then (if q < 46022121 then (q == 45971392) else (q == 46022121)) else (if q < 46029658 then (q == 46026756) else (if q < 46141301 then (q == 46029658) else (q == 46141301)))) else (if q < 46206044 then (if q < 46196854 then (q == 46189317) else (if q < 46205466 then (q == 46196854) else (q == 46205466))) else (if q < 46223986 then (q == 46206044) else (if q < 46286784 then (q == 46223986) else (q == 46286784))))) else (if q < 46656830 then (if q < 46462285 then (if q < 46394587 then (q == 46308497) else (q == 46394587)) else (if q < 46551637 then (q == 46462285) else (if q < 46641638 then (q == 46551637) else (q == 46641638)))) else (if q < 46718927 then (if q < 46659440 then (q == 46656830) else (if q < 46660339 then (q == 46659440) else (q == 46660339))) else (if q < 46769656 then (q == 46718927) else (if q < 46777193 then (q == 46769656) else (q == 46777193)))))) else (if q < 47388530 then (if q < 47070711 then (if q < 46989971 then (if q < 46953001 then (q == 46829538) else (q == 46953001)) else (if q < 47042046 then (q == 46989971) else (if q < 47057999 then (q == 47042046) else (q == 47057999)))) else (if q < 47209820 then (if q < 47113810 then (q == 47070711) else (if q < 47209242 then (q == 47113810) else (q == 47209242))) else (if q < 47218432 then (q == 47209820) else (if q < 47299172 then (q == 47218432) else (q == 47299172))))) else (if q < 47628804 then (if q < 47409877 then (if q < 47406472 then (q == 47388530) else (if q < 47406975 then (q == 47406472) else (q == 47406975))) else (if q < 47474673 then (q == 47409877) else (if q < 47577073 then (q == 47474673) else (q == 47577073)))) else (if q < 47672120 then (if q < 47644771 then (q == 47628804) else (if q < 47671903 then (q == 47644771) else (q == 47671903))) else (if q < 47737506 then (q == 47672120) else (if q < 47789581 then (q == 47737506) else (q == 47789581))))))) else (if q < 48854389 then (if q < 48419438 then (if q < 48104747 then (if q < 47842504 then (if q < 47841926 then (q == 47839316) else (q == 47841926)) else (if q < 47861345 then (q == 47842504) else (if q < 47993747 then (q == 47861345) else (q == 47993747)))) else (if q < 48225110 then (if q < 48172457 then (q == 48104747) else (if q < 48222208 then (q == 48172457) else (q == 48222208))) else (if q < 48392306 then (q == 48225110) else (if q < 48400918 then (q == 48392306) else (q == 48400918))))) else (if q < 48657159 then (if q < 48422265 then (if q < 48419655 then (q == 48419438) else (q == 48419655)) else (if q < 48518628 then (q == 48422265) else (if q < 48589461 then (q == 48518628) else (q == 48589461)))) else (if q < 48743249 then (if q < 48675896 then (q == 48657159) else (if q < 48740639 then (q == 48675896) else (q == 48740639))) else (if q < 48811290 then (q == 48743249) else (if q < 48852282 then (q == 48811290) else (q == 48852282)))))) else (if q < 49287233 then (if q < 49076721 then (if q < 48919992 then (if q < 48854892 then (q == 48854389) else (q == 48854892)) else (if q < 49009037 then (q == 48919992) else (if q < 49024990 then (q == 49009037) else (q == 49024990)))) else (if q < 49185423 then (if q < 49086326 then (q == 49076721) else (if q < 49176233 then (q == 49086326) else (q == 49176233))) else (if q < 49237498 then (q == 49185423) else (if q < 49266163 then (q == 49237498) else (q == 49266163))))) else (if q < 49601924 then (if q < 49441664 then (if q < 49404694 then (q == 49287233) else (if q < 49425398 then (q == 49404694) else (q == 49425398))) else (if q < 49490784 then (q == 49441664) else (if q < 49518953 then (q == 49490784) else (q == 49518953)))) else (if q < 49756572 then (if q < 49753027 then (q == 49601924) else (if q < 49755929 then (q == 49753027) else (q == 49755929))) else (if q < 49824256 then (q == 49756572) else (if q < 49867572 then (q == 49824256) else (q == 49867572)))))))) else (if q < 52404777 then (if q < 50938701 then (if q < 50506074 then (if q < 50172933 then (if q < 50034768 then (if q < 49925735 then (q == 49923125) else (q == 49925735)) else (if q < 50037378 then (q == 50034768) else (if q < 50123813 then (q == 50037378) else (q == 50123813)))) else (if q < 50259207 then (if q < 50188556 then (q == 50172933) else (if q < 50189199 then (q == 50188556) else (q == 50189199))) else (if q < 50367909 then (q == 50259207) else (if q < 50503464 then (q == 50367909) else (q == 50503464))))) else (if q < 50752168 then (if q < 50624150 then (if q < 50534243 then (q == 50506074) else (q == 50534243)) else (if q < 50673270 then (q == 50624150) else (if q < 50701439 then (q == 50673270) else (q == 50701439)))) else (if q < 50871348 then (if q < 50759705 then (q == 50752168) else (if q < 50768317 then (q == 50759705) else (q == 50768317))) else (if q < 50935513 then (q == 50871348) else (if q < 50936091 then (q == 50935513) else (q == 50936091)))))) else (if q < 51772093 then (if q < 51371042 then (if q < 51200944 then (if q < 51006742 then (q == 50938701) else (q == 51006742)) else (if q < 51204489 then (q == 51200944) else (if q < 51281778 then (q == 51204489) else (q == 51281778)))) else (if q < 51515852 then (if q < 51371685 then (q == 51371042) else (if q < 51392389 then (q == 51371685) else (q == 51392389))) else (if q < 51620850 then (q == 51515852) else (if q < 51720018 then (q == 51620850) else (q == 51720018))))) else (if q < 52121187 then (if q < 51951381 then (if q < 51948479 then (q == 51772093) else (if q < 51950482 then (q == 51948479) else (q == 51950482))) else (if q < 51969323 then (q == 51951381) else (if q < 52118577 then (q == 51969323) else (q == 52118577)))) else (if q < 52383430 then (if q < 52139924 then (q == 52121187) else (if q < 52207622 then (q == 52139924) else (q == 52207622))) else (if q < 52401950 then (q == 52383430) else (if q < 52402167 then (q == 52401950) else (q == 52402167))))))) else (if q < 53967545 then (if q < 53220010 then (if q < 52962870 then (if q < 52735308 then (if q < 52698017 then (q == 52404777) else (q == 52698017)) else (if q < 52902504 then (q == 52735308) else (if q < 52955157 then (q == 52902504) else (q == 52955157)))) else (if q < 53132968 then (if q < 52963769 then (q == 52962870) else (if q < 53130965 then (q == 52963769) else (q == 53130965))) else (if q < 53152312 then (q == 53132968) else (if q < 53167935 then (q == 53152312) else (q == 53167935))))) else (if q < 53710405 then (if q < 53482843 then (if q < 53374141 then (q == 53220010) else (if q < 53417240 then (q == 53374141) else (q == 53417240))) else (if q < 53584436 then (q == 53482843) else (if q < 53587841 then (q == 53584436) else (q == 53587841)))) else (if q < 53850084 then (if q < 53739084 then (q == 53710405) else (if q < 53806768 then (q == 53739084) else (q == 53806768))) else (if q < 53880503 then (q == 53850084) else (if q < 53915470 then (q == 53880503) else (q == 53915470)))))) else (if q < 54892891 then (if q < 54350421 then (if q < 54145934 then (if q < 54145356 then (q == 53967545) else (q == 54145356)) else (if q < 54164775 then (q == 54145934) else (if q < 54297177 then (q == 54164775) else (q == 54297177)))) else (if q < 54597619 then (if q < 54485976 then (q == 54350421) else (if q < 54488586 then (q == 54485976) else (q == 54488586))) else (if q < 54600229 then (q == 54597619) else (if q < 54822058 then (q == 54600229) else (q == 54822058))))) else (if q < 55158322 then (if q < 54989254 then (if q < 54929861 then (q == 54892891) else (if q < 54930760 then (q == 54929861) else (q == 54930760))) else (if q < 55046679 then (q == 54989254) else (if q < 55097956 then (q == 55046679) else (q == 55097956)))) else (if q < 55264290 then (if q < 55187001 then (q == 55158322) else (if q < 55236121 then (q == 55187001) else (q == 55236121))) else (if q < 55328420 then (q == 55264290) else (if q < 55479663 then (q == 55328420) else (q == 55479663))))))))) else (if q < 63037846 then (if q < 59209122 then (if q < 57675115 then (if q < 56680529 then (if q < 55933893 then (if q < 55677396 then (if q < 55569593 then (q == 55498364) else (q == 55569593)) else (if q < 55745094 then (q == 55677396) else (if q < 55794214 then (q == 55745094) else (q == 55794214)))) else (if q < 56229165 then (if q < 55934536 then (q == 55933893) else (if q < 56112347 then (q == 55934536) else (q == 56112347))) else (if q < 56340808 then (q == 56229165) else (if q < 56492629 then (q == 56340808) else (q == 56492629))))) else (if q < 56946281 then (if q < 56684038 then (if q < 56681428 then (q == 56680529) else (q == 56681428)) else (if q < 56859882 then (q == 56684038) else (if q < 56927580 then (q == 56859882) else (q == 56927580)))) else (if q < 57125313 then (if q < 56976700 then (q == 56946281) else (if q < 57013670 then (q == 56976700) else (q == 57013670))) else (if q < 57242131 then (q == 57125313) else (if q < 57465355 then (q == 57242131) else (q == 57465355)))))) else (if q < 58307799 then (if q < 57863015 then (if q < 57693816 then (if q < 57692917 then (q == 57675115) else (q == 57692917)) else (if q < 57695819 then (q == 57693816) else (if q < 57761205 then (q == 57695819) else (q == 57761205)))) else (if q < 58128446 then (if q < 58023448 then (q == 57863015) else (if q < 58026058 then (q == 58023448) else (q == 58026058))) else (if q < 58147287 then (q == 58128446) else (if q < 58196156 then (q == 58147287) else (q == 58196156))))) else (if q < 58875981 then (if q < 58708207 then (if q < 58424617 then (q == 58307799) else (if q < 58443354 then (q == 58424617) else (q == 58443354))) else (if q < 58773593 then (q == 58708207) else (if q < 58875403 then (q == 58773593) else (q == 58875403)))) else (if q < 59140834 then (if q < 58913272 then (q == 58875981) else (if q < 58943691 then (q == 58913272) else (q == 58943691))) else (if q < 59205934 then (q == 59140834) else (if q < 59208544 then (q == 59205934) else (q == 59208544))))))) else (if q < 60903659 then (if q < 60042514 then (if q < 59659908 then (if q < 59455742 then (if q < 59310932 then (q == 59209122) else (q == 59310932)) else (if q < 59471365 then (q == 59455742) else (if q < 59552105 then (q == 59471365) else (q == 59552105)))) else (if q < 59888369 then (if q < 59660807 then (q == 59659908) else (if q < 59776726 then (q == 59660807) else (q == 59776726))) else (if q < 59891271 then (q == 59888369) else (if q < 59956079 then (q == 59891271) else (q == 59956079))))) else (if q < 60391608 then (if q < 60218900 then (if q < 60058467 then (q == 60042514) else (q == 60058467)) else (if q < 60221510 then (q == 60218900) else (if q < 60323320 then (q == 60221510) else (q == 60323320)))) else (if q < 60675198 then (if q < 60475141 then (q == 60391608) else (if q < 60653851 then (q == 60475141) else (q == 60653851))) else (if q < 60792016 then (q == 60675198) else (if q < 60842394 then (q == 60792016) else (q == 60842394)))))) else (if q < 61743717 then (if q < 61401386 then (if q < 61070855 then (if q < 60959212 then (q == 60903659) else (q == 60959212)) else (if q < 61107825 then (q == 61070855) else (if q < 61224643 then (q == 61107825) else (q == 61224643)))) else (if q < 61490431 then (if q < 61403996 then (q == 61401386) else (if q < 61422733 then (q == 61403996) else (q == 61422733))) else (if q < 61539551 then (q == 61490431) else (if q < 61657627 then (q == 61539551) else (q == 61657627))))) else (if q < 62425866 then (if q < 62237966 then (if q < 61855360 then (q == 61743717) else (if q < 61972178 then (q == 61855360) else (q == 61972178))) else (if q < 62290311 then (q == 62237966) else (if q < 62407129 then (q == 62290311) else (q == 62407129)))) else (if q < 62870650 then (if q < 62756105 then (q == 62425866) else (if q < 62759007 then (q == 62756105) else (q == 62759007))) else (if q < 62926203 then (q == 62870650) else (if q < 62987468 then (q == 62926203) else (q == 62987468)))))))) else (if q < 69495064 then (if q < 65405245 then (if q < 64204022 then (if q < 63768785 then (if q < 63191634 then (if q < 63154664 then (q == 63037846) else (q == 63154664)) else (if q < 63438254 then (q == 63191634) else (if q < 63506542 then (q == 63438254) else (q == 63506542)))) else (if q < 63938591 then (if q < 63771395 then (q == 63768785) else (if q < 63873783 then (q == 63771395) else (q == 63873783))) else (if q < 63939169 then (q == 63938591) else (if q < 64201412 then (q == 63939169) else (q == 64201412))))) else (if q < 64951557 then (if q < 64518930 then (if q < 64374120 then (q == 64204022) else (q == 64374120)) else (if q < 64621318 then (q == 64518930) else (if q < 64886171 then (q == 64621318) else (q == 64886171)))) else (if q < 65216702 then (if q < 64954459 then (q == 64951557) else (if q < 65121655 then (q == 64954459) else (q == 65121655))) else (if q < 65383898 then (q == 65216702) else (if q < 65386508 then (q == 65383898) else (q == 65386508)))))) else (if q < 67411255 then (if q < 65966847 then (if q < 65633706 then (if q < 65522063 then (q == 65405245) else (q == 65522063)) else (if q < 65963338 then (q == 65633706) else (if q < 65964237 then (q == 65963338) else (q == 65964237)))) else (if q < 66853162 then (if q < 66134043 then (q == 65966847) else (if q < 66220478 then (q == 66134043) else (q == 66220478))) else (if q < 66969980 then (q == 66853162) else (if q < 67145824 then (q == 66969980) else (q == 67145824))))) else (if q < 68501442 then (if q < 67717515 then (if q < 67489054 then (q == 67411255) else (if q < 67600697 then (q == 67489054) else (q == 67600697))) else (if q < 68047147 then (q == 67717515) else (if q < 68158790 then (q == 68047147) else (q == 68158790)))) else (if q < 69059535 then (if q < 68593741 then (q == 68501442) else (if q < 68936971 then (q == 68593741) else (q == 68936971))) else (if q < 69229633 then (q == 69059535) else (if q < 69341276 then (q == 69229633) else (q == 69341276))))))) else (if q < 73904127 then (if q < 71425085 then (if q < 70242599 then (if q < 69946749 then (if q < 69684506 then (q == 69495064) else (q == 69684506)) else (if q < 69949359 then (q == 69946749) else (if q < 70242021 then (q == 69949359) else (q == 70242021)))) else (if q < 70696894 then (if q < 70507452 then (q == 70242599) else (if q < 70677550 then (q == 70507452) else (q == 70677550))) else (if q < 71026526 then (q == 70696894) else (if q < 71254987 then (q == 71026526) else (q == 71254987))))) else (if q < 72474443 then (if q < 72141302 then (if q < 71689938 then (q == 71425085) else (if q < 71708675 then (q == 71689938) else (q == 71708675))) else (if q < 72209012 then (q == 72141302) else (if q < 72437473 then (q == 72209012) else (q == 72437473)))) else (if q < 73323788 then (if q < 73156592 then (q == 72474443) else (if q < 73221978 then (q == 73156592) else (q == 73221978))) else (if q < 73656929 then (q == 73323788) else (if q < 73792484 then (q == 73656929) else (q == 73792484)))))) else (if q < 77000324 then (if q < 75240401 then (if q < 74404464 then (if q < 74225111 then (q == 73904127) else (q == 74225111)) else (if q < 74804872 then (q == 74404464) else (if q < 75237499 then (q == 74804872) else (q == 75237499)))) else (if q < 76252789 then (if q < 75407597 then (q == 75240401) else (if q < 75987936 then (q == 75407597) else (q == 75987936))) else (if q < 76419985 then (q == 76252789) else (if q < 76771863 then (q == 76419985) else (q == 76771863))))) else (if q < 79970448 then (if q < 78219780 then (if q < 77204490 then (q == 77000324) else (if q < 77886639 then (q == 77204490) else (q == 77886639))) else (if q < 78386976 then (q == 78219780) else (if q < 78967315 then (q == 78386976) else (q == 78967315)))) else (if q < 83507920 then (if q < 80982836 then (q == 79970448) else (if q < 82949827 then (q == 80982836) else (q == 82949827))) else (if q < 84690406 then (q == 83507920) else (if q < 89253257 then (q == 84690406) else (q == 89253257)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 239717577 34593632 hit4) (upCost.drop 0) 4 72710274 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 32) 3 89253257 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 32) 2 66863968 22389289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 31) 3 89253257 0 = false := by
  change scan (hit4) (22389289 :: downCost.drop 32) 3 89253257 0 = false
  exact scan_reassemble (hit4) 22389289 (downCost.drop 32) 3 89253257 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 31) 2 66885887 22367370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 30) 3 89253257 0 = false := by
  change scan (hit4) (22367370 :: downCost.drop 31) 3 89253257 0 = false
  exact scan_reassemble (hit4) 22367370 (downCost.drop 31) 3 89253257 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 30) 2 66898331 22354926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 29) 3 89253257 0 = false := by
  change scan (hit4) (22354926 :: downCost.drop 30) 3 89253257 0 = false
  exact scan_reassemble (hit4) 22354926 (downCost.drop 30) 3 89253257 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 29) 2 66942297 22310960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 28) 3 89253257 0 = false := by
  change scan (hit4) (22310960 :: downCost.drop 29) 3 89253257 0 = false
  exact scan_reassemble (hit4) 22310960 (downCost.drop 29) 3 89253257 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 28) 2 66977748 22275509 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 27) 3 89253257 0 = false := by
  change scan (hit4) (22275509 :: downCost.drop 28) 3 89253257 0 = false
  exact scan_reassemble (hit4) 22275509 (downCost.drop 28) 3 89253257 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 27) 2 67041431 22211826 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 26) 3 89253257 0 = false := by
  change scan (hit4) (22211826 :: downCost.drop 27) 3 89253257 0 = false
  exact scan_reassemble (hit4) 22211826 (downCost.drop 27) 3 89253257 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 26) 2 67148877 22104380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 25) 3 89253257 0 = false := by
  change scan (hit4) (22104380 :: downCost.drop 26) 3 89253257 0 = false
  exact scan_reassemble (hit4) 22104380 (downCost.drop 26) 3 89253257 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 25) 2 67213590 22039667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 24) 3 89253257 0 = false := by
  change scan (hit4) (22039667 :: downCost.drop 25) 3 89253257 0 = false
  exact scan_reassemble (hit4) 22039667 (downCost.drop 25) 3 89253257 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 24) 2 67248967 22004290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 23) 3 89253257 0 = false := by
  change scan (hit4) (22004290 :: downCost.drop 24) 3 89253257 0 = false
  exact scan_reassemble (hit4) 22004290 (downCost.drop 24) 3 89253257 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 23) 2 67326170 21927087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 22) 3 89253257 0 = false := by
  change scan (hit4) (21927087 :: downCost.drop 23) 3 89253257 0 = false
  exact scan_reassemble (hit4) 21927087 (downCost.drop 23) 3 89253257 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 22) 2 67368164 21885093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 21) 3 89253257 0 = false := by
  change scan (hit4) (21885093 :: downCost.drop 22) 3 89253257 0 = false
  exact scan_reassemble (hit4) 21885093 (downCost.drop 22) 3 89253257 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 21) 2 67459369 21793888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 20) 3 89253257 0 = false := by
  change scan (hit4) (21793888 :: downCost.drop 21) 3 89253257 0 = false
  exact scan_reassemble (hit4) 21793888 (downCost.drop 21) 3 89253257 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 20) 2 67863941 21389316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 19) 3 89253257 0 = false := by
  change scan (hit4) (21389316 :: downCost.drop 20) 3 89253257 0 = false
  exact scan_reassemble (hit4) 21389316 (downCost.drop 20) 3 89253257 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 19) 2 68007088 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 18) 3 89253257 0 = false := by
  change scan (hit4) (21246169 :: downCost.drop 19) 3 89253257 0 = false
  exact scan_reassemble (hit4) 21246169 (downCost.drop 19) 3 89253257 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 18) 2 68247819 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 17) 3 89253257 0 = false := by
  change scan (hit4) (21005438 :: downCost.drop 18) 3 89253257 0 = false
  exact scan_reassemble (hit4) 21005438 (downCost.drop 18) 3 89253257 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 17) 2 68335426 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 16) 3 89253257 0 = false := by
  change scan (hit4) (20917831 :: downCost.drop 17) 3 89253257 0 = false
  exact scan_reassemble (hit4) 20917831 (downCost.drop 17) 3 89253257 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 16) 2 68833690 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 15) 3 89253257 0 = false := by
  change scan (hit4) (20419567 :: downCost.drop 16) 3 89253257 0 = false
  exact scan_reassemble (hit4) 20419567 (downCost.drop 16) 3 89253257 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 15) 2 68946195 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 14) 3 89253257 0 = false := by
  change scan (hit4) (20307062 :: downCost.drop 15) 3 89253257 0 = false
  exact scan_reassemble (hit4) 20307062 (downCost.drop 15) 3 89253257 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 14) 2 69311560 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 13) 3 89253257 0 = false := by
  change scan (hit4) (19941697 :: downCost.drop 14) 3 89253257 0 = false
  exact scan_reassemble (hit4) 19941697 (downCost.drop 14) 3 89253257 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 13) 2 69721304 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 12) 3 89253257 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 3 89253257 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 3 89253257 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 13) 2 70020823 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 13) 1 50488870 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 12) 2 70020823 19232434 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 70020823 19232434 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 70020823 19232434
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 11) 3 89253257 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 3 89253257 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 3 89253257 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 13) 2 70512276 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 13) 1 50980323 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 12) 2 70512276 18740981 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 70512276 18740981 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 70512276 18740981
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 12) 1 51279842 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 11) 2 70512276 18740981 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 70512276 18740981 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 70512276 18740981
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 10) 3 89253257 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 3 89253257 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 3 89253257 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 13) 2 71057612 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 13) 1 51525659 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 12) 2 71057612 18195645 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 71057612 18195645 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 71057612 18195645
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 12) 1 51825178 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 11) 2 71057612 18195645 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 71057612 18195645 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 71057612 18195645
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 11) 1 52316631 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 10) 2 71057612 18195645 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 71057612 18195645 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 71057612 18195645
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 9) 3 89253257 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 3 89253257 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 3 89253257 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 13) 2 71252018 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 13) 1 51720065 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 12) 2 71252018 18001239 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 71252018 18001239 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 71252018 18001239
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 12) 1 52019584 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 11) 2 71252018 18001239 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 71252018 18001239 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 71252018 18001239
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 11) 1 52511037 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 10) 2 71252018 18001239 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 71252018 18001239 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 71252018 18001239
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 10) 1 53056373 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 9) 2 71252018 18001239 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 71252018 18001239 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 71252018 18001239
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 8) 3 89253257 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 3 89253257 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 3 89253257 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 13) 2 72325269 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 13) 1 52793316 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 12) 2 72325269 16927988 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 72325269 16927988 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 72325269 16927988
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 12) 1 53092835 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 11) 2 72325269 16927988 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 72325269 16927988 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 72325269 16927988
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 11) 1 53584288 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 10) 2 72325269 16927988 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 72325269 16927988 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 72325269 16927988
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 10) 1 54129624 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 9) 2 72325269 16927988 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 72325269 16927988 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 72325269 16927988
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 9) 1 54324030 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 8) 2 72325269 16927988 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 72325269 16927988 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 72325269 16927988
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 7) 3 89253257 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 3 89253257 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 3 89253257 0
    (by decide) (by decide) down4Chunk68 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 13) 2 72561205 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 13) 1 53029252 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 12) 2 72561205 16692052 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 72561205 16692052 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 72561205 16692052
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 12) 1 53328771 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 11) 2 72561205 16692052 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 72561205 16692052 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 72561205 16692052
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 11) 1 53820224 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 10) 2 72561205 16692052 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 72561205 16692052 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 72561205 16692052
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 10) 1 54365560 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 9) 2 72561205 16692052 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 72561205 16692052 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 72561205 16692052
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 9) 1 54559966 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 8) 2 72561205 16692052 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 72561205 16692052 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 72561205 16692052
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 8) 1 55633217 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 7) 2 72561205 16692052 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 72561205 16692052 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 72561205 16692052
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 6) 3 89253257 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 3 89253257 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 3 89253257 0
    (by decide) (by decide) down4Chunk80 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 13) 2 73055582 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 13) 1 53523629 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 12) 2 73055582 16197675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 73055582 16197675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 73055582 16197675
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 12) 1 53823148 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 11) 2 73055582 16197675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 73055582 16197675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 73055582 16197675
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 11) 1 54314601 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 10) 2 73055582 16197675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 73055582 16197675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 73055582 16197675
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 10) 1 54859937 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 9) 2 73055582 16197675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 73055582 16197675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 73055582 16197675
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 9) 1 55054343 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 8) 2 73055582 16197675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 73055582 16197675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 73055582 16197675
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 8) 1 56127594 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 7) 2 73055582 16197675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 73055582 16197675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 73055582 16197675
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 7) 1 56363530 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 6) 2 73055582 16197675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 2 73055582 16197675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 2 73055582 16197675
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 5) 3 89253257 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 6) 3 89253257 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 6) 3 89253257 0
    (by decide) (by decide) down4Chunk94 down4Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 13) 2 73314335 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 13) 1 53782382 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 12) 2 73314335 15938922 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 73314335 15938922 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 73314335 15938922
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 12) 1 54081901 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 11) 2 73314335 15938922 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 73314335 15938922 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 73314335 15938922
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 11) 1 54573354 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 10) 2 73314335 15938922 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 73314335 15938922 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 73314335 15938922
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 10) 1 55118690 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 9) 2 73314335 15938922 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 73314335 15938922 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 73314335 15938922
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 9) 1 55313096 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 8) 2 73314335 15938922 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 73314335 15938922 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 73314335 15938922
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan (hit4) (downCost.drop 8) 1 56386347 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan (hit4) (downCost.drop 7) 2 73314335 15938922 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 73314335 15938922 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 73314335 15938922
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan (hit4) (downCost.drop 7) 1 56622283 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan (hit4) (downCost.drop 6) 2 73314335 15938922 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 2 73314335 15938922 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 2 73314335 15938922
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan (hit4) (downCost.drop 6) 1 57116660 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan (hit4) (downCost.drop 5) 2 73314335 15938922 = false := by
  change scan (hit4) (16197675 :: downCost.drop 6) 2 73314335 15938922 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 6) 2 73314335 15938922
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk128 : scan (hit4) (downCost.drop 4) 3 89253257 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 5) 3 89253257 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 5) 3 89253257 0
    (by decide) (by decide) down4Chunk110 down4Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk129 : scan (hit4) (downCost.drop 13) 2 75038836 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk130 : scan (hit4) (downCost.drop 13) 1 55506883 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk131 : scan (hit4) (downCost.drop 12) 2 75038836 14214421 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 75038836 14214421 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 75038836 14214421
    (by decide) (by decide) down4Chunk129 down4Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk132 : scan (hit4) (downCost.drop 12) 1 55806402 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk133 : scan (hit4) (downCost.drop 11) 2 75038836 14214421 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 75038836 14214421 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 75038836 14214421
    (by decide) (by decide) down4Chunk131 down4Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk134 : scan (hit4) (downCost.drop 11) 1 56297855 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk135 : scan (hit4) (downCost.drop 10) 2 75038836 14214421 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 75038836 14214421 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 75038836 14214421
    (by decide) (by decide) down4Chunk133 down4Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk136 : scan (hit4) (downCost.drop 10) 1 56843191 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk137 : scan (hit4) (downCost.drop 9) 2 75038836 14214421 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 75038836 14214421 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 75038836 14214421
    (by decide) (by decide) down4Chunk135 down4Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk138 : scan (hit4) (downCost.drop 9) 1 57037597 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk139 : scan (hit4) (downCost.drop 8) 2 75038836 14214421 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 75038836 14214421 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 75038836 14214421
    (by decide) (by decide) down4Chunk137 down4Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk140 : scan (hit4) (downCost.drop 8) 1 58110848 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk141 : scan (hit4) (downCost.drop 7) 2 75038836 14214421 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 75038836 14214421 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 75038836 14214421
    (by decide) (by decide) down4Chunk139 down4Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk142 : scan (hit4) (downCost.drop 7) 1 58346784 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk143 : scan (hit4) (downCost.drop 6) 2 75038836 14214421 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 2 75038836 14214421 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 2 75038836 14214421
    (by decide) (by decide) down4Chunk141 down4Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk144 : scan (hit4) (downCost.drop 6) 1 58841161 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk145 : scan (hit4) (downCost.drop 5) 2 75038836 14214421 = false := by
  change scan (hit4) (16197675 :: downCost.drop 6) 2 75038836 14214421 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 6) 2 75038836 14214421
    (by decide) (by decide) down4Chunk143 down4Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk146 : scan (hit4) (downCost.drop 5) 1 59099914 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk147 : scan (hit4) (downCost.drop 4) 2 75038836 14214421 = false := by
  change scan (hit4) (15938922 :: downCost.drop 5) 2 75038836 14214421 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 5) 2 75038836 14214421
    (by decide) (by decide) down4Chunk145 down4Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk148 : scan (hit4) (downCost.drop 3) 3 89253257 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 4) 3 89253257 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 4) 3 89253257 0
    (by decide) (by decide) down4Chunk128 down4Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk149 : scan (hit4) (downCost.drop 13) 2 77084061 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk150 : scan (hit4) (downCost.drop 13) 1 57552108 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk151 : scan (hit4) (downCost.drop 12) 2 77084061 12169196 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 77084061 12169196 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 77084061 12169196
    (by decide) (by decide) down4Chunk149 down4Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk152 : scan (hit4) (downCost.drop 12) 1 57851627 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk153 : scan (hit4) (downCost.drop 11) 2 77084061 12169196 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 77084061 12169196 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 77084061 12169196
    (by decide) (by decide) down4Chunk151 down4Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk154 : scan (hit4) (downCost.drop 11) 1 58343080 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk155 : scan (hit4) (downCost.drop 10) 2 77084061 12169196 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 77084061 12169196 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 77084061 12169196
    (by decide) (by decide) down4Chunk153 down4Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk156 : scan (hit4) (downCost.drop 10) 1 58888416 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk157 : scan (hit4) (downCost.drop 9) 2 77084061 12169196 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 77084061 12169196 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 77084061 12169196
    (by decide) (by decide) down4Chunk155 down4Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk158 : scan (hit4) (downCost.drop 9) 1 59082822 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk159 : scan (hit4) (downCost.drop 8) 2 77084061 12169196 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 77084061 12169196 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 77084061 12169196
    (by decide) (by decide) down4Chunk157 down4Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk160 : scan (hit4) (downCost.drop 8) 1 60156073 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk161 : scan (hit4) (downCost.drop 7) 2 77084061 12169196 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 77084061 12169196 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 77084061 12169196
    (by decide) (by decide) down4Chunk159 down4Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk162 : scan (hit4) (downCost.drop 7) 1 60392009 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk163 : scan (hit4) (downCost.drop 6) 2 77084061 12169196 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 2 77084061 12169196 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 2 77084061 12169196
    (by decide) (by decide) down4Chunk161 down4Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk164 : scan (hit4) (downCost.drop 6) 1 60886386 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk165 : scan (hit4) (downCost.drop 5) 2 77084061 12169196 = false := by
  change scan (hit4) (16197675 :: downCost.drop 6) 2 77084061 12169196 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 6) 2 77084061 12169196
    (by decide) (by decide) down4Chunk163 down4Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk166 : scan (hit4) (downCost.drop 5) 1 61145139 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk167 : scan (hit4) (downCost.drop 4) 2 77084061 12169196 = false := by
  change scan (hit4) (15938922 :: downCost.drop 5) 2 77084061 12169196 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 5) 2 77084061 12169196
    (by decide) (by decide) down4Chunk165 down4Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk168 : scan (hit4) (downCost.drop 4) 1 62869640 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk169 : scan (hit4) (downCost.drop 3) 2 77084061 12169196 = false := by
  change scan (hit4) (14214421 :: downCost.drop 4) 2 77084061 12169196 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 4) 2 77084061 12169196
    (by decide) (by decide) down4Chunk167 down4Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk170 : scan (hit4) (downCost.drop 2) 3 89253257 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 3) 3 89253257 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 3) 3 89253257 0
    (by decide) (by decide) down4Chunk148 down4Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk171 : scan (hit4) (downCost.drop 13) 2 77843496 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk172 : scan (hit4) (downCost.drop 13) 1 58311543 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk173 : scan (hit4) (downCost.drop 12) 2 77843496 11409761 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 77843496 11409761 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 77843496 11409761
    (by decide) (by decide) down4Chunk171 down4Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk174 : scan (hit4) (downCost.drop 12) 1 58611062 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk175 : scan (hit4) (downCost.drop 11) 2 77843496 11409761 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 77843496 11409761 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 77843496 11409761
    (by decide) (by decide) down4Chunk173 down4Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk176 : scan (hit4) (downCost.drop 11) 1 59102515 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk177 : scan (hit4) (downCost.drop 10) 2 77843496 11409761 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 77843496 11409761 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 77843496 11409761
    (by decide) (by decide) down4Chunk175 down4Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk178 : scan (hit4) (downCost.drop 10) 1 59647851 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk179 : scan (hit4) (downCost.drop 9) 2 77843496 11409761 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 77843496 11409761 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 77843496 11409761
    (by decide) (by decide) down4Chunk177 down4Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk180 : scan (hit4) (downCost.drop 9) 1 59842257 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk181 : scan (hit4) (downCost.drop 8) 2 77843496 11409761 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 77843496 11409761 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 77843496 11409761
    (by decide) (by decide) down4Chunk179 down4Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk182 : scan (hit4) (downCost.drop 8) 1 60915508 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk183 : scan (hit4) (downCost.drop 7) 2 77843496 11409761 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 77843496 11409761 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 77843496 11409761
    (by decide) (by decide) down4Chunk181 down4Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk184 : scan (hit4) (downCost.drop 7) 1 61151444 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk185 : scan (hit4) (downCost.drop 6) 2 77843496 11409761 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 2 77843496 11409761 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 2 77843496 11409761
    (by decide) (by decide) down4Chunk183 down4Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk186 : scan (hit4) (downCost.drop 6) 1 61645821 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk187 : scan (hit4) (downCost.drop 5) 2 77843496 11409761 = false := by
  change scan (hit4) (16197675 :: downCost.drop 6) 2 77843496 11409761 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 6) 2 77843496 11409761
    (by decide) (by decide) down4Chunk185 down4Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk188 : scan (hit4) (downCost.drop 5) 1 61904574 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk189 : scan (hit4) (downCost.drop 4) 2 77843496 11409761 = false := by
  change scan (hit4) (15938922 :: downCost.drop 5) 2 77843496 11409761 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 5) 2 77843496 11409761
    (by decide) (by decide) down4Chunk187 down4Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk190 : scan (hit4) (downCost.drop 4) 1 63629075 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk191 : scan (hit4) (downCost.drop 3) 2 77843496 11409761 = false := by
  change scan (hit4) (14214421 :: downCost.drop 4) 2 77843496 11409761 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 4) 2 77843496 11409761
    (by decide) (by decide) down4Chunk189 down4Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk192 : scan (hit4) (downCost.drop 3) 1 65674300 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk193 : scan (hit4) (downCost.drop 2) 2 77843496 11409761 = false := by
  change scan (hit4) (12169196 :: downCost.drop 3) 2 77843496 11409761 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 3) 2 77843496 11409761
    (by decide) (by decide) down4Chunk191 down4Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk194 : scan (hit4) (downCost.drop 1) 3 89253257 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 2) 3 89253257 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 2) 3 89253257 0
    (by decide) (by decide) down4Chunk170 down4Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk195 : scan (hit4) (downCost.drop 13) 2 78238582 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk196 : scan (hit4) (downCost.drop 13) 1 58706629 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk197 : scan (hit4) (downCost.drop 12) 2 78238582 11014675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 78238582 11014675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 78238582 11014675
    (by decide) (by decide) down4Chunk195 down4Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk198 : scan (hit4) (downCost.drop 12) 1 59006148 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk199 : scan (hit4) (downCost.drop 11) 2 78238582 11014675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 78238582 11014675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 78238582 11014675
    (by decide) (by decide) down4Chunk197 down4Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk200 : scan (hit4) (downCost.drop 11) 1 59497601 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk201 : scan (hit4) (downCost.drop 10) 2 78238582 11014675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 78238582 11014675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 78238582 11014675
    (by decide) (by decide) down4Chunk199 down4Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk202 : scan (hit4) (downCost.drop 10) 1 60042937 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk203 : scan (hit4) (downCost.drop 9) 2 78238582 11014675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 78238582 11014675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 78238582 11014675
    (by decide) (by decide) down4Chunk201 down4Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk204 : scan (hit4) (downCost.drop 9) 1 60237343 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk205 : scan (hit4) (downCost.drop 8) 2 78238582 11014675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 78238582 11014675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 78238582 11014675
    (by decide) (by decide) down4Chunk203 down4Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk206 : scan (hit4) (downCost.drop 8) 1 61310594 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk207 : scan (hit4) (downCost.drop 7) 2 78238582 11014675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 78238582 11014675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 78238582 11014675
    (by decide) (by decide) down4Chunk205 down4Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk208 : scan (hit4) (downCost.drop 7) 1 61546530 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk209 : scan (hit4) (downCost.drop 6) 2 78238582 11014675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 2 78238582 11014675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 2 78238582 11014675
    (by decide) (by decide) down4Chunk207 down4Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk210 : scan (hit4) (downCost.drop 6) 1 62040907 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk211 : scan (hit4) (downCost.drop 5) 2 78238582 11014675 = false := by
  change scan (hit4) (16197675 :: downCost.drop 6) 2 78238582 11014675 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 6) 2 78238582 11014675
    (by decide) (by decide) down4Chunk209 down4Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk212 : scan (hit4) (downCost.drop 5) 1 62299660 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk213 : scan (hit4) (downCost.drop 4) 2 78238582 11014675 = false := by
  change scan (hit4) (15938922 :: downCost.drop 5) 2 78238582 11014675 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 5) 2 78238582 11014675
    (by decide) (by decide) down4Chunk211 down4Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk214 : scan (hit4) (downCost.drop 4) 1 64024161 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk215 : scan (hit4) (downCost.drop 3) 2 78238582 11014675 = false := by
  change scan (hit4) (14214421 :: downCost.drop 4) 2 78238582 11014675 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 4) 2 78238582 11014675
    (by decide) (by decide) down4Chunk213 down4Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk216 : scan (hit4) (downCost.drop 3) 1 66069386 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk217 : scan (hit4) (downCost.drop 2) 2 78238582 11014675 = false := by
  change scan (hit4) (12169196 :: downCost.drop 3) 2 78238582 11014675 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 3) 2 78238582 11014675
    (by decide) (by decide) down4Chunk215 down4Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk218 : scan (hit4) (downCost.drop 2) 1 66828821 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk219 : scan (hit4) (downCost.drop 1) 2 78238582 11014675 = false := by
  change scan (hit4) (11409761 :: downCost.drop 2) 2 78238582 11014675 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 2) 2 78238582 11014675
    (by decide) (by decide) down4Chunk217 down4Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 89253257 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 1) 3 89253257 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 1) 3 89253257 0
    (by decide) (by decide) down4Chunk194 down4Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239717577 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239717577 107303906 3 4 34593632 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([11014675,11409761,12169196] : List ℕ).toFinset downCost.toFinset 3 12169196 34593632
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1.H4 := SparseExchangePoints.answer
