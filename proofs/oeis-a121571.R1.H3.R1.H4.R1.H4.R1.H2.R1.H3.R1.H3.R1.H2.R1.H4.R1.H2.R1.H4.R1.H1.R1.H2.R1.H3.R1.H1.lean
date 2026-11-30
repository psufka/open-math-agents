import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 254070212+92951271 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 27790070 then (if q < 22948419 then (if q < 20932898 then (if q < 19901356 then (if q < 19528080 then (if q < 19333752 then (if q < 19265464 then (if q < 19176419 then (q == 19136005) else (if q < 19213389 then (q == 19176419) else (q == 19213389))) else (if q < 19330207 then (q == 19265464) else (if q < 19330850 then (q == 19330207) else (q == 19330850)))) else (if q < 19419595 then (if q < 19400858 then (q == 19333752) else (if q < 19411041 then (q == 19400858) else (q == 19411041))) else (if q < 19500948 then (if q < 19462694 then (q == 19419595) else (q == 19462694)) else (if q < 19509560 then (q == 19500948) else (q == 19509560))))) else (if q < 19763191 then (if q < 19629890 then (if q < 19528297 then (q == 19528080) else (if q < 19595995 then (q == 19528297) else (q == 19595995))) else (if q < 19645115 then (q == 19629890) else (if q < 19675894 then (q == 19645115) else (q == 19675894)))) else (if q < 19843090 then (if q < 19765801 then (q == 19763191) else (if q < 19784538 then (q == 19765801) else (q == 19784538))) else (if q < 19852222 then (if q < 19849281 then (q == 19843090) else (q == 19849281)) else (if q < 19893819 then (q == 19852222) else (q == 19893819)))))) else (if q < 20346140 then (if q < 20098586 then (if q < 19963031 then (if q < 19919932 then (q == 19901356) else (if q < 19960924 then (q == 19919932) else (q == 19960924))) else (if q < 20012999 then (q == 19963031) else (if q < 20077742 then (q == 20012999) else (q == 20077742)))) else (if q < 20194968 then (if q < 20148393 then (q == 20098586) else (if q < 20185363 then (q == 20148393) else (q == 20185363))) else (if q < 20342631 then (if q < 20210229 then (q == 20194968) else (q == 20210229)) else (if q < 20343530 then (q == 20342631) else (q == 20343530))))) else (if q < 20531430 then (if q < 20512693 then (if q < 20395875 then (q == 20346140) else (if q < 20423429 then (q == 20395875) else (q == 20423429))) else (if q < 20513336 then (q == 20512693) else (if q < 20531213 then (q == 20513336) else (q == 20531213)))) else (if q < 20710566 then (if q < 20534040 then (q == 20531430) else (if q < 20627595 then (q == 20534040) else (q == 20627595))) else (if q < 20864571 then (if q < 20861669 then (q == 20710566) else (q == 20861669)) else (if q < 20867512 then (q == 20864571) else (q == 20867512))))))) else (if q < 21810081 then (if q < 21349273 then (if q < 21110974 then (if q < 21034708 then (if q < 20976214 then (q == 20932898) else (if q < 21031767 then (q == 20976214) else (q == 21031767))) else (if q < 21092133 then (q == 21034708) else (if q < 21093032 then (q == 21092133) else (q == 21093032)))) else (if q < 21260228 then (if q < 21143410 then (q == 21110974) else (if q < 21232455 then (q == 21143410) else (q == 21232455))) else (if q < 21297198 then (if q < 21281575 then (q == 21260228) else (q == 21281575)) else (if q < 21309744 then (q == 21297198) else (q == 21309744))))) else (if q < 21546503 then (if q < 21525117 then (if q < 21367849 then (q == 21349273) else (if q < 21503404 then (q == 21367849) else (q == 21503404))) else (if q < 21543601 then (q == 21525117) else (if q < 21543818 then (q == 21543601) else (q == 21543818)))) else (if q < 21642885 then (if q < 21612106 then (q == 21546503) else (if q < 21615047 then (q == 21612106) else (q == 21615047))) else (if q < 21785846 then (if q < 21713699 then (q == 21642885) else (q == 21713699)) else (if q < 21790548 then (q == 21785846) else (q == 21790548)))))) else (if q < 22294038 then (if q < 21979347 then (if q < 21868347 then (if q < 21839668 then (q == 21810081) else (if q < 21860810 then (q == 21839668) else (q == 21860810))) else (if q < 21876959 then (q == 21868347) else (if q < 21936031 then (q == 21876959) else (q == 21936031)))) else (if q < 22044733 then (if q < 21979990 then (q == 21979347) else (if q < 22044155 then (q == 21979990) else (q == 22044155))) else (if q < 22115384 then (if q < 22096808 then (q == 22044733) else (q == 22096808)) else (if q < 22274619 then (q == 22115384) else (q == 22274619))))) else (if q < 22538083 then (if q < 22418903 then (if q < 22309586 then (q == 22294038) else (if q < 22390420 then (q == 22309586) else (q == 22390420))) else (if q < 22479684 then (if q < 22426440 then (q == 22418903) else (q == 22426440)) else (if q < 22515792 then (q == 22479684) else (q == 22515792)))) else (if q < 22726087 then (if q < 22558891 then (q == 22538083) else (if q < 22624494 then (q == 22558891) else (q == 22624494))) else (if q < 22729492 then (if q < 22726882 then (q == 22726087) else (q == 22726882)) else (if q < 22880735 then (q == 22729492) else (q == 22880735)))))))) else (if q < 25075544 then (if q < 23874357 then (if q < 23316264 then (if q < 23059124 then (if q < 22991735 then (if q < 22951321 then (q == 22948419) else (if q < 22973034 then (q == 22951321) else (q == 22973034))) else (if q < 23022154 then (q == 22991735) else (if q < 23057121 then (q == 23022154) else (q == 23057121)))) else (if q < 23118517 then (if q < 23060023 then (q == 23059124) else (if q < 23077965 then (q == 23060023) else (q == 23077965))) else (if q < 23287585 then (if q < 23227219 then (q == 23118517) else (q == 23227219)) else (if q < 23306426 then (q == 23287585) else (q == 23306426))))) else (if q < 23601389 then (if q < 23492072 then (if q < 23393553 then (q == 23316264) else (if q < 23438828 then (q == 23393553) else (q == 23438828))) else (if q < 23510592 then (q == 23492072) else (if q < 23510809 then (q == 23510592) else (q == 23510809)))) else (if q < 23698856 then (if q < 23608926 then (q == 23601389) else (if q < 23627627 then (q == 23608926) else (q == 23627627))) else (if q < 23739270 then (if q < 23720569 then (q == 23698856) else (q == 23720569)) else (if q < 23806659 then (q == 23739270) else (q == 23806659)))))) else (if q < 24470071 then (if q < 24130905 then (if q < 24068902 then (if q < 23963709 then (q == 23874357) else (if q < 24063799 then (q == 23963709) else (q == 24063799))) else (if q < 24071512 then (q == 24068902) else (if q < 24072411 then (q == 24071512) else (q == 24072411)))) else (if q < 24241610 then (if q < 24192741 then (q == 24130905) else (if q < 24239607 then (q == 24192741) else (q == 24239607))) else (if q < 24328652 then (if q < 24326042 then (q == 24241610) else (q == 24326042)) else (if q < 24405941 then (q == 24328652) else (q == 24405941))))) else (if q < 24711244 then (if q < 24621314 then (if q < 24482783 then (q == 24470071) else (if q < 24525882 then (q == 24482783) else (q == 24525882))) else (if q < 24621892 then (q == 24621314) else (if q < 24693078 then (q == 24621892) else (q == 24693078)))) else (if q < 24915410 then (if q < 24819047 then (q == 24711244) else (if q < 24886745 then (q == 24819047) else (q == 24886745))) else (if q < 24989145 then (if q < 24958726 then (q == 24915410) else (q == 24958726)) else (if q < 25056843 then (q == 24989145) else (q == 25056843))))))) else (if q < 26437062 then (if q < 25822180 then (if q < 25405819 then (if q < 25253998 then (if q < 25076187 then (q == 25075544) else (if q < 25251388 then (q == 25076187) else (q == 25251388))) else (if q < 25254576 then (q == 25253998) else (if q < 25273417 then (q == 25254576) else (q == 25273417)))) else (if q < 25597559 then (if q < 25516819 then (q == 25405819) else (if q < 25594618 then (q == 25516819) else (q == 25594618))) else (if q < 25706261 then (if q < 25634280 then (q == 25597559) else (q == 25634280)) else (if q < 25804378 then (q == 25706261) else (q == 25804378))))) else (if q < 26097896 then (if q < 26001533 then (if q < 25823079 then (q == 25822180) else (if q < 25930700 then (q == 25823079) else (q == 25930700))) else (if q < 26069231 then (q == 26001533) else (if q < 26087968 then (q == 26069231) else (q == 26087968)))) else (if q < 26264354 then (if q < 26152711 then (q == 26097896) else (if q < 26155321 then (q == 26152711) else (q == 26155321))) else (if q < 26276550 then (if q < 26266964 then (q == 26264354) else (q == 26266964)) else (if q < 26372932 then (q == 26276550) else (q == 26372932)))))) else (if q < 27165099 then (if q < 26816766 then (if q < 26607006 then (if q < 26520595 then (q == 26437062) else (if q < 26588305 then (q == 26520595) else (q == 26588305))) else (if q < 26678235 then (q == 26607006) else (if q < 26699305 then (q == 26678235) else (q == 26699305)))) else (if q < 26902856 then (if q < 26837470 then (q == 26816766) else (if q < 26853736 then (q == 26837470) else (q == 26853736))) else (if q < 27004666 then (if q < 26931025 then (q == 26902856) else (q == 26931025)) else (if q < 27042535 then (q == 27004666) else (q == 27042535))))) else (if q < 27535885 then (if q < 27335197 then (if q < 27270097 then (q == 27165099) else (if q < 27288938 then (q == 27270097) else (q == 27288938))) else (if q < 27446840 then (if q < 27337807 then (q == 27335197) else (q == 27337807)) else (if q < 27449450 then (q == 27446840) else (q == 27449450)))) else (if q < 27601271 then (if q < 27585005 then (q == 27535885) else (if q < 27600628 then (q == 27585005) else (q == 27600628))) else (if q < 27703081 then (if q < 27681368 then (q == 27601271) else (q == 27681368)) else (if q < 27789171 then (q == 27703081) else (q == 27789171))))))))) else (if q < 35310054 then (if q < 30885368 then (if q < 29237088 then (if q < 28604404 then (if q < 28164240 then (if q < 28054923 then (if q < 28017632 then (q == 27790070) else (if q < 28036222 then (q == 28017632) else (q == 28036222))) else (if q < 28085342 then (q == 28054923) else (if q < 28113511 then (q == 28085342) else (q == 28113511)))) else (if q < 28347585 then (if q < 28171777 then (q == 28164240) else (if q < 28283420 then (q == 28171777) else (q == 28283420))) else (if q < 28350773 then (if q < 28348163 then (q == 28347585) else (q == 28348163)) else (if q < 28452583 then (q == 28350773) else (q == 28452583))))) else (if q < 28802458 then (if q < 28783114 then (if q < 28613016 then (q == 28604404) else (if q < 28693756 then (q == 28613016) else (q == 28693756))) else (if q < 28783757 then (q == 28783114) else (if q < 28801559 then (q == 28783757) else (q == 28801559)))) else (if q < 29032922 then (if q < 28804461 then (q == 28802458) else (if q < 28971657 then (q == 28804461) else (q == 28971657))) else (if q < 29184165 then (if q < 29132090 then (q == 29032922) else (q == 29132090)) else (if q < 29200118 then (q == 29184165) else (q == 29200118)))))) else (if q < 29984045 then (if q < 29616792 then (if q < 29530649 then (if q < 29255929 then (q == 29237088) else (if q < 29360551 then (q == 29255929) else (q == 29360551))) else (if q < 29533259 then (q == 29530649) else (if q < 29551996 then (q == 29533259) else (q == 29551996)))) else (if q < 29795502 then (if q < 29619694 then (q == 29616792) else (if q < 29786890 then (q == 29619694) else (q == 29786890))) else (if q < 29814239 then (if q < 29814022 then (q == 29795502) else (q == 29814022)) else (if q < 29816849 then (q == 29814239) else (q == 29816849))))) else (if q < 30419574 then (if q < 30249476 then (if q < 29984623 then (q == 29984045) else (if q < 30246866 then (q == 29984623) else (q == 30246866))) else (if q < 30314576 then (q == 30249476) else (if q < 30367229 then (q == 30314576) else (q == 30367229)))) else (if q < 30580007 then (if q < 30543037 then (q == 30419574) else (if q < 30564384 then (q == 30543037) else (q == 30564384))) else (if q < 30660747 then (if q < 30632082 then (q == 30580007) else (q == 30632082)) else (if q < 30799278 then (q == 30660747) else (q == 30799278))))))) else (if q < 32599073 then (if q < 31583783 then (if q < 31218840 then (if q < 30999913 then (if q < 30996508 then (q == 30885368) else (if q < 30997011 then (q == 30996508) else (q == 30997011))) else (if q < 31151156 then (q == 30999913) else (if q < 31167109 then (q == 31151156) else (q == 31167109)))) else (if q < 31379617 then (if q < 31262156 then (q == 31218840) else (if q < 31327542 then (q == 31262156) else (q == 31327542))) else (if q < 31431962 then (if q < 31429352 then (q == 31379617) else (q == 31429352)) else (if q < 31567517 then (q == 31431962) else (q == 31567517))))) else (if q < 32067854 then (if q < 31900658 then (if q < 31762493 then (q == 31583783) else (if q < 31898048 then (q == 31762493) else (q == 31898048))) else (if q < 32009691 then (q == 31900658) else (if q < 32012301 then (q == 32009691) else (q == 32012301)))) else (if q < 32330675 then (if q < 32179497 then (q == 32067854) else (if q < 32265932 then (q == 32179497) else (q == 32265932))) else (if q < 32401326 then (if q < 32333285 then (q == 32330675) else (q == 32333285)) else (if q < 32510028 then (q == 32401326) else (q == 32510028)))))) else (if q < 33762969 then (if q < 33080820 then (if q < 32766269 then (if q < 32648193 then (q == 32599073) else (if q < 32676362 then (q == 32648193) else (q == 32676362))) else (if q < 32910436 then (q == 32766269) else (if q < 33015434 then (q == 32910436) else (q == 33015434)))) else (if q < 33346608 then (if q < 33343063 then (q == 33080820) else (if q < 33345965 then (q == 33343063) else (q == 33345965))) else (if q < 33515771 then (if q < 33513161 then (q == 33346608) else (q == 33513161)) else (if q < 33534508 then (q == 33515771) else (q == 33534508))))) else (if q < 34525549 then (if q < 34096110 then (if q < 34092601 then (q == 33762969) else (if q < 34093500 then (q == 34092601) else (q == 34093500))) else (if q < 34349741 then (if q < 34263306 then (q == 34096110) else (q == 34263306)) else (if q < 34358353 then (q == 34349741) else (q == 34358353)))) else (if q < 34982425 then (if q < 34546896 then (q == 34525549) else (if q < 34877427 then (q == 34546896) else (q == 34877427))) else (if q < 35105888 then (if q < 35104989 then (q == 34982425) else (q == 35104989)) else (if q < 35275087 then (q == 35105888) else (q == 35275087)))))))) else (if q < 41453051 then (if q < 38254466 then (if q < 36723004 then (if q < 35994813 then (if q < 35559359 then (if q < 35362129 then (q == 35310054) else (if q < 35540518 then (q == 35362129) else (q == 35540518))) else (if q < 35729960 then (q == 35559359) else (if q < 35992203 then (q == 35729960) else (q == 35992203)))) else (if q < 36325344 then (if q < 36287475 then (q == 35994813) else (if q < 36288053 then (q == 36287475) else (q == 36288053))) else (if q < 36552906 then (if q < 36492540 then (q == 36325344) else (q == 36492540)) else (if q < 36630705 then (q == 36552906) else (q == 36630705))))) else (if q < 37300441 then (if q < 37071980 then (if q < 36742348 then (q == 36723004) else (if q < 36964177 then (q == 36742348) else (q == 36964177))) else (if q < 37072879 then (q == 37071980) else (if q < 37188798 then (q == 37072879) else (q == 37188798)))) else (if q < 37735392 then (if q < 37329120 then (q == 37300441) else (if q < 37470539 then (q == 37329120) else (q == 37470539))) else (if q < 38076012 then (if q < 37887213 then (q == 37735392) else (q == 37887213)) else (if q < 38078622 then (q == 38076012) else (q == 38078622)))))) else (if q < 39837938 then (if q < 39069699 then (if q < 38519897 then (if q < 38371284 then (q == 38254466) else (if q < 38482927 then (q == 38371284) else (q == 38482927))) else (if q < 38636715 then (q == 38519897) else (if q < 38826157 then (q == 38636715) else (q == 38826157)))) else (if q < 39267432 then (if q < 39088400 then (q == 39069699) else (if q < 39155789 then (q == 39088400) else (q == 39155789))) else (if q < 39702383 then (if q < 39384250 then (q == 39267432) else (q == 39384250)) else (if q < 39819201 then (q == 39702383) else (q == 39819201))))) else (if q < 40603706 then (if q < 40338275 then (if q < 40168177 then (q == 39837938) else (if q < 40270565 then (q == 40168177) else (q == 40270565))) else (if q < 40449918 then (q == 40338275) else (if q < 40566736 then (q == 40449918) else (q == 40566736)))) else (if q < 41282953 then (if q < 40850326 then (q == 40603706) else (if q < 41055391 then (q == 40850326) else (q == 41055391))) else (if q < 41350663 then (if q < 41285855 then (q == 41282953) else (q == 41285855)) else (if q < 41351241 then (q == 41350663) else (q == 41351241))))))) else (if q < 45913514 then (if q < 43045778 then (if q < 42363629 then (if q < 41786192 then (if q < 41613484 then (q == 41453051) else (if q < 41616094 then (q == 41613484) else (q == 41616094))) else (if q < 42033390 then (q == 41786192) else (if q < 42298243 then (q == 42033390) else (q == 42298243)))) else (if q < 42795970 then (if q < 42465439 then (q == 42363629) else (if q < 42533727 then (q == 42465439) else (q == 42533727))) else (if q < 42817317 then (if q < 42798580 then (q == 42795970) else (q == 42798580)) else (if q < 42934135 then (q == 42817317) else (q == 42934135))))) else (if q < 44382052 then (if q < 43546115 then (if q < 43249944 then (q == 43045778) else (if q < 43366762 then (q == 43249944) else (q == 43366762))) else (if q < 43632550 then (q == 43546115) else (if q < 44265234 then (q == 43632550) else (q == 44265234)))) else (if q < 44901126 then (if q < 44432430 then (q == 44382052) else (if q < 44549248 then (q == 44432430) else (q == 44549248))) else (if q < 45129587 then (if q < 45012769 then (q == 44901126) else (q == 45012769)) else (if q < 45333753 then (q == 45129587) else (q == 45333753)))))) else (if q < 49553374 then (if q < 47096578 then (if q < 46349043 then (if q < 46015902 then (q == 45913514) else (if q < 46346141 then (q == 46015902) else (q == 46346141))) else (if q < 46516239 then (q == 46349043) else (if q < 47028290 then (q == 46516239) else (q == 47028290)))) else (if q < 47528627 then (if q < 47358821 then (q == 47096578) else (if q < 47361431 then (q == 47358821) else (q == 47361431))) else (if q < 48995281 then (if q < 48108966 then (q == 47528627) else (q == 48108966)) else (if q < 49112099 then (q == 48995281) else (q == 49112099))))) else (if q < 53832057 then (if q < 51637183 then (if q < 50735860 then (q == 49553374) else (if q < 51079090 then (q == 50735860) else (q == 51079090))) else (if q < 52649571 then (if q < 52091478 then (q == 51637183) else (q == 52091478)) else (if q < 52819669 then (q == 52649571) else (q == 52819669)))) else (if q < 55799048 then (if q < 54616562 then (q == 53832057) else (if q < 55298711 then (q == 54616562) else (q == 55298711))) else (if q < 58394908 then (if q < 57382520 then (q == 55799048) else (q == 57382520)) else (if q < 60361899 then (q == 58394908) else (q == 60361899))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 254070212 19071070 hit5) (upCost.drop 0) 5 73880201 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 15) 2 60361899 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 15) 1 40829946 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 14) 2 60361899 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 60361899 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 60361899 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 14) 1 41129465 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 13) 2 60361899 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 60361899 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 60361899 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 13) 1 41620918 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 12) 2 60361899 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 60361899 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 60361899 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 12) 1 42166254 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 11) 2 60361899 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 60361899 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 60361899 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 11) 1 42360660 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 10) 2 60361899 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 60361899 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 60361899 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 10) 1 43433911 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 9) 2 60361899 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 60361899 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 60361899 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 9) 1 43669847 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 8) 2 60361899 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 60361899 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 60361899 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 8) 1 44164224 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 7) 2 60361899 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 60361899 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 60361899 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 7) 1 44422977 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 6) 2 60361899 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 60361899 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 60361899 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 6) 1 46147478 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 5) 2 60361899 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 60361899 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 60361899 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 5) 1 48192703 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 4) 2 60361899 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 60361899 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 60361899 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 4) 1 48952138 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 3) 2 60361899 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 2 60361899 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 2 60361899 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 3) 1 49347224 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 2) 2 60361899 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 2 60361899 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 2 60361899 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 2) 1 50169045 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 1) 2 60361899 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 2) 2 60361899 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 2) 2 60361899 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 1) 1 51483683 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 2 60361899 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 1) 2 60361899 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 1) 2 60361899 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 254070212 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 254070212 92951271 2 5 19071070 32589372 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := SparseExchangePoints.answer
