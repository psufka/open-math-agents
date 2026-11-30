import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 245652804+101368679 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 31058659 then (if q < 23402359 then (if q < 20063270 then (if q < 18636199 then (if q < 18076928 then (if q < 17750921 then (if q < 17434690 then (if q < 17327390 then (if q < 17317937 then (if q < 17316023 then (q == 17308689) else (q == 17316023)) else (if q < 17326491 then (q == 17317937) else (q == 17326491))) else (if q < 17344080 then (if q < 17341635 then (q == 17327390) else (q == 17341635)) else (if q < 17394779 then (q == 17344080) else (if q < 17411790 then (q == 17394779) else (q == 17411790))))) else (if q < 17583725 then (if q < 17496589 then (if q < 17435193 then (q == 17434690) else (q == 17435193)) else (if q < 17544510 then (q == 17496589) else (if q < 17581454 then (q == 17544510) else (q == 17581454)))) else (if q < 17657022 then (if q < 17605291 then (q == 17583725) else (q == 17605291)) else (if q < 17677221 then (q == 17657022) else (if q < 17684498 then (q == 17677221) else (q == 17684498)))))) else (if q < 17851694 then (if q < 17780861 then (if q < 17771625 then (if q < 17770896 then (q == 17750921) else (q == 17770896)) else (if q < 17776586 then (q == 17771625) else (if q < 17779031 then (q == 17776586) else (q == 17779031)))) else (if q < 17817799 then (if q < 17801650 then (q == 17780861) else (q == 17801650)) else (if q < 17837011 then (q == 17817799) else (if q < 17846464 then (q == 17837011) else (q == 17846464))))) else (if q < 17984995 then (if q < 17889563 then (if q < 17888664 then (q == 17851694) else (q == 17888664)) else (if q < 17912141 then (q == 17889563) else (if q < 17979461 then (q == 17912141) else (q == 17979461)))) else (if q < 18021965 then (if q < 18005482 then (q == 17984995) else (q == 18005482)) else (if q < 18023784 then (q == 18021965) else (if q < 18074026 then (q == 18023784) else (q == 18074026))))))) else (if q < 18404557 then (if q < 18247727 then (if q < 18182225 then (if q < 18101864 then (if q < 18099254 then (q == 18076928) else (q == 18099254)) else (if q < 18117125 then (q == 18101864) else (q == 18117125))) else (if q < 18191683 then (if q < 18184835 then (q == 18182225) else (q == 18184835)) else (if q < 18244124 then (q == 18191683) else (if q < 18244825 then (q == 18244124) else (q == 18244825))))) else (if q < 18322691 then (if q < 18271270 then (if q < 18250426 then (q == 18247727) else (q == 18250426)) else (if q < 18271962 then (q == 18271270) else (if q < 18287223 then (q == 18271962) else (q == 18287223)))) else (if q < 18356925 then (if q < 18328989 then (q == 18322691) else (q == 18328989)) else (if q < 18359370 then (q == 18356925) else (if q < 18383605 then (q == 18359370) else (q == 18383605)))))) else (if q < 18509555 then (if q < 18438466 then (if q < 18414923 then (if q < 18407167 then (q == 18404557) else (q == 18407167)) else (if q < 18420524 then (q == 18414923) else (if q < 18434334 then (q == 18420524) else (q == 18434334)))) else (if q < 18447656 then (if q < 18441871 then (q == 18438466) else (q == 18441871)) else (if q < 18500423 then (q == 18447656) else (if q < 18508977 then (q == 18500423) else (q == 18508977))))) else (if q < 18551152 then (if q < 18524121 then (if q < 18519160 then (q == 18509555) else (q == 18519160)) else (if q < 18526566 then (q == 18524121) else (if q < 18528396 then (q == 18526566) else (q == 18528396)))) else (if q < 18617679 then (if q < 18577265 then (q == 18551152) else (q == 18577265)) else (if q < 18618054 then (q == 18617679) else (if q < 18624310 then (q == 18618054) else (q == 18624310)))))))) else (if q < 19427311 then (if q < 19018805 then (if q < 18784013 then (if q < 18704114 then (if q < 18680354 then (if q < 18660798 then (q == 18636199) else (q == 18660798)) else (if q < 18703897 then (q == 18680354) else (q == 18703897))) else (if q < 18753017 then (if q < 18726996 then (q == 18704114) else (q == 18726996)) else (if q < 18763940 then (q == 18753017) else (if q < 18769500 then (q == 18763940) else (q == 18769500))))) else (if q < 18880784 then (if q < 18849399 then (if q < 18839508 then (q == 18784013) else (q == 18839508)) else (if q < 18852301 then (q == 18849399) else (if q < 18859707 then (q == 18852301) else (q == 18859707)))) else (if q < 18992427 then (if q < 18924529 then (q == 18880784) else (q == 18924529)) else (if q < 18995262 then (q == 18992427) else (if q < 18999964 then (q == 18995262) else (q == 18999964)))))) else (if q < 19281740 then (if q < 19114544 then (if q < 19070226 then (if q < 19019497 then (q == 19018805) else (q == 19019497)) else (if q < 19071150 then (q == 19070226) else (if q < 19089316 then (q == 19071150) else (q == 19089316)))) else (if q < 19204451 then (if q < 19187968 then (q == 19114544) else (q == 19187968)) else (if q < 19256512 then (q == 19204451) else (if q < 19260115 then (q == 19256512) else (q == 19260115))))) else (if q < 19299611 then (if q < 19284928 then (if q < 19284350 then (q == 19281740) else (q == 19284350)) else (if q < 19293482 then (q == 19284928) else (if q < 19294381 then (q == 19293482) else (q == 19294381)))) else (if q < 19335079 then (if q < 19332469 then (q == 19299611) else (q == 19332469)) else (if q < 19360058 then (q == 19335079) else (if q < 19410300 then (q == 19360058) else (q == 19410300))))))) else (if q < 19692742 then (if q < 19531548 then (if q < 19451649 then (if q < 19432912 then (if q < 19427889 then (q == 19427311) else (q == 19427889)) else (if q < 19451432 then (q == 19432912) else (q == 19451432))) else (if q < 19511475 then (if q < 19454259 then (q == 19451649) else (q == 19454259)) else (if q < 19519002 then (q == 19511475) else (if q < 19521943 then (q == 19519002) else (q == 19521943))))) else (if q < 19630142 then (if q < 19587043 then (if q < 19547171 then (q == 19531548) else (q == 19547171)) else (if q < 19589653 then (q == 19587043) else (if q < 19628319 then (q == 19589653) else (q == 19628319)))) else (if q < 19651489 then (if q < 19639600 then (q == 19630142) else (q == 19639600)) else (if q < 19676088 then (q == 19651489) else (if q < 19692041 then (q == 19676088) else (q == 19692041)))))) else (if q < 19886383 then (if q < 19843284 then (if q < 19784790 then (if q < 19768307 then (q == 19692742) else (q == 19768307)) else (if q < 19806796 then (q == 19784790) else (if q < 19818685 then (q == 19806796) else (q == 19818685)))) else (if q < 19862079 then (if q < 19852474 then (q == 19843284) else (q == 19852474)) else (if q < 19862840 then (q == 19862079) else (if q < 19864689 then (q == 19862840) else (q == 19864689))))) else (if q < 19972473 then (if q < 19935503 then (if q < 19893172 then (q == 19886383) else (q == 19893172)) else (if q < 19951986 then (q == 19935503) else (if q < 19967077 then (q == 19951986) else (q == 19967077)))) else (if q < 20012352 then (if q < 20007650 then (q == 19972473) else (q == 20007650)) else (if q < 20031885 then (q == 20012352) else (if q < 20041017 then (q == 20031885) else (q == 20041017))))))))) else (if q < 21605752 then (if q < 20875228 then (if q < 20443179 then (if q < 20200934 then (if q < 20108715 then (if q < 20084116 then (if q < 20082614 then (q == 20063270) else (q == 20082614)) else (if q < 20107593 then (q == 20084116) else (q == 20107593))) else (if q < 20157835 then (if q < 20118320 then (q == 20108715) else (q == 20118320)) else (if q < 20174913 then (q == 20157835) else (if q < 20182450 then (q == 20174913) else (q == 20182450))))) else (if q < 20297316 then (if q < 20211816 then (if q < 20201151 then (q == 20200934) else (q == 20201151)) else (if q < 20217417 then (q == 20211816) else (if q < 20294706 then (q == 20217417) else (q == 20294706)))) else (if q < 20387135 then (if q < 20372446 then (q == 20297316) else (q == 20372446)) else (if q < 20423623 then (q == 20387135) else (if q < 20440277 then (q == 20423623) else (q == 20440277)))))) else (if q < 20701488 then (if q < 20592786 then (if q < 20467414 then (if q < 20466722 then (q == 20443179) else (q == 20466722)) else (if q < 20475968 then (q == 20467414) else (if q < 20518143 then (q == 20475968) else (q == 20518143)))) else (if q < 20633918 then (if q < 20610375 then (q == 20592786) else (q == 20610375)) else (if q < 20640707 then (q == 20633918) else (if q < 20654622 then (q == 20640707) else (q == 20654622))))) else (if q < 20780386 then (if q < 20720008 then (if q < 20704429 then (q == 20701488) else (q == 20704429)) else (if q < 20729657 then (q == 20720008) else (if q < 20751004 then (q == 20729657) else (q == 20751004)))) else (if q < 20810805 then (if q < 20787923 then (q == 20780386) else (q == 20787923)) else (if q < 20856250 then (q == 20810805) else (if q < 20867822 then (q == 20856250) else (q == 20867822))))))) else (if q < 21309097 then (if q < 21075658 then (if q < 20979465 then (if q < 20893965 then (if q < 20891520 then (q == 20875228) else (q == 20891520)) else (if q < 20899566 then (q == 20893965) else (q == 20899566))) else (if q < 20984861 then (if q < 20982251 then (q == 20979465) else (q == 20982251)) else (if q < 21034960 then (q == 20984861) else (if q < 21056307 then (q == 21034960) else (q == 21056307))))) else (if q < 21194838 then (if q < 21119981 then (if q < 21076236 then (q == 21075658) else (q == 21076236)) else (if q < 21154959 then (q == 21119981) else (if q < 21173125 then (q == 21154959) else (q == 21173125)))) else (if q < 21227106 then (if q < 21223503 then (q == 21194838) else (q == 21223503)) else (if q < 21266602 then (q == 21227106) else (if q < 21291201 then (q == 21266602) else (q == 21291201)))))) else (if q < 21477192 then (if q < 21394302 then (if q < 21340321 then (if q < 21309996 then (q == 21309097) else (q == 21309996)) else (if q < 21377291 then (q == 21340321) else (if q < 21383420 then (q == 21377291) else (q == 21383420)))) else (if q < 21402157 then (if q < 21399903 then (q == 21394302) else (q == 21399903)) else (if q < 21449613 then (q == 21402157) else (if q < 21455567 then (q == 21449613) else (q == 21455567))))) else (if q < 21527921 then (if q < 21488934 then (if q < 21479802 then (q == 21477192) else (q == 21479802)) else (if q < 21498539 then (q == 21488934) else (if q < 21527022 then (q == 21498539) else (q == 21527022)))) else (if q < 21535458 then (if q < 21530531 then (q == 21527921) else (q == 21530531)) else (if q < 21538068 then (q == 21535458) else (if q < 21566237 then (q == 21538068) else (q == 21566237)))))))) else (if q < 22559777 then (if q < 22088624 then (if q < 21860163 then (if q < 21667010 then (if q < 21622763 then (if q < 21615357 then (q == 21605752) else (q == 21615357)) else (if q < 21659733 then (q == 21622763) else (q == 21659733))) else (if q < 21735298 then (if q < 21732396 then (q == 21667010) else (q == 21732396)) else (if q < 21800311 then (q == 21735298) else (if q < 21823193 then (q == 21800311) else (q == 21823193))))) else (if q < 21979343 then (if q < 21878874 then (if q < 21871540 then (q == 21860163) else (q == 21871540)) else (if q < 21902494 then (q == 21878874) else (if q < 21974641 then (q == 21902494) else (q == 21974641)))) else (if q < 22038736 then (if q < 21997541 then (q == 21979343) else (q == 21997541)) else (if q < 22056632 then (q == 22038736) else (if q < 22059440 then (q == 22056632) else (q == 22059440)))))) else (if q < 22339437 then (if q < 22167925 then (if q < 22124826 then (if q < 22096161 then (q == 22088624) else (q == 22096161)) else (if q < 22164737 then (q == 22124826) else (if q < 22167347 then (q == 22164737) else (q == 22167347)))) else (if q < 22258722 then (if q < 22168142 then (q == 22167925) else (q == 22168142)) else (if q < 22311501 then (q == 22258722) else (if q < 22313772 then (q == 22311501) else (q == 22313772))))) else (if q < 22414545 then (if q < 22387069 then (if q < 22341882 then (q == 22339437) else (q == 22341882)) else (if q < 22389679 then (q == 22387069) else (if q < 22407268 then (q == 22389679) else (q == 22407268)))) else (if q < 22491583 then (if q < 22430168 then (q == 22414545) else (q == 22430168)) else (if q < 22542312 then (q == 22491583) else (if q < 22547846 then (q == 22542312) else (q == 22547846))))))) else (if q < 23001317 then (if q < 22834813 then (if q < 22726235 then (if q < 22632099 then (if q < 22607698 then (q == 22559777) else (q == 22607698)) else (if q < 22671420 then (q == 22632099) else (if q < 22709508 then (q == 22671420) else (q == 22709508)))) else (if q < 22747686 then (if q < 22745076 then (q == 22726235) else (q == 22745076)) else (if q < 22788238 then (q == 22747686) else (if q < 22806975 then (q == 22788238) else (q == 22806975))))) else (if q < 22946456 then (if q < 22850074 then (if q < 22842219 then (q == 22834813) else (q == 22842219)) else (if q < 22897530 then (q == 22850074) else (if q < 22914882 then (q == 22897530) else (q == 22914882)))) else (if q < 22977774 then (if q < 22974939 then (q == 22946456) else (q == 22974939)) else (if q < 22982476 then (q == 22977774) else (if q < 22983375 then (q == 22982476) else (q == 22983375)))))) else (if q < 23180313 then (if q < 23089417 then (if q < 23063274 then (if q < 23042649 then (q == 23001317) else (q == 23042649)) else (if q < 23071828 then (q == 23063274) else (if q < 23086972 then (q == 23071828) else (q == 23086972)))) else (if q < 23140116 then (if q < 23137214 then (q == 23089417) else (q == 23137214)) else (if q < 23161829 then (q == 23140116) else (if q < 23177703 then (q == 23161829) else (q == 23177703))))) else (if q < 23289847 then (if q < 23239118 then (if q < 23180530 then (q == 23180313) else (q == 23180530)) else (if q < 23271110 then (q == 23239118) else (if q < 23278647 then (q == 23271110) else (q == 23278647)))) else (if q < 23326791 then (if q < 23307312 then (q == 23289847) else (q == 23307312)) else (if q < 23350411 then (q == 23326791) else (if q < 23392906 then (q == 23350411) else (q == 23392906)))))))))) else (if q < 27253622 then (if q < 25177350 then (if q < 24254892 then (if q < 23819363 then (if q < 23610831 then (if q < 23569555 then (if q < 23493987 then (if q < 23422558 then (q == 23402359) else (q == 23422558)) else (if q < 23504549 then (q == 23493987) else (q == 23504549))) else (if q < 23572743 then (if q < 23572165 then (q == 23569555) else (q == 23572165)) else (if q < 23582348 then (q == 23572743) else (if q < 23589754 then (q == 23582348) else (q == 23589754))))) else (if q < 23730011 then (if q < 23634001 then (if q < 23612654 then (q == 23610831) else (q == 23612654)) else (if q < 23645065 then (q == 23634001) else (if q < 23722474 then (q == 23645065) else (q == 23722474)))) else (if q < 23750819 then (if q < 23738623 then (q == 23730011) else (q == 23738623)) else (if q < 23767302 then (q == 23750819) else (if q < 23790184 then (q == 23767302) else (q == 23790184)))))) else (if q < 24063152 then (if q < 23908721 then (if q < 23844591 then (if q < 23834986 then (q == 23819363) else (q == 23834986)) else (if q < 23847201 then (q == 23844591) else (if q < 23862462 then (q == 23847201) else (q == 23862462)))) else (if q < 23994864 then (if q < 23990162 then (q == 23908721) else (q == 23990162)) else (if q < 23995763 then (q == 23994864) else (if q < 24055615 then (q == 23995763) else (q == 24055615))))) else (if q < 24152504 then (if q < 24080016 then (if q < 24074326 then (q == 24063152) else (q == 24074326)) else (if q < 24140441 then (q == 24080016) else (if q < 24149894 then (q == 24140441) else (q == 24149894)))) else (if q < 24164962 then (if q < 24157425 then (q == 24152504) else (q == 24157425)) else (if q < 24192094 then (q == 24164962) else (if q < 24192993 then (q == 24192094) else (q == 24192993))))))) else (if q < 24687035 then (if q < 24425691 then (if q < 24362799 then (if q < 24325395 then (if q < 24319700 then (q == 24254892) else (q == 24319700)) else (if q < 24360189 then (q == 24325395) else (q == 24360189))) else (if q < 24381536 then (if q < 24369647 then (q == 24362799) else (q == 24369647)) else (if q < 24405294 then (q == 24381536) else (if q < 24406135 then (q == 24405294) else (q == 24406135))))) else (if q < 24582521 then (if q < 24498354 then (if q < 24449234 then (q == 24425691) else (q == 24449234)) else (if q < 24514837 then (q == 24498354) else (if q < 24575392 then (q == 24514837) else (q == 24575392)))) else (if q < 24594736 then (if q < 24585131 then (q == 24582521) else (q == 24585131)) else (if q < 24623219 then (q == 24594736) else (if q < 24626121 then (q == 24623219) else (q == 24626121)))))) else (if q < 24939629 then (if q < 24793317 then (if q < 24742399 then (if q < 24737764 then (q == 24687035) else (q == 24737764)) else (if q < 24745301 then (q == 24742399) else (if q < 24755229 then (q == 24745301) else (q == 24755229)))) else (if q < 24904960 then (if q < 24827551 then (q == 24793317) else (q == 24827551)) else (if q < 24912497 then (q == 24904960) else (if q < 24921109 then (q == 24912497) else (q == 24921109))))) else (if q < 25072930 then (if q < 25030265 then (if q < 25017472 then (q == 24939629) else (q == 25017472)) else (if q < 25038819 then (q == 25030265) else (if q < 25058748 then (q == 25038819) else (q == 25058748)))) else (if q < 25152829 then (if q < 25075540 then (q == 25072930) else (q == 25075540)) else (if q < 25155637 then (q == 25152829) else (if q < 25173226 then (q == 25155637) else (q == 25173226)))))))) else (if q < 26078673 then (if q < 25717810 then (if q < 25373656 then (if q < 25245638 then (if q < 25196769 then (if q < 25177928 then (q == 25177350) else (q == 25177928)) else (if q < 25238101 then (q == 25196769) else (q == 25238101))) else (if q < 25267280 then (if q < 25264339 then (q == 25245638) else (q == 25264339)) else (if q < 25292508 then (q == 25267280) else (if q < 25322927 then (q == 25292508) else (q == 25322927))))) else (if q < 25588358 then (if q < 25438079 then (if q < 25374580 then (q == 25373656) else (q == 25374580)) else (if q < 25507881 then (q == 25438079) else (if q < 25587780 then (q == 25507881) else (q == 25587780)))) else (if q < 25597811 then (if q < 25596912 then (q == 25588358) else (q == 25596912)) else (if q < 25638509 then (q == 25597811) else (if q < 25705614 then (q == 25638509) else (q == 25705614)))))) else (if q < 25903172 then (if q < 25805705 then (if q < 25765007 then (if q < 25757689 then (q == 25717810) else (q == 25757689)) else (if q < 25767617 then (q == 25765007) else (if q < 25786354 then (q == 25767617) else (q == 25786354)))) else (if q < 25822432 then (if q < 25806283 then (q == 25805705) else (q == 25806283)) else (if q < 25829453 then (q == 25822432) else (if q < 25854052 then (q == 25829453) else (q == 25854052))))) else (if q < 25962754 then (if q < 25946271 then (if q < 25924885 then (q == 25903172) else (q == 25924885)) else (if q < 25957153 then (q == 25946271) else (if q < 25961855 then (q == 25957153) else (q == 25961855)))) else (if q < 26040043 then (if q < 26039144 then (q == 25962754) else (q == 26039144)) else (if q < 26042653 then (q == 26040043) else (if q < 26071136 then (q == 26042653) else (q == 26071136))))))) else (if q < 26708747 then (if q < 26360414 then (if q < 26255416 then (if q < 26185614 then (if q < 26122115 then (q == 26078673) else (q == 26122115)) else (if q < 26190316 then (q == 26185614) else (if q < 26241234 then (q == 26190316) else (q == 26241234)))) else (if q < 26275903 then (if q < 26258026 then (q == 26255416) else (q == 26258026)) else (if q < 26335315 then (q == 26275903) else (if q < 26344447 then (q == 26335315) else (q == 26344447))))) else (if q < 26515246 then (if q < 26386044 then (if q < 26372285 then (q == 26360414) else (q == 26372285)) else (if q < 26387546 then (q == 26386044) else (if q < 26465345 then (q == 26387546) else (q == 26465345)))) else (if q < 26590210 then (if q < 26520847 then (q == 26515246) else (q == 26520847)) else (if q < 26600746 then (q == 26590210) else (if q < 26601587 then (q == 26600746) else (q == 26601587)))))) else (if q < 26988769 then (if q < 26779398 then (if q < 26727588 then (if q < 26709390 then (q == 26708747) else (q == 26709390)) else (if q < 26730198 then (q == 26727588) else (if q < 26770844 then (q == 26730198) else (q == 26770844)))) else (if q < 26821573 then (if q < 26818671 then (q == 26779398) else (q == 26818671)) else (if q < 26826208 then (q == 26821573) else (if q < 26888100 then (q == 26826208) else (q == 26888100))))) else (if q < 27122628 then (if q < 27023438 then (if q < 27004918 then (q == 26988769) else (q == 27004918)) else (if q < 27054434 then (q == 27023438) else (if q < 27119820 then (q == 27054434) else (q == 27119820)))) else (if q < 27194950 then (if q < 27144341 then (q == 27122628) else (q == 27144341)) else (if q < 27221630 then (q == 27194950) else (if q < 27234271 then (q == 27221630) else (q == 27234271))))))))) else (if q < 29055442 then (if q < 28056838 then (if q < 27703333 then (if q < 27458892 then (if q < 27351089 then (if q < 27272359 then (if q < 27261159 then (q == 27253622) else (q == 27261159)) else (if q < 27288291 then (q == 27272359) else (q == 27288291))) else (if q < 27405070 then (if q < 27372802 then (q == 27351089) else (q == 27372802)) else (if q < 27456282 then (q == 27405070) else (if q < 27458389 then (q == 27456282) else (q == 27458389))))) else (if q < 27570032 then (if q < 27487061 then (if q < 27477733 then (q == 27458892) else (q == 27477733)) else (if q < 27526933 then (q == 27487061) else (if q < 27554771 then (q == 27526933) else (q == 27554771)))) else (if q < 27627577 then (if q < 27605500 then (q == 27570032) else (q == 27605500)) else (if q < 27680721 then (q == 27627577) else (if q < 27697732 then (q == 27680721) else (q == 27697732)))))) else (if q < 27870163 then (if q < 27789423 then (if q < 27724680 then (if q < 27721135 then (q == 27703333) else (q == 27721135)) else (if q < 27772696 then (q == 27724680) else (if q < 27783232 then (q == 27772696) else (q == 27783232)))) else (if q < 27801969 then (if q < 27792364 then (q == 27789423) else (q == 27792364)) else (if q < 27833961 then (q == 27801969) else (if q < 27841498 then (q == 27833961) else (q == 27841498))))) else (if q < 28001157 then (if q < 27891876 then (if q < 27891233 then (q == 27870163) else (q == 27891233)) else (if q < 27913262 then (q == 27891876) else (if q < 27963163 then (q == 27913262) else (q == 27963163)))) else (if q < 28035826 then (if q < 28008694 then (q == 28001157) else (q == 28008694)) else (if q < 28038127 then (q == 28035826) else (if q < 28045664 then (q == 28038127) else (q == 28045664))))))) else (if q < 28641378 then (if q < 28274125 then (if q < 28152605 then (if q < 28132406 then (if q < 28122953 then (q == 28056838) else (q == 28122953)) else (if q < 28135016 then (q == 28132406) else (q == 28135016))) else (if q < 28175505 then (if q < 28157307 then (q == 28152605) else (q == 28157307)) else (if q < 28205924 then (q == 28175505) else (if q < 28234596 then (q == 28205924) else (q == 28234596))))) else (if q < 28470777 then (if q < 28353035 then (if q < 28302306 then (q == 28274125) else (q == 28302306)) else (if q < 28428256 then (q == 28353035) else (if q < 28468670 then (q == 28428256) else (q == 28468670)))) else (if q < 28471572 then (if q < 28471355 then (q == 28470777) else (q == 28471355)) else (if q < 28567737 then (q == 28471572) else (if q < 28638768 then (q == 28567737) else (q == 28638768)))))) else (if q < 28810063 then (if q < 28720276 then (if q < 28669547 then (if q < 28642867 then (q == 28641378) else (q == 28642867)) else (if q < 28693109 then (q == 28669547) else (if q < 28710698 then (q == 28693109) else (q == 28710698)))) else (if q < 28785662 then (if q < 28727813 then (q == 28720276) else (q == 28727813)) else (if q < 28793199 then (q == 28785662) else (if q < 28801811 then (q == 28793199) else (q == 28801811))))) else (if q < 28922141 then (if q < 28882551 then (if q < 28863207 then (q == 28810063) else (q == 28863207)) else (if q < 28903621 then (q == 28882551) else (if q < 28904199 then (q == 28903621) else (q == 28904199)))) else (if q < 28925650 then (if q < 28923040 then (q == 28922141) else (q == 28923040)) else (if q < 28971909 then (q == 28925650) else (if q < 28974850 then (q == 28971909) else (q == 28974850)))))))) else (if q < 29937431 then (if q < 29475348 then (if q < 29255282 then (if q < 29145649 then (if q < 29135341 then (if q < 29058052 then (q == 29055442) else (q == 29058052)) else (if q < 29138243 then (q == 29135341) else (q == 29138243))) else (if q < 29220613 then (if q < 29218312 then (q == 29145649) else (q == 29218312)) else (if q < 29228150 then (q == 29220613) else (if q < 29249886 then (q == 29228150) else (q == 29249886))))) else (if q < 29390402 then (if q < 29318080 then (if q < 29305439 then (q == 29255282) else (q == 29305439)) else (if q < 29339793 then (q == 29318080) else (if q < 29356168 then (q == 29339793) else (q == 29356168)))) else (if q < 29440644 then (if q < 29417082 then (q == 29390402) else (q == 29417082)) else (if q < 29456611 then (q == 29440644) else (if q < 29467811 then (q == 29456611) else (q == 29467811)))))) else (if q < 29750223 then (if q < 29610742 then (if q < 29483960 then (if q < 29483743 then (q == 29475348) else (q == 29483743)) else (if q < 29570870 then (q == 29483960) else (if q < 29580323 then (q == 29570870) else (q == 29580323)))) else (if q < 29653841 then (if q < 29651156 then (q == 29610742) else (q == 29651156)) else (if q < 29688126 then (q == 29653841) else (if q < 29740201 then (q == 29688126) else (q == 29740201))))) else (if q < 29875595 then (if q < 29804944 then (if q < 29800952 then (q == 29750223) else (q == 29800952)) else (if q < 29805587 then (q == 29804944) else (if q < 29808489 then (q == 29805587) else (q == 29808489)))) else (if q < 29885778 then (if q < 29876173 then (q == 29875595) else (q == 29876173)) else (if q < 29893184 then (q == 29885778) else (if q < 29916587 then (q == 29893184) else (q == 29916587))))))) else (if q < 30437768 then (if q < 30240538 then (if q < 30070732 then (if q < 29975685 then (if q < 29968148 then (q == 29937431) else (q == 29968148)) else (if q < 29984297 then (q == 29975685) else (if q < 30002817 then (q == 29984297) else (q == 30002817)))) else (if q < 30104627 then (if q < 30086685 then (q == 30070732) else (q == 30086685)) else (if q < 30150631 then (q == 30104627) else (if q < 30237928 then (q == 30150631) else (q == 30237928))))) else (if q < 30327858 then (if q < 30317827 then (if q < 30241116 then (q == 30240538) else (q == 30241116)) else (if q < 30318405 then (q == 30317827) else (if q < 30326959 then (q == 30318405) else (q == 30326959)))) else (if q < 30368556 then (if q < 30330468 then (q == 30327858) else (q == 30330468)) else (if q < 30370058 then (q == 30368556) else (if q < 30435661 then (q == 30370058) else (q == 30435661)))))) else (if q < 30804085 then (if q < 30623130 then (if q < 30503359 then (if q < 30487736 then (q == 30437768) else (q == 30487736)) else (if q < 30552479 then (q == 30503359) else (if q < 30583258 then (q == 30552479) else (q == 30583258)))) else (if q < 30666229 then (if q < 30660100 then (q == 30623130) else (q == 30660100)) else (if q < 30684966 then (q == 30666229) else (if q < 30753356 then (q == 30684966) else (q == 30753356))))) else (if q < 30898166 then (if q < 30820877 then (if q < 30818267 then (q == 30804085) else (q == 30818267)) else (if q < 30870612 then (q == 30820877) else (if q < 30888561 then (q == 30870612) else (q == 30888561)))) else (if q < 30987430 then (if q < 30923265 then (q == 30898166) else (q == 30923265)) else (if q < 30988073 then (q == 30987430) else (if q < 31005950 then (q == 30988073) else (q == 31005950))))))))))) else (if q < 41926118 then (if q < 35621510 then (if q < 33297784 then (if q < 32188436 then (if q < 31618147 then (if q < 31342249 then (if q < 31185303 then (if q < 31102332 then (if q < 31099073 then (q == 31058659) else (q == 31099073)) else (if q < 31117593 then (q == 31102332) else (q == 31117593))) else (if q < 31253504 then (if q < 31250894 then (q == 31185303) else (q == 31250894)) else (if q < 31330793 then (q == 31253504) else (if q < 31333695 then (q == 31330793) else (q == 31333695))))) else (if q < 31500891 then (if q < 31423602 then (if q < 31407635 then (q == 31342249) else (q == 31407635)) else (if q < 31450734 then (q == 31423602) else (if q < 31450951 then (q == 31450734) else (q == 31450951)))) else (if q < 31551620 then (if q < 31509445 then (q == 31500891) else (q == 31509445)) else (if q < 31552544 then (q == 31551620) else (if q < 31567769 then (q == 31552544) else (q == 31567769)))))) else (if q < 31842586 then (if q < 31771935 then (if q < 31707192 then (if q < 31685845 then (q == 31618147) else (q == 31685845)) else (if q < 31734965 then (q == 31707192) else (if q < 31765744 then (q == 31734965) else (q == 31765744)))) else (if q < 31784481 then (if q < 31774876 then (q == 31771935) else (q == 31774876)) else (if q < 31816473 then (q == 31784481) else (if q < 31824010 then (q == 31816473) else (q == 31824010))))) else (if q < 32021240 then (if q < 31935653 then (if q < 31883578 then (q == 31842586) else (q == 31883578)) else (if q < 32000396 then (q == 31935653) else (if q < 32018338 then (q == 32000396) else (q == 32018338)))) else (if q < 32089784 then (if q < 32071047 then (q == 32021240) else (q == 32071047)) else (if q < 32117622 then (q == 32089784) else (if q < 32132883 then (q == 32117622) else (q == 32132883))))))) else (if q < 32571545 then (if q < 32433380 then (if q < 32284818 then (if q < 32265285 then (if q < 32260583 then (q == 32188436) else (q == 32260583)) else (if q < 32266184 then (q == 32265285) else (q == 32266184))) else (if q < 32335547 then (if q < 32300079 then (q == 32284818) else (q == 32300079)) else (if q < 32346083 then (q == 32335547) else (if q < 32410768 then (q == 32346083) else (q == 32410768))))) else (if q < 32513279 then (if q < 32453867 then (if q < 32435990 then (q == 32433380) else (q == 32435990)) else (if q < 32454084 then (q == 32453867) else (if q < 32454727 then (q == 32454084) else (q == 32454727)))) else (if q < 32522411 then (if q < 32519470 then (q == 32513279) else (q == 32519470)) else (if q < 32550249 then (q == 32522411) else (if q < 32564008 then (q == 32550249) else (q == 32564008)))))) else (if q < 32957362 then (if q < 32784323 then (if q < 32633220 then (if q < 32590121 then (q == 32571545) else (q == 32590121)) else (if q < 32693210 then (q == 32633220) else (if q < 32768775 then (q == 32693210) else (q == 32768775)))) else (if q < 32865157 then (if q < 32855552 then (q == 32784323) else (q == 32855552)) else (if q < 32893640 then (q == 32865157) else (if q < 32954421 then (q == 32893640) else (q == 32954421))))) else (if q < 33200824 then (if q < 33033628 then (if q < 33012820 then (q == 32957362) else (q == 33012820)) else (if q < 33066064 then (q == 33033628) else (if q < 33182882 then (q == 33066064) else (q == 33182882)))) else (if q < 33201619 then (if q < 33201402 then (q == 33200824) else (q == 33201402)) else (if q < 33204229 then (q == 33201619) else (if q < 33232398 then (q == 33204229) else (q == 33232398)))))))) else (if q < 34383888 then (if q < 33791001 then (if q < 33537701 then (if q < 33447771 then (if q < 33423156 then (if q < 33372914 then (q == 33297784) else (q == 33372914)) else (if q < 33426058 then (q == 33423156) else (q == 33426058))) else (if q < 33466472 then (if q < 33466255 then (q == 33447771) else (q == 33466255)) else (if q < 33531858 then (q == 33466472) else (if q < 33534760 then (q == 33531858) else (q == 33534760))))) else (if q < 33708500 then (if q < 33636353 then (if q < 33593254 then (q == 33537701) else (q == 33593254)) else (if q < 33701956 then (q == 33636353) else (if q < 33704897 then (q == 33701956) else (q == 33704897)))) else (if q < 33762322 then (if q < 33732735 then (q == 33708500) else (q == 33732735)) else (if q < 33781163 then (q == 33762322) else (if q < 33783464 then (q == 33781163) else (q == 33783464)))))) else (if q < 34038038 then (if q < 33966809 then (if q < 33868290 then (if q < 33858685 then (q == 33791001) else (q == 33858685)) else (if q < 33875696 then (q == 33868290) else (if q < 33902644 then (q == 33875696) else (q == 33902644)))) else (if q < 33979933 then (if q < 33967387 then (q == 33966809) else (q == 33967387)) else (if q < 33985329 then (q == 33979933) else (if q < 34019462 then (q == 33985329) else (q == 34019462))))) else (if q < 34214007 then (if q < 34173593 then (if q < 34076126 then (q == 34038038) else (q == 34076126)) else (if q < 34195306 then (q == 34173593) else (if q < 34213790 then (q == 34195306) else (q == 34213790)))) else (if q < 34313074 then (if q < 34216692 then (q == 34214007) else (q == 34216692)) else (if q < 34341557 then (q == 34313074) else (if q < 34349094 then (q == 34341557) else (q == 34349094))))))) else (if q < 34979775 then (if q < 34606220 then (if q < 34480270 then (if q < 34456035 then (if q < 34438446 then (q == 34383888) else (q == 34438446)) else (if q < 34460737 then (q == 34456035) else (q == 34460737))) else (if q < 34538536 then (if q < 34530999 then (q == 34480270) else (q == 34530999)) else (if q < 34547148 then (q == 34538536) else (if q < 34605642 then (q == 34547148) else (q == 34605642))))) else (if q < 34800779 then (if q < 34649536 then (if q < 34648741 then (q == 34606220) else (q == 34648741)) else (if q < 34667478 then (q == 34649536) else (if q < 34714344 then (q == 34667478) else (q == 34714344)))) else (if q < 34871073 then (if q < 34803389 then (q == 34800779) else (q == 34803389)) else (if q < 34880678 then (q == 34871073) else (if q < 34944808 then (q == 34880678) else (q == 34944808)))))) else (if q < 35361482 then (if q < 35149873 then (if q < 35041171 then (if q < 35000619 then (q == 34979775) else (q == 35000619)) else (if q < 35089092 then (q == 35041171) else (if q < 35096629 then (q == 35089092) else (q == 35096629)))) else (if q < 35185981 then (if q < 35167815 then (q == 35149873) else (q == 35167815)) else (if q < 35229080 then (q == 35185981) else (if q < 35316207 then (q == 35229080) else (q == 35316207))))) else (if q < 35524043 then (if q < 35396276 then (if q < 35390147 then (q == 35361482) else (q == 35390147)) else (if q < 35433246 then (q == 35396276) else (if q < 35433463 then (q == 35433246) else (q == 35433463)))) else (if q < 35550281 then (if q < 35531580 then (q == 35524043) else (q == 35531580)) else (if q < 35550924 then (q == 35550281) else (if q < 35618608 then (q == 35550924) else (q == 35618608))))))))) else (if q < 38768085 then (if q < 37152972 then (if q < 36297816 then (if q < 36063742 then (if q < 35748154 then (if q < 35661924 then (if q < 35643223 then (q == 35621510) else (q == 35643223)) else (if q < 35729313 then (q == 35661924) else (q == 35729313))) else (if q < 35986453 then (if q < 35788706 then (q == 35748154) else (q == 35788706)) else (if q < 35991556 then (q == 35986453) else (if q < 36053559 then (q == 35991556) else (q == 36053559))))) else (if q < 36180781 then (if q < 36109017 then (if q < 36072296 then (q == 36063742) else (q == 36072296)) else (if q < 36115395 then (q == 36109017) else (if q < 36162261 then (q == 36115395) else (q == 36162261)))) else (if q < 36248696 then (if q < 36180998 then (q == 36180781) else (q == 36180998)) else (if q < 36271578 then (q == 36248696) else (if q < 36279115 then (q == 36271578) else (q == 36279115)))))) else (if q < 36751287 then (if q < 36572633 then (if q < 36405437 then (if q < 36328595 then (q == 36297816) else (q == 36328595)) else (if q < 36543968 then (q == 36405437) else (if q < 36544546 then (q == 36543968) else (q == 36544546)))) else (if q < 36633898 then (if q < 36615732 then (q == 36572633) else (q == 36615732)) else (if q < 36739091 then (q == 36633898) else (if q < 36741701 then (q == 36739091) else (q == 36741701))))) else (if q < 36911799 then (if q < 36838064 then (if q < 36801094 then (q == 36751287) else (q == 36801094)) else (if q < 36847669 then (q == 36838064) else (if q < 36862930 then (q == 36847669) else (q == 36862930)))) else (if q < 36996231 then (if q < 36995332 then (q == 36911799) else (q == 36995332)) else (if q < 36998841 then (q == 36996231) else (if q < 37076130 then (q == 36998841) else (q == 37076130))))))) else (if q < 38020550 then (if q < 37556934 then (if q < 37328473 then (if q < 37196071 then (if q < 37174042 then (q == 37152972) else (q == 37174042)) else (if q < 37291503 then (q == 37196071) else (q == 37291503))) else (if q < 37405762 then (if q < 37363267 then (q == 37328473) else (q == 37363267)) else (if q < 37517272 then (q == 37405762) else (if q < 37520213 then (q == 37517272) else (q == 37520213))))) else (if q < 37745733 then (if q < 37628915 then (if q < 37585599 then (q == 37556934) else (q == 37585599)) else (if q < 37727032 then (q == 37628915) else (if q < 37744834 then (q == 37727032) else (q == 37744834)))) else (if q < 37921577 then (if q < 37763675 then (q == 37745733) else (q == 37763675)) else (if q < 37924187 then (q == 37921577) else (if q < 38010622 then (q == 37924187) else (q == 38010622)))))) else (if q < 38438547 then (if q < 38187008 then (if q < 38076008 then (if q < 38075365 then (q == 38020550) else (q == 38075365)) else (if q < 38156105 then (q == 38076008) else (if q < 38177818 then (q == 38156105) else (q == 38177818)))) else (if q < 38264807 then (if q < 38199204 then (q == 38187008) else (q == 38199204)) else (if q < 38267748 then (q == 38264807) else (if q < 38295586 then (q == 38267748) else (q == 38295586))))) else (if q < 38588248 then (if q < 38492369 then (if q < 38443249 then (q == 38438547) else (q == 38443249)) else (if q < 38510959 then (q == 38492369) else (if q < 38529660 then (q == 38510959) else (q == 38529660)))) else (if q < 38638977 then (if q < 38600889 then (q == 38588248) else (q == 38600889)) else (if q < 38739420 then (q == 38638977) else (if q < 38758157 then (q == 38739420) else (q == 38758157)))))))) else (if q < 40270817 then (if q < 39601214 then (if q < 39087753 then (if q < 38927320 then (if q < 38825510 then (if q < 38822900 then (q == 38768085) else (q == 38822900)) else (if q < 38853679 then (q == 38825510) else (q == 38853679))) else (if q < 39043121 then (if q < 38946739 then (q == 38927320) else (q == 38946739)) else (if q < 39071604 then (q == 39043121) else (if q < 39079141 then (q == 39071604) else (q == 39079141))))) else (if q < 39258494 then (if q < 39190784 then (if q < 39168493 then (q == 39087753) else (q == 39168493)) else (if q < 39211592 then (q == 39190784) else (if q < 39257851 then (q == 39211592) else (q == 39257851)))) else (if q < 39369494 then (if q < 39277195 then (q == 39258494) else (q == 39277195)) else (if q < 39507659 then (q == 39369494) else (if q < 39523925 then (q == 39507659) else (q == 39523925)))))) else (if q < 40005386 then (if q < 39712724 then (if q < 39625735 then (if q < 39604022 then (q == 39601214) else (q == 39604022)) else (if q < 39674855 then (q == 39625735) else (if q < 39711825 then (q == 39674855) else (q == 39711825)))) else (if q < 39835288 then (if q < 39730666 then (q == 39712724) else (q == 39730666)) else (if q < 39940286 then (q == 39835288) else (if q < 39959127 then (q == 39940286) else (q == 39959127))))) else (if q < 40094431 then (if q < 40036165 then (if q < 40007996 then (q == 40005386) else (q == 40007996)) else (if q < 40086894 then (q == 40036165) else (if q < 40091529 then (q == 40086894) else (q == 40091529)))) else (if q < 40254090 then (if q < 40206074 then (q == 40094431) else (q == 40206074)) else (if q < 40261627 then (q == 40254090) else (if q < 40270239 then (q == 40261627) else (q == 40270239))))))) else (if q < 41178583 then (if q < 40725112 then (if q < 40527058 then (if q < 40351557 then (if q < 40288759 then (q == 40270817) else (q == 40288759)) else (if q < 40373270 then (q == 40351557) else (if q < 40459360 then (q == 40373270) else (q == 40459360)))) else (if q < 40706411 then (if q < 40616410 then (q == 40527058) else (q == 40616410)) else (if q < 40721603 then (q == 40706411) else (if q < 40724213 then (q == 40721603) else (q == 40724213))))) else (if q < 41017774 then (if q < 40834429 then (if q < 40783700 then (q == 40725112) else (q == 40783700)) else (if q < 40841966 then (q == 40834429) else (if q < 40894311 then (q == 40841966) else (q == 40894311)))) else (if q < 41106819 then (if q < 41054744 then (q == 41017774) else (q == 41054744)) else (if q < 41122772 then (q == 41106819) else (if q < 41135484 then (q == 41122772) else (q == 41135484)))))) else (if q < 41641846 then (if q < 41453303 then (if q < 41274593 then (if q < 41274015 then (q == 41178583) else (q == 41274015)) else (if q < 41283205 then (q == 41274593) else (if q < 41363945 then (q == 41283205) else (q == 41363945)))) else (if q < 41471748 then (if q < 41471245 then (q == 41453303) else (q == 41471245)) else (if q < 41474650 then (q == 41471748) else (if q < 41539446 then (q == 41474650) else (q == 41539446))))) else (if q < 41802279 then (if q < 41709544 then (if q < 41693577 then (q == 41641846) else (q == 41693577)) else (if q < 41736676 then (q == 41709544) else (if q < 41736893 then (q == 41736676) else (q == 41736893)))) else (if q < 41904089 then (if q < 41854354 then (q == 41802279) else (q == 41854354)) else (if q < 41906699 then (q == 41904089) else (if q < 41907277 then (q == 41906699) else (q == 41907277)))))))))) else (if q < 51758589 then (if q < 46016154 then (if q < 43821345 then (if q < 42919162 then (if q < 42484428 then (if q < 42286981 then (if q < 42169520 then (if q < 42058520 then (q == 41926118) else (q == 42058520)) else (if q < 42237230 then (q == 42169520) else (q == 42237230))) else (if q < 42457079 then (if q < 42289883 then (q == 42286981) else (q == 42289883)) else (if q < 42465691 then (q == 42457079) else (if q < 42484211 then (q == 42465691) else (q == 42484211))))) else (if q < 42740669 then (if q < 42583401 then (if q < 42487038 then (q == 42484428) else (q == 42487038)) else (if q < 42654234 then (q == 42583401) else (if q < 42721932 then (q == 42654234) else (q == 42721932)))) else (if q < 42808022 then (if q < 42805412 then (q == 42740669) else (q == 42805412)) else (if q < 42876063 then (q == 42808022) else (if q < 42917055 then (q == 42876063) else (q == 42917055)))))) else (if q < 43330936 then (if q < 43141494 then (if q < 42984765 then (if q < 42919665 then (q == 42919162) else (q == 42919665)) else (if q < 43073810 then (q == 42984765) else (if q < 43089763 then (q == 43073810) else (q == 43089763)))) else (if q < 43241006 then (if q < 43151099 then (q == 43141494) else (q == 43151099)) else (if q < 43250196 then (q == 43241006) else (if q < 43302271 then (q == 43250196) else (q == 43302271))))) else (if q < 43555557 then (if q < 43469467 then (if q < 43352006 then (q == 43330936) else (q == 43352006)) else (if q < 43490171 then (q == 43469467) else (if q < 43506437 then (q == 43490171) else (q == 43506437)))) else (if q < 43666697 then (if q < 43583726 then (q == 43555557) else (q == 43583726)) else (if q < 43817800 then (q == 43666697) else (if q < 43820702 then (q == 43817800) else (q == 43820702))))))) else (if q < 44816941 then (if q < 44253329 then (if q < 43990508 then (if q < 43932345 then (if q < 43889029 then (q == 43821345) else (q == 43889029)) else (if q < 43987898 then (q == 43932345) else (q == 43987898))) else (if q < 44102151 then (if q < 44099541 then (q == 43990508) else (q == 44099541)) else (if q < 44188586 then (q == 44102151) else (if q < 44237706 then (q == 44188586) else (q == 44237706))))) else (if q < 44570847 then (if q < 44323980 then (if q < 44253972 then (q == 44253329) else (q == 44253972)) else (if q < 44432682 then (q == 44323980) else (if q < 44568237 then (q == 44432682) else (q == 44568237)))) else (if q < 44688923 then (if q < 44599016 then (q == 44570847) else (q == 44599016)) else (if q < 44738043 then (q == 44688923) else (if q < 44766212 then (q == 44738043) else (q == 44766212)))))) else (if q < 45346551 then (if q < 45000864 then (if q < 44833090 then (if q < 44824478 then (q == 44816941) else (q == 44824478)) else (if q < 44936121 then (q == 44833090) else (if q < 45000286 then (q == 44936121) else (q == 45000286)))) else (if q < 45071515 then (if q < 45003474 then (q == 45000864) else (q == 45003474)) else (if q < 45265717 then (q == 45071515) else (if q < 45269262 then (q == 45265717) else (q == 45269262))))) else (if q < 45685623 then (if q < 45436458 then (if q < 45435815 then (q == 45346551) else (q == 45435815)) else (if q < 45457162 then (q == 45436458) else (if q < 45580625 then (q == 45457162) else (q == 45580625)))) else (if q < 45836866 then (if q < 45784791 then (q == 45685623) else (q == 45784791)) else (if q < 46013252 then (q == 45836866) else (if q < 46015255 then (q == 46013252) else (q == 46015255)))))))) else (if q < 48553359 then (if q < 47232708 then (if q < 46469550 then (if q < 46204697 then (if q < 46183350 then (if q < 46034096 then (q == 46016154) else (q == 46034096)) else (if q < 46185960 then (q == 46183350) else (q == 46185960))) else (if q < 46448203 then (if q < 46272395 then (q == 46204697) else (q == 46272395)) else (if q < 46466723 then (q == 46448203) else (if q < 46466940 then (q == 46466723) else (q == 46466940))))) else (if q < 47027643 then (if q < 46800081 then (if q < 46762790 then (q == 46469550) else (q == 46762790)) else (if q < 46967277 then (q == 46800081) else (if q < 47019930 then (q == 46967277) else (q == 47019930)))) else (if q < 47195738 then (if q < 47028542 then (q == 47027643) else (q == 47028542)) else (if q < 47197741 then (q == 47195738) else (if q < 47217085 then (q == 47197741) else (q == 47217085)))))) else (if q < 47914857 then (if q < 47649209 then (if q < 47438914 then (if q < 47284783 then (q == 47232708) else (q == 47284783)) else (if q < 47482013 then (q == 47438914) else (if q < 47547616 then (q == 47482013) else (q == 47547616)))) else (if q < 47775178 then (if q < 47652614 then (q == 47649209) else (q == 47652614)) else (if q < 47803857 then (q == 47775178) else (if q < 47871541 then (q == 47803857) else (q == 47871541))))) else (if q < 48210707 then (if q < 47980243 then (if q < 47945276 then (q == 47914857) else (q == 47945276)) else (if q < 48032318 then (q == 47980243) else (if q < 48210129 then (q == 48032318) else (q == 48210129)))) else (if q < 48361950 then (if q < 48229548 then (q == 48210707) else (q == 48229548)) else (if q < 48415194 then (q == 48361950) else (if q < 48550749 then (q == 48415194) else (q == 48550749))))))) else (if q < 49858987 then (if q < 49223095 then (if q < 48994634 then (if q < 48665002 then (if q < 48662392 then (q == 48553359) else (q == 48662392)) else (if q < 48886831 then (q == 48665002) else (if q < 48957664 then (q == 48886831) else (q == 48957664)))) else (if q < 49054027 then (if q < 48995533 then (q == 48994634) else (q == 48995533)) else (if q < 49111452 then (q == 49054027) else (if q < 49162729 then (q == 49111452) else (q == 49162729))))) else (if q < 49544436 then (if q < 49300894 then (if q < 49251774 then (q == 49223095) else (q == 49251774)) else (if q < 49329063 then (q == 49300894) else (if q < 49393193 then (q == 49329063) else (q == 49393193)))) else (if q < 49634366 then (if q < 49563137 then (q == 49544436) else (q == 49563137)) else (if q < 49742169 then (q == 49634366) else (if q < 49809867 then (q == 49742169) else (q == 49809867)))))) else (if q < 50924655 then (if q < 50405581 then (if q < 49999309 then (if q < 49998666 then (q == 49858987) else (q == 49998666)) else (if q < 50177120 then (q == 49999309) else (if q < 50293938 then (q == 50177120) else (q == 50293938)))) else (if q < 50745302 then (if q < 50557402 then (q == 50405581) else (q == 50557402)) else (if q < 50746201 then (q == 50745302) else (if q < 50748811 then (q == 50746201) else (q == 50748811))))) else (if q < 51190086 then (if q < 51011054 then (if q < 50992353 then (q == 50924655) else (q == 50992353)) else (if q < 51041473 then (q == 51011054) else (if q < 51078443 then (q == 51041473) else (q == 51078443)))) else (if q < 51530128 then (if q < 51306904 then (q == 51190086) else (q == 51306904)) else (if q < 51739888 then (q == 51530128) else (if q < 51757690 then (q == 51739888) else (q == 51757690))))))))) else (if q < 58438893 then (if q < 54718624 then (if q < 53270707 then (if q < 52372572 then (if q < 52088221 then (if q < 51825978 then (if q < 51760592 then (q == 51758589) else (q == 51760592)) else (if q < 51927788 then (q == 51825978) else (q == 51927788))) else (if q < 52193219 then (if q < 52090831 then (q == 52088221) else (q == 52090831)) else (if q < 52212060 then (q == 52193219) else (if q < 52260929 then (q == 52212060) else (q == 52260929))))) else (if q < 52940176 then (if q < 52508127 then (if q < 52489390 then (q == 52372572) else (q == 52489390)) else (if q < 52772980 then (q == 52508127) else (if q < 52838366 then (q == 52772980) else (q == 52838366)))) else (if q < 52978045 then (if q < 52940754 then (q == 52940176) else (q == 52940754)) else (if q < 53008464 then (q == 52978045) else (if q < 53205607 then (q == 53008464) else (q == 53205607)))))) else (if q < 53953142 then (if q < 53536138 then (if q < 53273895 then (if q < 53273317 then (q == 53270707) else (q == 53273317)) else (if q < 53375705 then (q == 53273895) else (if q < 53520515 then (q == 53375705) else (q == 53520515)))) else (if q < 53724681 then (if q < 53616878 then (q == 53536138) else (q == 53616878)) else (if q < 53725580 then (q == 53724681) else (if q < 53841499 then (q == 53725580) else (q == 53841499))))) else (if q < 54283673 then (if q < 54020852 then (if q < 53956044 then (q == 53953142) else (q == 53956044)) else (if q < 54107287 then (q == 54020852) else (if q < 54123240 then (q == 54107287) else (q == 54123240)))) else (if q < 54388093 then (if q < 54286283 then (q == 54283673) else (q == 54286283)) else (if q < 54456381 then (q == 54388093) else (if q < 54539914 then (q == 54456381) else (q == 54539914))))))) else (if q < 56355084 then (if q < 55466159 then (if q < 54968432 then (if q < 54856789 then (if q < 54739971 then (q == 54718624) else (q == 54739971)) else (if q < 54907167 then (q == 54856789) else (q == 54907167))) else (if q < 55135628 then (if q < 55023985 then (q == 54968432) else (q == 55023985)) else (if q < 55172598 then (q == 55135628) else (if q < 55289416 then (q == 55172598) else (q == 55289416))))) else (if q < 55722400 then (if q < 55487506 then (if q < 55468769 then (q == 55466159) else (q == 55468769)) else (if q < 55555204 then (q == 55487506) else (if q < 55604324 then (q == 55555204) else (q == 55604324)))) else (if q < 55920133 then (if q < 55808490 then (q == 55722400) else (q == 55808490)) else (if q < 56036951 then (q == 55920133) else (if q < 56302739 then (q == 56036951) else (q == 56302739)))))) else (if q < 57256407 then (if q < 56935423 then (if q < 56490639 then (if q < 56471902 then (q == 56355084) else (q == 56471902)) else (if q < 56820878 then (q == 56490639) else (if q < 56823780 then (q == 56820878) else (q == 56823780)))) else (if q < 57052241 then (if q < 56990976 then (q == 56935423) else (q == 56990976)) else (if q < 57102619 then (q == 57052241) else (if q < 57219437 then (q == 57102619) else (q == 57219437))))) else (if q < 57938556 then (if q < 57571315 then (if q < 57503027 then (q == 57256407) else (q == 57503027)) else (if q < 57833558 then (q == 57571315) else (if q < 57836168 then (q == 57833558) else (q == 57836168)))) else (if q < 58003942 then (if q < 58003364 then (q == 57938556) else (q == 58003364)) else (if q < 58266185 then (q == 58003942) else (if q < 58268795 then (q == 58266185) else (q == 58268795)))))))) else (if q < 64572225 then (if q < 61034753 then (if q < 59451281 then (if q < 59016330 then (if q < 58686091 then (if q < 58583703 then (q == 58438893) else (q == 58583703)) else (if q < 58950944 then (q == 58686091) else (q == 58950944))) else (if q < 59186428 then (if q < 59019232 then (q == 59016330) else (q == 59019232)) else (if q < 59281475 then (q == 59186428) else (if q < 59448671 then (q == 59281475) else (q == 59448671))))) else (if q < 60029010 then (if q < 59586836 then (if q < 59470018 then (q == 59451281) else (q == 59470018)) else (if q < 59698479 then (q == 59586836) else (if q < 60028111 then (q == 59698479) else (q == 60028111)))) else (if q < 60198816 then (if q < 60031620 then (q == 60029010) else (q == 60031620)) else (if q < 60285251 then (q == 60198816) else (if q < 60917935 then (q == 60285251) else (q == 60917935)))))) else (if q < 63001744 then (if q < 61782288 then (if q < 61476028 then (if q < 61210597 then (q == 61034753) else (q == 61210597)) else (if q < 61553827 then (q == 61476028) else (if q < 61665470 then (q == 61553827) else (q == 61665470)))) else (if q < 62223563 then (if q < 62111920 then (q == 61782288) else (q == 62111920)) else (if q < 62566215 then (q == 62223563) else (if q < 62658514 then (q == 62566215) else (q == 62658514))))) else (if q < 63749279 then (if q < 63294406 then (if q < 63124308 then (q == 63001744) else (q == 63124308)) else (if q < 63406049 then (q == 63294406) else (if q < 63559837 then (q == 63406049) else (q == 63559837)))) else (if q < 64014132 then (if q < 64011522 then (q == 63749279) else (q == 64011522)) else (if q < 64306794 then (q == 64014132) else (if q < 64307372 then (q == 64306794) else (q == 64307372))))))) else (if q < 68869645 then (if q < 66502246 then (if q < 65489858 then (if q < 64761667 then (if q < 64742323 then (q == 64572225) else (q == 64742323)) else (if q < 65091299 then (q == 64761667) else (if q < 65319760 then (q == 65091299) else (q == 65319760)))) else (if q < 65773448 then (if q < 65754711 then (q == 65489858) else (q == 65754711)) else (if q < 66206075 then (q == 65773448) else (if q < 66273785 then (q == 66206075) else (q == 66273785))))) else (if q < 67721702 then (if q < 67221365 then (if q < 66539216 then (q == 66502246) else (q == 66539216)) else (if q < 67286751 then (q == 67221365) else (if q < 67388561 then (q == 67286751) else (q == 67388561)))) else (if q < 67968900 then (if q < 67857257 then (q == 67721702) else (q == 67857257)) else (if q < 68289884 then (q == 67968900) else (if q < 68469237 then (q == 68289884) else (q == 68469237)))))) else (if q < 71951412 then (if q < 70317562 then (if q < 69305174 then (if q < 69302272 then (q == 68869645) else (q == 69302272)) else (if q < 69472370 then (q == 69305174) else (if q < 70052709 then (q == 69472370) else (q == 70052709)))) else (if q < 70836636 then (if q < 70484758 then (q == 70317562) else (q == 70484758)) else (if q < 71065097 then (q == 70836636) else (if q < 71269263 then (q == 71065097) else (q == 71269263))))) else (if q < 75047609 then (if q < 72451749 then (if q < 72284553 then (q == 71951412) else (q == 72284553)) else (if q < 73032088 then (q == 72451749) else (if q < 74035221 then (q == 73032088) else (q == 74035221)))) else (if q < 77572693 then (if q < 77014600 then (q == 75047609) else (q == 77014600)) else (if q < 78755179 then (q == 77572693) else (if q < 83318030 then (q == 78755179) else (q == 83318030))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 245652804 17295624 hit4) (upCost.drop 0) 4 84073055 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 16) 2 83318030 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 16) 1 63786077 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 15) 2 83318030 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 16) 2 83318030 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 16) 2 83318030 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 15) 1 64085596 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 14) 2 83318030 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 15) 2 83318030 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 15) 2 83318030 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 14) 1 64577049 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 13) 2 83318030 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 14) 2 83318030 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 14) 2 83318030 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 13) 1 65122385 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 12) 2 83318030 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 13) 2 83318030 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 13) 2 83318030 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 12) 1 65316791 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 11) 2 83318030 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 12) 2 83318030 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 12) 2 83318030 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 11) 1 66390042 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 10) 2 83318030 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 11) 2 83318030 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 11) 2 83318030 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 10) 1 66625978 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 9) 2 83318030 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 10) 2 83318030 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 10) 2 83318030 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 9) 1 67120355 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 8) 2 83318030 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 9) 2 83318030 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 9) 2 83318030 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 8) 1 67379108 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 7) 2 83318030 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 8) 2 83318030 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 8) 2 83318030 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 7) 1 69103609 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 6) 2 83318030 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 7) 2 83318030 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 7) 2 83318030 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 6) 1 71148834 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 5) 2 83318030 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 6) 2 83318030 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 6) 2 83318030 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 5) 1 71908269 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 4) 2 83318030 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 5) 2 83318030 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 5) 2 83318030 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 4) 1 72303355 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 3) 2 83318030 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 4) 2 83318030 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 4) 2 83318030 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 3) 1 73125176 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 2) 2 83318030 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 3) 2 83318030 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 3) 2 83318030 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 2) 1 74439814 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 1) 2 83318030 0 = false := by
  change scan (hit4) (8878216 :: downCost.drop 2) 2 83318030 0 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 2) 2 83318030 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 1) 1 74900622 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 2 83318030 0 = false := by
  change scan (hit4) (8417408 :: downCost.drop 1) 2 83318030 0 = false
  exact scan_reassemble (hit4) 8417408 (downCost.drop 1) 2 83318030 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 245652804 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 245652804 101368679 2 4 17295624 18050649 downCost upCost queries hit4 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H3 := SparseExchangePoints.answer
