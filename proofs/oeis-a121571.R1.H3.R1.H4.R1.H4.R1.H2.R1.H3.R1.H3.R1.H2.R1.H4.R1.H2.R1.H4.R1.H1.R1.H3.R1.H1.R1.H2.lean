import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 254313626+92707857 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 27792808 then (if q < 22748321 then (if q < 20848719 then (if q < 19769585 then (if q < 19401701 then (if q < 19219280 then (if q < 19157444 then (if q < 19087436 then (q == 19086793) else (if q < 19090338 then (q == 19087436) else (q == 19090338))) else (if q < 19167627 then (q == 19157444) else (if q < 19176181 then (q == 19167627) else (q == 19176181)))) else (if q < 19284666 then (if q < 19257534 then (q == 19219280) else (if q < 19266146 then (q == 19257534) else (q == 19266146))) else (if q < 19352581 then (if q < 19284883 then (q == 19284666) else (q == 19284883)) else (if q < 19386476 then (q == 19352581) else (q == 19386476))))) else (if q < 19605867 then (if q < 19522387 then (if q < 19432480 then (q == 19401701) else (if q < 19519777 then (q == 19432480) else (q == 19519777))) else (if q < 19541124 then (q == 19522387) else (if q < 19599676 then (q == 19541124) else (q == 19599676)))) else (if q < 19657942 then (if q < 19608808 then (q == 19605867) else (if q < 19650405 then (q == 19608808) else (q == 19650405))) else (if q < 19717510 then (if q < 19676518 then (q == 19657942) else (q == 19676518)) else (if q < 19719617 then (q == 19717510) else (q == 19719617)))))) else (if q < 20269922 then (if q < 19966815 then (if q < 19904979 then (if q < 19834328 then (q == 19769585) else (if q < 19855172 then (q == 19834328) else (q == 19855172))) else (if q < 19941949 then (q == 19904979) else (if q < 19951554 then (q == 19941949) else (q == 19951554)))) else (if q < 20102726 then (if q < 20099217 then (q == 19966815) else (if q < 20100116 then (q == 20099217) else (q == 20100116))) else (if q < 20180015 then (if q < 20152461 then (q == 20102726) else (q == 20152461)) else (if q < 20269279 then (q == 20180015) else (q == 20269279))))) else (if q < 20618255 then (if q < 20290626 then (if q < 20287799 then (q == 20269922) else (if q < 20288016 then (q == 20287799) else (q == 20288016))) else (if q < 20384181 then (q == 20290626) else (if q < 20467152 then (q == 20384181) else (q == 20467152)))) else (if q < 20689484 then (if q < 20621157 then (q == 20618255) else (if q < 20624098 then (q == 20621157) else (q == 20624098))) else (if q < 20788353 then (if q < 20732800 then (q == 20689484) else (q == 20732800)) else (if q < 20791294 then (q == 20788353) else (q == 20791294))))))) else (if q < 21633545 then (if q < 21300187 then (if q < 21038161 then (if q < 20899996 then (if q < 20849618 then (q == 20848719) else (if q < 20867560 then (q == 20849618) else (q == 20867560))) else (if q < 20989041 then (q == 20899996) else (if q < 21016814 then (q == 20989041) else (q == 21016814)))) else (if q < 21105859 then (if q < 21053784 then (q == 21038161) else (if q < 21066330 then (q == 21053784) else (q == 21066330))) else (if q < 21259990 then (if q < 21124435 then (q == 21105859) else (q == 21124435)) else (if q < 21281703 then (q == 21259990) else (q == 21281703))))) else (if q < 21470285 then (if q < 21368692 then (if q < 21300404 then (q == 21300187) else (if q < 21303089 then (q == 21300404) else (q == 21303089))) else (if q < 21371633 then (q == 21368692) else (if q < 21399471 then (q == 21371633) else (q == 21399471)))) else (if q < 21566667 then (if q < 21542432 then (q == 21470285) else (if q < 21547134 then (q == 21542432) else (q == 21547134))) else (if q < 21617396 then (if q < 21596254 then (q == 21566667) else (q == 21596254)) else (if q < 21624933 then (q == 21617396) else (q == 21624933)))))) else (if q < 22183026 then (if q < 21853394 then (if q < 21736576 then (if q < 21692617 then (q == 21633545) else (if q < 21735933 then (q == 21692617) else (q == 21735933))) else (if q < 21800741 then (q == 21736576) else (if q < 21801319 then (q == 21800741) else (q == 21801319)))) else (if q < 22050624 then (if q < 21871970 then (q == 21853394) else (if q < 22031205 then (q == 21871970) else (q == 22031205))) else (if q < 22147006 then (if q < 22066172 then (q == 22050624) else (q == 22066172)) else (if q < 22175489 then (q == 22147006) else (q == 22175489))))) else (if q < 22482673 then (if q < 22294669 then (if q < 22236270 then (q == 22183026) else (if q < 22272378 then (q == 22236270) else (q == 22272378))) else (if q < 22315477 then (q == 22294669) else (if q < 22381080 then (q == 22315477) else (q == 22381080)))) else (if q < 22637321 then (if q < 22483468 then (q == 22482673) else (if q < 22486078 then (q == 22483468) else (q == 22486078))) else (if q < 22707907 then (if q < 22705005 then (q == 22637321) else (q == 22705005)) else (if q < 22729620 then (q == 22707907) else (q == 22729620)))))))) else (if q < 25010584 then (if q < 23825488 then (if q < 23248658 then (if q < 22875103 then (if q < 22815710 then (if q < 22778740 then (q == 22748321) else (if q < 22813707 then (q == 22778740) else (q == 22813707))) else (if q < 22816609 then (q == 22815710) else (if q < 22834551 then (q == 22816609) else (q == 22834551)))) else (if q < 23063012 then (if q < 22983805 then (q == 22875103) else (if q < 23044171 then (q == 22983805) else (q == 23044171))) else (if q < 23150139 then (if q < 23072850 then (q == 23063012) else (q == 23072850)) else (if q < 23195414 then (q == 23150139) else (q == 23195414))))) else (if q < 23455442 then (if q < 23357975 then (if q < 23267178 then (q == 23248658) else (if q < 23267395 then (q == 23267178) else (q == 23267395))) else (if q < 23365512 then (q == 23357975) else (if q < 23384213 then (q == 23365512) else (q == 23384213)))) else (if q < 23563245 then (if q < 23477155 then (q == 23455442) else (if q < 23495856 then (q == 23477155) else (q == 23495856))) else (if q < 23720295 then (if q < 23630943 then (q == 23563245) else (q == 23630943)) else (if q < 23820385 then (q == 23720295) else (q == 23820385)))))) else (if q < 24377900 then (if q < 23998196 then (if q < 23887491 then (if q < 23828098 then (q == 23825488) else (if q < 23828997 then (q == 23828098) else (q == 23828997))) else (if q < 23949327 then (q == 23887491) else (if q < 23996193 then (q == 23949327) else (q == 23996193)))) else (if q < 24162527 then (if q < 24082628 then (q == 23998196) else (if q < 24085238 then (q == 24082628) else (q == 24085238))) else (if q < 24239369 then (if q < 24226657 then (q == 24162527) else (q == 24226657)) else (if q < 24282468 then (q == 24239369) else (q == 24282468))))) else (if q < 24671996 then (if q < 24467830 then (if q < 24378478 then (q == 24377900) else (if q < 24449664 then (q == 24378478) else (q == 24449664))) else (if q < 24575633 then (q == 24467830) else (if q < 24643331 then (q == 24575633) else (q == 24643331)))) else (if q < 24813429 then (if q < 24715312 then (q == 24671996) else (if q < 24745731 then (q == 24715312) else (q == 24745731))) else (if q < 24832773 then (if q < 24832130 then (q == 24813429) else (q == 24832130)) else (if q < 25007974 then (q == 24832773) else (q == 25007974))))))) else (if q < 26363592 then (if q < 25758119 then (if q < 25354145 then (if q < 25162405 then (if q < 25011162 then (q == 25010584) else (if q < 25030003 then (q == 25011162) else (q == 25030003))) else (if q < 25273405 then (q == 25162405) else (if q < 25351204 then (q == 25273405) else (q == 25351204)))) else (if q < 25560964 then (if q < 25390866 then (q == 25354145) else (if q < 25462847 then (q == 25390866) else (q == 25462847))) else (if q < 25579665 then (if q < 25578766 then (q == 25560964) else (q == 25578766)) else (if q < 25687286 then (q == 25579665) else (q == 25687286))))) else (if q < 26020940 then (if q < 25854482 then (if q < 25825817 then (q == 25758119) else (if q < 25844554 then (q == 25825817) else (q == 25844554))) else (if q < 25909297 then (q == 25854482) else (if q < 25911907 then (q == 25909297) else (q == 25911907)))) else (if q < 26129518 then (if q < 26023550 then (q == 26020940) else (if q < 26033136 then (q == 26023550) else (q == 26033136))) else (if q < 26277181 then (if q < 26193648 then (q == 26129518) else (q == 26193648)) else (if q < 26344891 then (q == 26277181) else (q == 26344891)))))) else (if q < 27091783 then (if q < 26659442 then (if q < 26573352 then (if q < 26434821 then (q == 26363592) else (if q < 26455891 then (q == 26434821) else (q == 26455891))) else (if q < 26594056 then (q == 26573352) else (if q < 26610322 then (q == 26594056) else (q == 26610322)))) else (if q < 26799121 then (if q < 26687611 then (q == 26659442) else (if q < 26761252 then (q == 26687611) else (q == 26761252))) else (if q < 27026683 then (if q < 26921685 then (q == 26799121) else (q == 26921685)) else (if q < 27045524 then (q == 27026683) else (q == 27045524))))) else (if q < 27357214 then (if q < 27206036 then (if q < 27094393 then (q == 27091783) else (if q < 27203426 then (q == 27094393) else (q == 27203426))) else (if q < 27292471 then (q == 27206036) else (if q < 27341591 then (q == 27292471) else (q == 27341591)))) else (if q < 27459667 then (if q < 27357857 then (q == 27357214) else (if q < 27437954 then (q == 27357857) else (q == 27437954))) else (if q < 27546656 then (if q < 27545757 then (q == 27459667) else (q == 27545757)) else (if q < 27774218 then (q == 27546656) else (q == 27774218))))))))) else (if q < 35118715 then (if q < 30753597 then (if q < 29117137 then (if q < 28450342 then (if q < 28040006 then (if q < 27870097 then (if q < 27811509 then (q == 27792808) else (if q < 27841928 then (q == 27811509) else (q == 27841928))) else (if q < 27920826 then (q == 27870097) else (if q < 27928363 then (q == 27920826) else (q == 27928363)))) else (if q < 28107359 then (if q < 28104171 then (q == 28040006) else (if q < 28104749 then (q == 28104171) else (q == 28104749))) else (if q < 28360990 then (if q < 28209169 then (q == 28107359) else (q == 28209169)) else (if q < 28369602 then (q == 28360990) else (q == 28369602))))) else (if q < 28728243 then (if q < 28558145 then (if q < 28539700 then (q == 28450342) else (if q < 28540343 then (q == 28539700) else (q == 28540343))) else (if q < 28559044 then (q == 28558145) else (if q < 28561047 then (q == 28559044) else (q == 28561047)))) else (if q < 28940751 then (if q < 28789508 then (q == 28728243) else (if q < 28888676 then (q == 28789508) else (q == 28888676))) else (if q < 28993674 then (if q < 28956704 then (q == 28940751) else (q == 28956704)) else (if q < 29012515 then (q == 28993674) else (q == 29012515)))))) else (if q < 30003452 then (if q < 29543476 then (if q < 29308582 then (if q < 29287235 then (q == 29117137) else (if q < 29289845 then (q == 29287235) else (q == 29289845))) else (if q < 29373378 then (q == 29308582) else (if q < 29376280 then (q == 29373378) else (q == 29376280)))) else (if q < 29570825 then (if q < 29552088 then (q == 29543476) else (if q < 29570608 then (q == 29552088) else (q == 29570608))) else (if q < 29740631 then (if q < 29573435 then (q == 29570825) else (q == 29573435)) else (if q < 29741209 then (q == 29740631) else (q == 29741209))))) else (if q < 30320970 then (if q < 30123815 then (if q < 30006062 then (q == 30003452) else (if q < 30071162 then (q == 30006062) else (q == 30071162))) else (if q < 30176160 then (q == 30123815) else (if q < 30299623 then (q == 30176160) else (q == 30299623)))) else (if q < 30417333 then (if q < 30336593 then (q == 30320970) else (if q < 30388668 then (q == 30336593) else (q == 30388668))) else (if q < 30641954 then (if q < 30555864 then (q == 30417333) else (q == 30555864)) else (if q < 30753094 then (q == 30641954) else (q == 30753094))))))) else (if q < 32432948 then (if q < 31654634 then (if q < 31084128 then (if q < 30923695 then (if q < 30756499 then (q == 30753597) else (if q < 30907742 then (q == 30756499) else (q == 30907742))) else (if q < 30975426 then (q == 30923695) else (if q < 31018742 then (q == 30975426) else (q == 31018742)))) else (if q < 31188548 then (if q < 31136203 then (q == 31084128) else (if q < 31185938 then (q == 31136203) else (q == 31185938))) else (if q < 31340369 then (if q < 31324103 then (q == 31188548) else (q == 31324103)) else (if q < 31519079 then (q == 31340369) else (q == 31519079))))) else (if q < 32022518 then (if q < 31768887 then (if q < 31657244 then (q == 31654634) else (if q < 31766277 then (q == 31657244) else (q == 31766277))) else (if q < 31824440 then (q == 31768887) else (if q < 31936083 then (q == 31824440) else (q == 31936083)))) else (if q < 32157912 then (if q < 32087261 then (q == 32022518) else (if q < 32089871 then (q == 32087261) else (q == 32089871))) else (if q < 32355659 then (if q < 32266614 then (q == 32157912) else (q == 32266614)) else (if q < 32404779 then (q == 32355659) else (q == 32404779)))))) else (if q < 33850086 then (if q < 33102551 then (if q < 32772020 then (if q < 32522855 then (q == 32432948) else (if q < 32667022 then (q == 32522855) else (q == 32667022))) else (if q < 32837406 then (q == 32772020) else (if q < 33099649 then (q == 32837406) else (q == 33099649)))) else (if q < 33272357 then (if q < 33103194 then (q == 33102551) else (if q < 33269747 then (q == 33103194) else (q == 33269747))) else (if q < 33519555 then (if q < 33291094 then (q == 33272357) else (q == 33291094)) else (if q < 33849187 then (q == 33519555) else (q == 33849187))))) else (if q < 34303482 then (if q < 34106327 then (if q < 33852696 then (q == 33850086) else (if q < 34019892 then (q == 33852696) else (q == 34019892))) else (if q < 34114939 then (q == 34106327) else (if q < 34282135 then (q == 34114939) else (q == 34282135)))) else (if q < 34861575 then (if q < 34634013 then (q == 34303482) else (if q < 34739011 then (q == 34634013) else (q == 34739011))) else (if q < 35031673 then (if q < 34862474 then (q == 34861575) else (q == 34862474)) else (if q < 35066640 then (q == 35031673) else (q == 35066640)))))))) else (if q < 41370070 then (if q < 38127870 then (if q < 36498934 then (if q < 36044061 then (if q < 35486546 then (if q < 35297104 then (q == 35118715) else (if q < 35315945 then (q == 35297104) else (q == 35315945))) else (if q < 35748789 then (q == 35486546) else (if q < 35751399 then (q == 35748789) else (q == 35751399)))) else (if q < 36249126 then (if q < 36044639 then (q == 36044061) else (if q < 36081930 then (q == 36044639) else (q == 36081930))) else (if q < 36387291 then (if q < 36309492 then (q == 36249126) else (q == 36309492)) else (if q < 36479590 then (q == 36387291) else (q == 36479590))))) else (if q < 37085706 then (if q < 36829465 then (if q < 36720763 then (q == 36498934) else (if q < 36828566 then (q == 36720763) else (q == 36828566))) else (if q < 36945384 then (q == 36829465) else (if q < 37057027 then (q == 36945384) else (q == 37057027)))) else (if q < 37643799 then (if q < 37227125 then (q == 37085706) else (if q < 37491978 then (q == 37227125) else (q == 37491978))) else (if q < 37835208 then (if q < 37832598 then (q == 37643799) else (q == 37832598)) else (if q < 38011052 then (q == 37835208) else (q == 38011052)))))) else (if q < 39924763 then (if q < 38844986 then (if q < 38393301 then (if q < 38239513 then (q == 38127870) else (if q < 38276483 then (q == 38239513) else (q == 38276483))) else (if q < 38582743 then (q == 38393301) else (if q < 38826285 then (q == 38582743) else (q == 38826285)))) else (if q < 39140836 then (if q < 38912375 then (q == 38844986) else (if q < 39024018 then (q == 38912375) else (q == 39024018))) else (if q < 39575787 then (if q < 39458969 then (q == 39140836) else (q == 39458969)) else (if q < 39594524 then (q == 39575787) else (q == 39594524))))) else (if q < 40606912 then (if q < 40206504 then (if q < 40027151 then (q == 39924763) else (if q < 40094861 then (q == 40027151) else (q == 40094861))) else (if q < 40323322 then (q == 40206504) else (if q < 40360292 then (q == 40323322) else (q == 40360292)))) else (if q < 41042441 then (if q < 40811977 then (q == 40606912) else (if q < 41039539 then (q == 40811977) else (q == 41039539))) else (if q < 41107827 then (if q < 41107249 then (q == 41042441) else (q == 41107249)) else (if q < 41209637 then (q == 41107827) else (q == 41209637))))))) else (if q < 45772488 then (if q < 43006530 then (if q < 42222025 then (if q < 41789976 then (if q < 41372680 then (q == 41370070) else (if q < 41542778 then (q == 41372680) else (q == 41542778))) else (if q < 42054829 then (q == 41789976) else (if q < 42120215 then (q == 42054829) else (q == 42120215)))) else (if q < 42555166 then (if q < 42290313 then (q == 42222025) else (if q < 42552556 then (q == 42290313) else (q == 42552556))) else (if q < 42690721 then (if q < 42573903 then (q == 42555166) else (q == 42573903)) else (if q < 42802364 then (q == 42690721) else (q == 42802364))))) else (if q < 44189016 then (if q < 43389136 then (if q < 43123348 then (q == 43006530) else (if q < 43302701 then (q == 43123348) else (q == 43302701))) else (if q < 44021820 then (q == 43389136) else (if q < 44138638 then (q == 44021820) else (q == 44138638)))) else (if q < 44769355 then (if q < 44305834 then (q == 44189016) else (if q < 44657712 then (q == 44305834) else (q == 44657712))) else (if q < 45090339 then (if q < 44886173 then (q == 44769355) else (q == 44886173)) else (if q < 45670100 then (q == 45090339) else (q == 45670100)))))) else (if q < 50492446 then (if q < 47115407 then (if q < 46272825 then (if q < 46102727 then (q == 45772488) else (if q < 46105629 then (q == 46102727) else (q == 46105629))) else (if q < 46784876 then (q == 46272825) else (if q < 46853164 then (q == 46784876) else (q == 46853164)))) else (if q < 47865552 then (if q < 47118017 then (q == 47115407) else (if q < 47285213 then (q == 47118017) else (q == 47285213))) else (if q < 48868685 then (if q < 48751867 then (q == 47865552) else (q == 48751867)) else (if q < 49309960 then (q == 48868685) else (q == 49309960))))) else (if q < 53588643 then (if q < 51848064 then (if q < 50835676 then (q == 50492446) else (if q < 51393769 then (q == 50835676) else (q == 51393769))) else (if q < 52406157 then (q == 51848064) else (if q < 52576255 then (q == 52406157) else (q == 52576255)))) else (if q < 55555634 then (if q < 54373148 then (q == 53588643) else (if q < 55055297 then (q == 54373148) else (q == 55055297))) else (if q < 58151494 then (if q < 57139106 then (q == 55555634) else (q == 57139106)) else (if q < 60118485 then (q == 58151494) else (q == 60118485))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 254313626 19071070 hit5) (upCost.drop 0) 5 73636787 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 15) 2 60118485 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 15) 1 40586532 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 14) 2 60118485 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 60118485 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 60118485 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 14) 1 40886051 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 13) 2 60118485 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 60118485 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 60118485 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 13) 1 41377504 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 12) 2 60118485 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 60118485 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 60118485 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 12) 1 41922840 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 11) 2 60118485 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 60118485 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 60118485 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 11) 1 42117246 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 10) 2 60118485 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 60118485 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 60118485 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 10) 1 43190497 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 9) 2 60118485 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 60118485 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 60118485 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 9) 1 43426433 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 8) 2 60118485 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 60118485 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 60118485 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 8) 1 43920810 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 7) 2 60118485 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 60118485 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 60118485 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 7) 1 44179563 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 6) 2 60118485 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 60118485 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 60118485 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 6) 1 45904064 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 5) 2 60118485 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 60118485 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 60118485 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 5) 1 47949289 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 4) 2 60118485 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 60118485 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 60118485 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 4) 1 48708724 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 3) 2 60118485 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 2 60118485 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 2 60118485 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 3) 1 49103810 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 2) 2 60118485 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 2 60118485 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 2 60118485 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 2) 1 49925631 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 1) 2 60118485 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 2) 2 60118485 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 2) 2 60118485 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 1) 1 51240269 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 2 60118485 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 1) 2 60118485 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 1) 2 60118485 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 254313626 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 254313626 92707857 2 5 19071070 32589372 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := SparseExchangePoints.answer
