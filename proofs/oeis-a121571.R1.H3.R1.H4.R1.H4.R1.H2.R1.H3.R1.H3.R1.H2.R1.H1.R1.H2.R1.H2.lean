import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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



private def downCost : List ℕ := [0,656109,2538458,4296292,5935227,8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
private def upCost : List ℕ := [2057329,3505246,4252781,8235293,14538723,16505714,17518102,19601911,27541801,31268072,37936445,39341263,42224260,46736382,53114776,58180409,63496485,67183676,72935269,81029235,85264088,94122302,105950351,108419965,121306536,123993936,132282514,138000373,146872428,159268018,165714979,169002032,175705131,196873300,211898142,219693617,235866323,244249890,257205767,284527650,289268889,334452447,350551855,378586923,396149027,414281686,420454805,439367244,472225897,492764328,513935738,521135758,543171188,565869837,581377226,589244881,638077506,680956732,689777063,707666310,735129395,763360027,772943249,832296244,852799549,884243361,927477187,983672343,1030394197,1091062896,1141455514,1180357871,1220227359,1247352158,1302931448,1345798233,1374948134]
private def queries : List ℕ := [293145297,293784923,293951818,296209826,296391046,296967323,297117031,297440133,297852077,298297341,298446465,300821654]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 239061468+61760186 := by decide +kernel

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
private def hit3 (q : ℕ) : Bool := (if q < 15864251 then (if q < 8593171 then (if q < 5869326 then (if q < 4672663 then (if q < 3884256 then (if q < 3522631 then (if q < 3364779 then (if q < 3283265 then (if q < 3240326 then (if q < 3231614 then (q == 3226794) else (q == 3231614)) else (if q < 3255459 then (q == 3240326) else (if q < 3255901 then (q == 3255459) else (q == 3255901)))) else (if q < 3298558 then (if q < 3287490 then (q == 3283265) else (q == 3287490)) else (if q < 3326962 then (q == 3298558) else (if q < 3343229 then (q == 3326962) else (q == 3343229))))) else (if q < 3411604 then (if q < 3375918 then (if q < 3373358 then (q == 3364779) else (q == 3373358)) else (if q < 3404583 then (q == 3375918) else (if q < 3411446 then (q == 3404583) else (q == 3411446)))) else (if q < 3444423 then (if q < 3434871 then (q == 3411604) else (if q < 3437481 then (q == 3434871) else (q == 3437481))) else (if q < 3447682 then (q == 3444423) else (if q < 3493857 then (q == 3447682) else (q == 3493857)))))) else (if q < 3680334 then (if q < 3627419 then (if q < 3530626 then (if q < 3523066 then (q == 3522631) else (q == 3523066)) else (if q < 3561154 then (q == 3530626) else (if q < 3611318 then (q == 3561154) else (q == 3611318)))) else (if q < 3659310 then (if q < 3641653 then (q == 3627419) else (q == 3641653)) else (if q < 3666331 then (q == 3659310) else (if q < 3667845 then (q == 3666331) else (q == 3667845))))) else (if q < 3846168 then (if q < 3768012 then (if q < 3703851 then (q == 3680334) else (q == 3703851)) else (if q < 3808548 then (q == 3768012) else (if q < 3812781 then (q == 3808548) else (q == 3812781)))) else (if q < 3856868 then (if q < 3853162 then (q == 3846168) else (if q < 3855880 then (q == 3853162) else (q == 3855880))) else (if q < 3863767 then (q == 3856868) else (if q < 3879952 then (q == 3863767) else (q == 3879952))))))) else (if q < 4258112 then (if q < 4078275 then (if q < 4024253 then (if q < 4003436 then (if q < 3941056 then (q == 3884256) else (q == 3941056)) else (if q < 4005992 then (q == 4003436) else (if q < 4013475 then (q == 4005992) else (q == 4013475)))) else (if q < 4046847 then (if q < 4034382 then (q == 4024253) else (q == 4034382)) else (if q < 4074497 then (q == 4046847) else (if q < 4077107 then (q == 4074497) else (q == 4077107))))) else (if q < 4113109 then (if q < 4101542 then (if q < 4090764 then (q == 4078275) else (q == 4090764)) else (if q < 4101866 then (q == 4101542) else (if q < 4109403 then (q == 4101866) else (q == 4109403)))) else (if q < 4244002 then (if q < 4221046 then (q == 4113109) else (if q < 4241392 then (q == 4221046) else (q == 4241392))) else (if q < 4248310 then (q == 4244002) else (if q < 4252714 then (q == 4248310) else (q == 4252714)))))) else (if q < 4407638 then (if q < 4296200 then (if q < 4280128 then (if q < 4262233 then (q == 4258112) else (q == 4262233)) else (if q < 4283086 then (q == 4280128) else (if q < 4290623 then (q == 4283086) else (q == 4290623)))) else (if q < 4374954 then (if q < 4298936 then (q == 4296200) else (if q < 4336577 then (q == 4298936) else (q == 4336577))) else (if q < 4402266 then (q == 4374954) else (if q < 4406845 then (q == 4402266) else (q == 4406845))))) else (if q < 4465831 then (if q < 4415380 then (if q < 4413866 then (q == 4407638) else (q == 4413866)) else (if q < 4429836 then (q == 4415380) else (if q < 4449944 then (q == 4429836) else (q == 4449944)))) else (if q < 4610659 then (if q < 4523539 then (q == 4465831) else (if q < 4574533 then (q == 4523539) else (q == 4574533))) else (if q < 4631476 then (q == 4610659) else (if q < 4663879 then (q == 4631476) else (q == 4663879)))))))) else (if q < 5256465 then (if q < 4882788 then (if q < 4771788 then (if q < 4741464 then (if q < 4731182 then (if q < 4703376 then (q == 4672663) else (q == 4703376)) else (if q < 4738719 then (q == 4731182) else (if q < 4741168 then (q == 4738719) else (q == 4741168)))) else (if q < 4752938 then (if q < 4748521 then (q == 4741464) else (q == 4748521)) else (if q < 4760367 then (q == 4752938) else (if q < 4771145 then (q == 4760367) else (q == 4771145))))) else (if q < 4852500 then (if q < 4825810 then (if q < 4812696 then (q == 4771788) else (q == 4812696)) else (if q < 4830774 then (q == 4825810) else (if q < 4849401 then (q == 4830774) else (q == 4849401)))) else (if q < 4860644 then (if q < 4856938 then (q == 4852500) else (if q < 4859363 then (q == 4856938) else (q == 4859363))) else (if q < 4865550 then (q == 4860644) else (if q < 4866900 then (q == 4865550) else (q == 4866900)))))) else (if q < 5038158 then (if q < 5009071 then (if q < 4892340 then (if q < 4890588 then (q == 4882788) else (q == 4890588)) else (if q < 4908063 then (q == 4892340) else (if q < 4978543 then (q == 4908063) else (q == 4978543)))) else (if q < 5016608 then (if q < 5009768 then (q == 5009071) else (q == 5009768)) else (if q < 5030621 then (q == 5016608) else (if q < 5032237 then (q == 5030621) else (q == 5032237))))) else (if q < 5089570 then (if q < 5046770 then (if q < 5046471 then (q == 5038158) else (q == 5046471)) else (if q < 5059235 then (q == 5046770) else (if q < 5083469 then (q == 5059235) else (q == 5083469)))) else (if q < 5164882 then (if q < 5121791 then (q == 5089570) else (if q < 5128251 then (q == 5121791) else (q == 5128251))) else (if q < 5193785 then (q == 5164882) else (if q < 5213366 then (q == 5193785) else (q == 5213366))))))) else (if q < 5577666 then (if q < 5411414 then (if q < 5332173 then (if q < 5271074 then (if q < 5260698 then (q == 5256465) else (q == 5260698)) else (if q < 5303011 then (q == 5271074) else (if q < 5319021 then (q == 5303011) else (q == 5319021)))) else (if q < 5342909 then (if q < 5339710 then (q == 5332173) else (q == 5339710)) else (if q < 5388973 then (q == 5342909) else (if q < 5410771 then (q == 5388973) else (q == 5410771))))) else (if q < 5500241 then (if q < 5451353 then (if q < 5420198 then (q == 5411414) else (q == 5420198)) else (if q < 5489622 then (q == 5451353) else (if q < 5495413 then (q == 5489622) else (q == 5495413)))) else (if q < 5522414 then (if q < 5518680 then (q == 5500241) else (if q < 5521290 then (q == 5518680) else (q == 5521290))) else (if q < 5538681 then (q == 5522414) else (if q < 5549459 then (q == 5538681) else (q == 5549459)))))) else (if q < 5751865 then (if q < 5623047 then (if q < 5606898 then (if q < 5578309 then (q == 5577666) else (q == 5578309)) else (if q < 5610146 then (q == 5606898) else (if q < 5614435 then (q == 5610146) else (q == 5614435)))) else (if q < 5744117 then (if q < 5670842 then (q == 5623047) else (if q < 5689309 then (q == 5670842) else (q == 5689309))) else (if q < 5751107 then (q == 5744117) else (if q < 5751654 then (q == 5751107) else (q == 5751654))))) else (if q < 5779772 then (if q < 5759270 then (if q < 5756606 then (q == 5751865) else (q == 5756606)) else (if q < 5764143 then (q == 5759270) else (if q < 5772755 then (q == 5764143) else (q == 5772755)))) else (if q < 5854762 then (if q < 5783533 then (q == 5779772) else (if q < 5822871 then (q == 5783533) else (q == 5822871))) else (if q < 5861783 then (q == 5854762) else (if q < 5863297 then (q == 5861783) else (q == 5863297))))))))) else (if q < 7212060 then (if q < 6509362 then (if q < 6273727 then (if q < 6089801 then (if q < 6050546 then (if q < 5933085 then (if q < 5879288 then (q == 5869326) else (q == 5879288)) else (if q < 5940677 then (q == 5933085) else (if q < 6028996 then (q == 5940677) else (q == 6028996)))) else (if q < 6076518 then (if q < 6066556 then (q == 6050546) else (q == 6066556)) else (if q < 6079708 then (q == 6076518) else (if q < 6087245 then (q == 6079708) else (q == 6087245))))) else (if q < 6189381 then (if q < 6158306 then (if q < 6095857 then (q == 6089801) else (q == 6095857)) else (if q < 6160916 then (q == 6158306) else (if q < 6189085 then (q == 6160916) else (q == 6189085)))) else (if q < 6226226 then (if q < 6196918 then (q == 6189381) else (if q < 6219705 then (q == 6196918) else (q == 6219705))) else (if q < 6247119 then (q == 6226226) else (if q < 6247776 then (q == 6247119) else (q == 6247776)))))) else (if q < 6381181 then (if q < 6327811 then (if q < 6304855 then (if q < 6296994 then (q == 6273727) else (q == 6296994)) else (if q < 6308561 then (q == 6304855) else (if q < 6325201 then (q == 6308561) else (q == 6325201)))) else (if q < 6346042 then (if q < 6338505 then (q == 6327811) else (q == 6338505)) else (if q < 6352098 then (q == 6346042) else (if q < 6355980 then (q == 6352098) else (q == 6355980))))) else (if q < 6491652 then (if q < 6423159 then (if q < 6396827 then (q == 6381181) else (q == 6396827)) else (if q < 6457685 then (q == 6423159) else (if q < 6486075 then (q == 6457685) else (q == 6486075)))) else (if q < 6499400 then (if q < 6494388 then (q == 6491652) else (if q < 6499189 then (q == 6494388) else (q == 6499189))) else (if q < 6502010 then (q == 6499400) else (if q < 6507801 then (q == 6502010) else (q == 6507801))))))) else (if q < 6936916 then (if q < 6718991 then (if q < 6637422 then (if q < 6549328 then (if q < 6531068 then (q == 6509362) else (q == 6531068)) else (if q < 6590054 then (q == 6549328) else (if q < 6626823 then (q == 6590054) else (q == 6626823)))) else (if q < 6661283 then (if q < 6659070 then (q == 6637422) else (q == 6659070)) else (if q < 6680620 then (q == 6661283) else (if q < 6683230 then (q == 6680620) else (q == 6683230))))) else (if q < 6824053 then (if q < 6723839 then (if q < 6719929 then (q == 6718991) else (q == 6719929)) else (if q < 6764042 then (q == 6723839) else (if q < 6776531 then (q == 6764042) else (q == 6776531)))) else (if q < 6868115 then (if q < 6832541 then (q == 6824053) else (if q < 6859331 then (q == 6832541) else (q == 6859331))) else (if q < 6905059 then (q == 6868115) else (if q < 6936620 then (q == 6905059) else (q == 6936620)))))) else (if q < 7062352 then (if q < 6973761 then (if q < 6953065 then (if q < 6944453 then (q == 6936916) else (q == 6944453)) else (if q < 6961272 then (q == 6953065) else (if q < 6966597 then (q == 6961272) else (q == 6966597)))) else (if q < 7013761 then (if q < 6982172 then (q == 6973761) else (if q < 6984539 then (q == 6982172) else (q == 6984539))) else (if q < 7026226 then (q == 7013761) else (if q < 7047852 then (q == 7026226) else (q == 7047852))))) else (if q < 7102189 then (if q < 7088782 then (if q < 7086040 then (q == 7062352) else (q == 7086040)) else (if q < 7093577 then (q == 7088782) else (if q < 7099633 then (q == 7093577) else (q == 7099633)))) else (if q < 7166071 then (if q < 7103515 then (q == 7102189) else (if q < 7131873 then (q == 7103515) else (q == 7131873))) else (if q < 7170694 then (q == 7166071) else (if q < 7209306 then (q == 7170694) else (q == 7209306)))))))) else (if q < 7846279 then (if q < 7535162 then (if q < 7358430 then (if q < 7270002 then (if q < 7256897 then (if q < 7227689 then (q == 7212060) else (q == 7227689)) else (if q < 7259507 then (q == 7256897) else (if q < 7265777 then (q == 7259507) else (q == 7265777)))) else (if q < 7317243 then (if q < 7296863 then (q == 7270002) else (q == 7296863)) else (if q < 7337589 then (q == 7317243) else (if q < 7347291 then (q == 7337589) else (q == 7347291))))) else (if q < 7409215 then (if q < 7394116 then (if q < 7384957 then (q == 7358430) else (q == 7384957)) else (if q < 7406536 then (q == 7394116) else (if q < 7406605 then (q == 7406536) else (q == 7406605)))) else (if q < 7498463 then (if q < 7471374 then (q == 7409215) else (if q < 7481336 then (q == 7471374) else (q == 7481336))) else (if q < 7511577 then (q == 7498463) else (if q < 7514473 then (q == 7511577) else (q == 7514473)))))) else (if q < 7726261 then (if q < 7624165 then (if q < 7577137 then (if q < 7555660 then (q == 7535162) else (q == 7555660)) else (if q < 7590038 then (q == 7577137) else (if q < 7606223 then (q == 7590038) else (q == 7606223)))) else (if q < 7695693 then (if q < 7631044 then (q == 7624165) else (if q < 7652594 then (q == 7631044) else (q == 7652594))) else (if q < 7708807 then (q == 7695693) else (if q < 7718098 then (q == 7708807) else (q == 7718098))))) else (if q < 7773118 then (if q < 7732317 then (if q < 7729707 then (q == 7726261) else (q == 7729707)) else (if q < 7739746 then (q == 7732317) else (if q < 7750524 then (q == 7739746) else (q == 7750524)))) else (if q < 7835674 then (if q < 7791060 then (q == 7773118) else (if q < 7795387 then (q == 7791060) else (q == 7795387))) else (if q < 7836317 then (q == 7835674) else (if q < 7839380 then (q == 7836317) else (q == 7839380))))))) else (if q < 8228871 then (if q < 8017537 then (if q < 7956841 then (if q < 7947106 then (if q < 7923568 then (q == 7846279) else (q == 7923568)) else (if q < 7947317 then (q == 7947106) else (if q < 7954146 then (q == 7947317) else (q == 7954146)))) else (if q < 7988504 then (if q < 7978985 then (q == 7956841) else (q == 7978985)) else (if q < 7995987 then (q == 7988504) else (if q < 8016894 then (q == 7995987) else (q == 8016894))))) else (if q < 8128537 then (if q < 8073276 then (if q < 8062848 then (q == 8017537) else (q == 8062848)) else (if q < 8074740 then (q == 8073276) else (if q < 8105965 then (q == 8074740) else (q == 8105965)))) else (if q < 8144261 then (if q < 8134459 then (q == 8128537) else (if q < 8141651 then (q == 8134459) else (q == 8141651))) else (if q < 8154071 then (q == 8144261) else (if q < 8224448 then (q == 8154071) else (q == 8224448)))))) else (if q < 8432456 then (if q < 8378579 then (if q < 8303195 then (if q < 8271970 then (q == 8228871) else (q == 8271970)) else (if q < 8319089 then (q == 8303195) else (if q < 8366090 then (q == 8319089) else (q == 8366090)))) else (if q < 8392370 then (if q < 8389357 then (q == 8378579) else (if q < 8390150 then (q == 8389357) else (q == 8390150))) else (if q < 8396378 then (q == 8392370) else (if q < 8421678 then (q == 8396378) else (q == 8421678))))) else (if q < 8547550 then (if q < 8474792 then (if q < 8464990 then (q == 8432456) else (q == 8464990)) else (if q < 8498059 then (q == 8474792) else (if q < 8541494 then (q == 8498059) else (q == 8541494)))) else (if q < 8585819 then (if q < 8557045 then (q == 8547550) else (if q < 8583209 then (q == 8557045) else (q == 8583209))) else (if q < 8586915 then (q == 8585819) else (if q < 8589525 then (q == 8586915) else (q == 8589525)))))))))) else (if q < 11683112 then (if q < 9923189 then (if q < 9238977 then (if q < 8832874 then (if q < 8736039 then (if q < 8704814 then (if q < 8613988 then (if q < 8593814 then (q == 8593171) else (q == 8593814)) else (if q < 8618611 then (q == 8613988) else (if q < 8701681 then (q == 8618611) else (q == 8701681)))) else (if q < 8721231 then (if q < 8713694 then (q == 8704814) else (q == 8713694)) else (if q < 8728523 then (q == 8721231) else (if q < 8731033 then (q == 8728523) else (q == 8731033))))) else (if q < 8764429 then (if q < 8742879 then (if q < 8738649 then (q == 8736039) else (q == 8738649)) else (if q < 8743522 then (q == 8742879) else (if q < 8744780 then (q == 8743522) else (q == 8744780)))) else (if q < 8795208 then (if q < 8767039 then (q == 8764429) else (if q < 8785506 then (q == 8767039) else (q == 8785506))) else (if q < 8808322 then (q == 8795208) else (if q < 8811354 then (q == 8808322) else (q == 8811354)))))) else (if q < 9066624 then (if q < 8959494 then (if q < 8854522 then (if q < 8848062 then (q == 8832874) else (q == 8848062)) else (if q < 8919291 then (q == 8854522) else (if q < 8920056 then (q == 8919291) else (q == 8920056)))) else (if q < 9028983 then (if q < 8960478 then (q == 8959494) else (q == 8960478)) else (if q < 9029282 then (q == 9028983) else (if q < 9065981 then (q == 9029282) else (q == 9065981))))) else (if q < 9137685 then (if q < 9072082 then (if q < 9069180 then (q == 9066624) else (q == 9069180)) else (if q < 9100511 then (q == 9072082) else (if q < 9113625 then (q == 9100511) else (q == 9113625)))) else (if q < 9177624 then (if q < 9156724 then (q == 9137685) else (if q < 9176297 then (q == 9156724) else (q == 9176297))) else (if q < 9179991 then (q == 9177624) else (if q < 9195878 then (q == 9179991) else (q == 9195878))))))) else (if q < 9521193 then (if q < 9371485 then (if q < 9325421 then (if q < 9253586 then (if q < 9243304 then (q == 9238977) else (q == 9243304)) else (if q < 9284234 then (q == 9253586) else (if q < 9304580 then (q == 9284234) else (q == 9304580)))) else (if q < 9343316 then (if q < 9340706 then (q == 9325421) else (q == 9340706)) else (if q < 9361523 then (q == 9343316) else (if q < 9368149 then (q == 9361523) else (q == 9368149))))) else (if q < 9468766 then (if q < 9404758 then (if q < 9402710 then (q == 9371485) else (q == 9402710)) else (if q < 9461229 then (q == 9404758) else (if q < 9465454 then (q == 9461229) else (q == 9465454)))) else (if q < 9478568 then (if q < 9477378 then (q == 9468766) else (if q < 9477925 then (q == 9477378) else (q == 9477925))) else (if q < 9490414 then (q == 9478568) else (if q < 9493024 then (q == 9490414) else (q == 9493024)))))) else (if q < 9733619 then (if q < 9589568 then (if q < 9542743 then (if q < 9535044 then (q == 9521193) else (q == 9535044)) else (if q < 9553882 then (q == 9542743) else (if q < 9558889 then (q == 9553882) else (q == 9558889)))) else (if q < 9605559 then (if q < 9595597 then (q == 9589568) else (if q < 9601988 then (q == 9595597) else (q == 9601988))) else (if q < 9676788 then (q == 9605559) else (if q < 9708013 then (q == 9676788) else (q == 9708013))))) else (if q < 9813516 then (if q < 9751112 then (if q < 9740911 then (q == 9733619) else (q == 9740911)) else (if q < 9755267 then (q == 9751112) else (if q < 9776817 then (q == 9755267) else (q == 9776817)))) else (if q < 9826496 then (if q < 9816126 then (q == 9813516) else (if q < 9819617 then (q == 9816126) else (q == 9819617))) else (if q < 9837274 then (q == 9826496) else (if q < 9844295 then (q == 9837274) else (q == 9844295)))))))) else (if q < 10752497 then (if q < 10256239 then (if q < 10072956 then (if q < 10031126 then (if q < 9930849 then (if q < 9923832 then (q == 9923189) else (q == 9923832)) else (if q < 9945976 then (q == 9930849) else (if q < 9986512 then (q == 9945976) else (q == 9986512)))) else (if q < 10041731 then (if q < 10034832 then (q == 10031126) else (q == 10034832)) else (if q < 10049068 then (q == 10041731) else (if q < 10072313 then (q == 10049068) else (q == 10072313))))) else (if q < 10183956 then (if q < 10101450 then (if q < 10078369 then (q == 10072956) else (q == 10078369)) else (if q < 10119020 then (q == 10101450) else (if q < 10149598 then (q == 10119020) else (q == 10149598)))) else (if q < 10225460 then (if q < 10191439 then (q == 10183956) else (if q < 10212346 then (q == 10191439) else (q == 10212346))) else (if q < 10228070 then (q == 10225460) else (if q < 10230288 then (q == 10228070) else (q == 10230288)))))) else (if q < 10514541 then (if q < 10380537 then (if q < 10327683 then (if q < 10268728 then (q == 10256239) else (q == 10268728)) else (if q < 10353094 then (q == 10327683) else (if q < 10363693 then (q == 10353094) else (q == 10363693)))) else (if q < 10481154 then (if q < 10476900 then (q == 10380537) else (q == 10476900)) else (if q < 10490313 then (q == 10481154) else (if q < 10502802 then (q == 10490313) else (q == 10502802))))) else (if q < 10591830 then (if q < 10561542 then (if q < 10547432 then (q == 10514541) else (q == 10547432)) else (if q < 10584809 then (q == 10561542) else (if q < 10585602 then (q == 10584809) else (q == 10585602)))) else (if q < 10673334 then (if q < 10643795 then (q == 10591830) else (if q < 10670724 then (q == 10643795) else (q == 10670724))) else (if q < 10678384 then (q == 10673334) else (if q < 10701503 then (q == 10678384) else (q == 10701503))))))) else (if q < 11113838 then (if q < 10935577 then (if q < 10822458 then (if q < 10806565 then (if q < 10788623 then (q == 10752497) else (q == 10788623)) else (if q < 10815053 then (q == 10806565) else (if q < 10819848 then (q == 10815053) else (q == 10819848)))) else (if q < 10850627 then (if q < 10825904 then (q == 10822458) else (q == 10825904)) else (if q < 10916683 then (q == 10850627) else (if q < 10926485 then (q == 10916683) else (q == 10926485))))) else (if q < 11003774 then (if q < 10956273 then (if q < 10938331 then (q == 10935577) else (q == 10938331)) else (if q < 10967309 then (q == 10956273) else (if q < 10996273 then (q == 10967309) else (q == 10996273)))) else (if q < 11075218 then (if q < 11006806 then (q == 11003774) else (if q < 11043514 then (q == 11006806) else (q == 11043514))) else (if q < 11084701 then (q == 11075218) else (if q < 11111228 then (q == 11084701) else (q == 11111228)))))) else (if q < 11444369 then (if q < 11237848 then (if q < 11155930 then (if q < 11134204 then (q == 11113838) else (q == 11134204)) else (if q < 11224435 then (q == 11155930) else (if q < 11224734 then (q == 11224435) else (q == 11224734)))) else (if q < 11335667 then (if q < 11261433 then (q == 11237848) else (if q < 11279375 then (q == 11261433) else (q == 11279375))) else (if q < 11371749 then (q == 11335667) else (if q < 11391330 then (q == 11371749) else (q == 11391330))))) else (if q < 11562588 then (if q < 11453886 then (if q < 11449038 then (q == 11444369) else (q == 11449038)) else (if q < 11496985 then (q == 11453886) else (if q < 11520873 then (q == 11496985) else (q == 11520873)))) else (if q < 11635106 then (if q < 11572550 then (q == 11562588) else (if q < 11598162 then (q == 11572550) else (q == 11598162))) else (if q < 11673377 then (q == 11635106) else (if q < 11678205 then (q == 11673377) else (q == 11678205))))))))) else (if q < 13712645 then (if q < 12684193 then (if q < 12211383 then (if q < 11824720 then (if q < 11722258 then (if q < 11700610 then (if q < 11691319 then (q == 11683112) else (q == 11691319)) else (if q < 11707902 then (q == 11700610) else (if q < 11714844 then (q == 11707902) else (q == 11714844)))) else (if q < 11777899 then (if q < 11743808 then (q == 11722258) else (q == 11743808)) else (if q < 11793052 then (q == 11777899) else (if q < 11801011 then (q == 11793052) else (q == 11801011))))) else (if q < 11974272 then (if q < 11881739 then (if q < 11832236 then (q == 11824720) else (q == 11832236)) else (if q < 11929071 then (q == 11881739) else (if q < 11950719 then (q == 11929071) else (q == 11950719)))) else (if q < 12118641 then (if q < 12045360 then (q == 11974272) else (if q < 12083202 then (q == 12045360) else (q == 12083202))) else (if q < 12126301 then (q == 12118641) else (if q < 12136583 then (q == 12126301) else (q == 12136583)))))) else (if q < 12425740 then (if q < 12285707 then (if q < 12254482 then (if q < 12244520 then (q == 12211383) else (q == 12244520)) else (if q < 12267765 then (q == 12254482) else (if q < 12273821 then (q == 12267765) else (q == 12273821)))) else (if q < 12347528 then (if q < 12320085 then (q == 12285707) else (q == 12320085)) else (if q < 12361091 then (q == 12347528) else (if q < 12404190 then (q == 12361091) else (q == 12404190))))) else (if q < 12469793 then (if q < 12448145 then (if q < 12447502 then (q == 12425740) else (q == 12447502)) else (if q < 12457304 then (q == 12448145) else (if q < 12464346 then (q == 12457304) else (q == 12464346)))) else (if q < 12550549 then (if q < 12514423 then (q == 12469793) else (if q < 12523135 then (q == 12514423) else (q == 12523135))) else (if q < 12559145 then (q == 12550549) else (if q < 12631241 then (q == 12559145) else (q == 12631241))))))) else (if q < 13195037 then (if q < 13002017 then (if q < 12792895 then (if q < 12700257 then (if q < 12685765 then (q == 12684193) else (q == 12685765)) else (if q < 12711035 then (q == 12700257) else (if q < 12727292 then (q == 12711035) else (q == 12727292)))) else (if q < 12901803 then (if q < 12805440 then (q == 12792895) else (q == 12805440)) else (if q < 12902568 then (q == 12901803) else (if q < 12986660 then (q == 12902568) else (q == 12986660))))) else (if q < 13096137 then (if q < 13023359 then (if q < 13010505 then (q == 13002017) else (q == 13010505)) else (if q < 13051692 then (q == 13023359) else (if q < 13083023 then (q == 13051692) else (q == 13083023)))) else (if q < 13151725 then (if q < 13131029 then (q == 13096137) else (if q < 13139236 then (q == 13131029) else (q == 13139236))) else (if q < 13162761 then (q == 13151725) else (if q < 13191725 then (q == 13162761) else (q == 13191725)))))) else (if q < 13474827 then (if q < 13329656 then (if q < 13204839 then (if q < 13197647 then (q == 13195037) else (q == 13197647)) else (if q < 13225816 then (q == 13204839) else (if q < 13280153 then (q == 13225816) else (q == 13280153)))) else (if q < 13435303 then (if q < 13350661 then (q == 13329656) else (if q < 13392212 then (q == 13350661) else (q == 13392212))) else (if q < 13458570 then (q == 13435303) else (if q < 13459890 then (q == 13458570) else (q == 13459890))))) else (if q < 13573432 then (if q < 13531119 then (if q < 13517556 then (q == 13474827) else (q == 13517556)) else (if q < 13541401 then (q == 13531119) else (if q < 13562937 then (q == 13541401) else (q == 13562937)))) else (if q < 13650103 then (if q < 13584500 then (q == 13573432) else (if q < 13649338 then (q == 13584500) else (q == 13649338))) else (if q < 13659300 then (q == 13650103) else (if q < 13690525 then (q == 13659300) else (q == 13690525)))))))) else (if q < 14804099 then (if q < 14240812 then (if q < 13896062 then (if q < 13799227 then (if q < 13733624 then (if q < 13723423 then (q == 13712645) else (q == 13723423)) else (if q < 13768002 then (q == 13733624) else (if q < 13791711 then (q == 13768002) else (q == 13791711)))) else (if q < 13830558 then (if q < 13809008 then (q == 13799227) else (q == 13809008)) else (if q < 13880567 then (q == 13830558) else (if q < 13886771 then (q == 13880567) else (q == 13886771))))) else (if q < 14053954 then (if q < 13973351 then (if q < 13917710 then (q == 13896062) else (q == 13917710)) else (if q < 14029691 then (q == 13973351) else (if q < 14035747 then (q == 14029691) else (q == 14035747)))) else (if q < 14139747 then (if q < 14098196 then (q == 14053954) else (if q < 14132110 then (q == 14098196) else (q == 14132110))) else (if q < 14149709 then (q == 14139747) else (if q < 14207425 then (q == 14149709) else (q == 14207425)))))) else (if q < 14529944 then (if q < 14363049 then (if q < 14299417 then (if q < 14265091 then (q == 14240812) else (q == 14265091)) else (if q < 14320967 then (q == 14299417) else (if q < 14332035 then (q == 14320967) else (q == 14332035)))) else (if q < 14447691 then (if q < 14406835 then (q == 14363049) else (if q < 14431337 then (q == 14406835) else (q == 14431337))) else (if q < 14470958 then (q == 14447691) else (if q < 14481159 then (q == 14470958) else (q == 14481159))))) else (if q < 14642954 then (if q < 14556543 then (if q < 14544054 then (q == 14529944) else (q == 14544054)) else (if q < 14598232 then (q == 14556543) else (if q < 14622519 then (q == 14598232) else (q == 14622519)))) else (if q < 14693580 then (if q < 14652756 then (q == 14642954) else (if q < 14660896 then (q == 14652756) else (q == 14660896))) else (if q < 14772431 then (q == 14693580) else (if q < 14801489 then (q == 14772431) else (q == 14801489))))))) else (if q < 15426881 then (if q < 15042079 then (if q < 14897244 then (if q < 14879645 then (if q < 14860475 then (q == 14804099) else (q == 14860475)) else (if q < 14889249 then (q == 14879645) else (if q < 14892955 then (q == 14889249) else (q == 14892955)))) else (if q < 14953651 then (if q < 14906487 then (q == 14897244) else (q == 14906487)) else (if q < 14989318 then (q == 14953651) else (if q < 15034463 then (q == 14989318) else (q == 15034463))))) else (if q < 15110584 then (if q < 15057730 then (if q < 15046952 then (q == 15042079) else (q == 15046952)) else (if q < 15070469 then (q == 15057730) else (if q < 15098020 then (q == 15070469) else (q == 15098020)))) else (if q < 15277479 then (if q < 15138442 then (q == 15110584) else (if q < 15247144 then (q == 15138442) else (q == 15247144))) else (if q < 15291589 then (q == 15277479) else (if q < 15370054 then (q == 15291589) else (q == 15370054)))))) else (if q < 15655342 then (if q < 15546113 then (if q < 15443725 then (if q < 15441115 then (q == 15426881) else (q == 15441115)) else (if q < 15479727 then (q == 15443725) else (if q < 15529928 then (q == 15479727) else (q == 15529928)))) else (if q < 15610620 then (if q < 15587664 then (q == 15546113) else (if q < 15608010 then (q == 15587664) else (q == 15608010))) else (if q < 15628851 then (q == 15610620) else (if q < 15646746 then (q == 15628851) else (q == 15646746))))) else (if q < 15736853 then (if q < 15690414 then (if q < 15679636 then (q == 15655342) else (q == 15679636)) else (if q < 15697356 then (q == 15690414) else (if q < 15713008 then (q == 15697356) else (q == 15713008)))) else (if q < 15781998 then (if q < 15768884 then (q == 15736853) else (if q < 15775564 then (q == 15768884) else (q == 15775564))) else (if q < 15796454 then (q == 15781998) else (if q < 15807232 then (q == 15796454) else (q == 15807232))))))))))) else (if q < 25270843 then (if q < 20102657 then (if q < 18122259 then (if q < 17077575 then (if q < 16523099 then (if q < 16249406 then (if q < 16065714 then (if q < 15918875 then (if q < 15885977 then (q == 15864251) else (q == 15885977)) else (if q < 15956784 then (q == 15918875) else (if q < 16002738 then (q == 15956784) else (q == 16002738)))) else (if q < 16119556 then (if q < 16108813 then (q == 16065714) else (q == 16108813)) else (if q < 16174416 then (q == 16119556) else (if q < 16227262 then (q == 16174416) else (q == 16227262))))) else (if q < 16414682 then (if q < 16345161 then (if q < 16330040 then (q == 16249406) else (q == 16330040)) else (if q < 16376386 then (q == 16345161) else (if q < 16404880 then (q == 16376386) else (q == 16404880)))) else (if q < 16494869 then (if q < 16437949 then (q == 16414682) else (if q < 16446858 then (q == 16437949) else (q == 16446858))) else (if q < 16496935 then (q == 16494869) else (if q < 16505647 then (q == 16496935) else (q == 16505647)))))) else (if q < 16817971 then (if q < 16613753 then (if q < 16533061 then (if q < 16531500 then (q == 16523099) else (q == 16531500)) else (if q < 16554767 then (q == 16533061) else (if q < 16558501 then (q == 16554767) else (q == 16558501)))) else (if q < 16704319 then (if q < 16682769 then (q == 16613753) else (q == 16682769)) else (if q < 16725396 then (q == 16704319) else (if q < 16787952 then (q == 16725396) else (q == 16787952))))) else (if q < 16969172 then (if q < 16856348 then (if q < 16856240 then (q == 16817971) else (q == 16856240)) else (if q < 16859946 then (q == 16856348) else (if q < 16889032 then (q == 16859946) else (q == 16889032)))) else (if q < 17009070 then (if q < 16976764 then (q == 16969172) else (if q < 17005871 then (q == 16976764) else (q == 17005871))) else (if q < 17037460 then (q == 17009070) else (if q < 17055927 then (q == 17037460) else (q == 17055927))))))) else (if q < 17695157 then (if q < 17312168 then (if q < 17229915 then (if q < 17125888 then (if q < 17118483 then (q == 17077575) else (q == 17118483)) else (if q < 17145273 then (q == 17125888) else (if q < 17194393 then (q == 17145273) else (q == 17194393)))) else (if q < 17253182 then (if q < 17244470 then (q == 17229915) else (q == 17244470)) else (if q < 17280596 then (q == 17253182) else (if q < 17299703 then (q == 17280596) else (q == 17299703))))) else (if q < 17513631 then (if q < 17417268 then (if q < 17361288 then (q == 17312168) else (q == 17361288)) else (if q < 17417815 then (q == 17417268) else (if q < 17430304 then (q == 17417815) else (q == 17430304)))) else (if q < 17613737 then (if q < 17535487 then (q == 17513631) else (if q < 17545449 then (q == 17535487) else (q == 17545449))) else (if q < 17622333 then (q == 17613737) else (if q < 17675179 then (q == 17622333) else (q == 17675179)))))) else (if q < 17892808 then (if q < 17824303 then (if q < 17753406 then (if q < 17716707 then (q == 17695157) else (q == 17716707)) else (if q < 17763445 then (q == 17753406) else (if q < 17774223 then (q == 17763445) else (q == 17774223)))) else (if q < 17868628 then (if q < 17863079 then (q == 17824303) else (if q < 17866018 then (q == 17863079) else (q == 17866018))) else (if q < 17875980 then (q == 17868628) else (if q < 17885866 then (q == 17875980) else (q == 17885866))))) else (if q < 18018259 then (if q < 18002684 then (if q < 17971016 then (q == 17892808) else (q == 17971016)) else (if q < 18004040 then (q == 18002684) else (if q < 18012203 then (q == 18004040) else (q == 18012203)))) else (if q < 18049848 then (if q < 18025688 then (q == 18018259) else (if q < 18047238 then (q == 18025688) else (q == 18047238))) else (if q < 18059703 then (q == 18049848) else (if q < 18086547 then (q == 18059703) else (q == 18086547)))))))) else (if q < 19098935 then (if q < 18754943 then (if q < 18498491 then (if q < 18303479 then (if q < 18165350 then (if q < 18152236 then (q == 18122259) else (q == 18152236)) else (if q < 18261166 then (q == 18165350) else (if q < 18292984 then (q == 18261166) else (q == 18292984)))) else (if q < 18413849 then (if q < 18348790 then (q == 18303479) else (q == 18348790)) else (if q < 18430203 then (q == 18413849) else (if q < 18442692 then (q == 18430203) else (q == 18442692))))) else (if q < 18623515 then (if q < 18525492 then (if q < 18521758 then (q == 18498491) else (q == 18521758)) else (if q < 18580744 then (q == 18525492) else (if q < 18610614 then (q == 18580744) else (q == 18610614)))) else (if q < 18692387 then (if q < 18626125 then (q == 18623515) else (if q < 18642310 then (q == 18626125) else (q == 18642310))) else (if q < 18728513 then (q == 18692387) else (if q < 18751575 then (q == 18728513) else (q == 18751575)))))) else (if q < 18875467 then (if q < 18775833 then (if q < 18760734 then (if q < 18759738 then (q == 18754943) else (q == 18759738)) else (if q < 18765794 then (q == 18760734) else (if q < 18773223 then (q == 18765794) else (q == 18773223)))) else (if q < 18786611 then (if q < 18784001 then (q == 18775833) else (q == 18784001)) else (if q < 18809205 then (q == 18786611) else (if q < 18871761 then (q == 18809205) else (q == 18871761))))) else (if q < 18983404 then (if q < 18879756 then (if q < 18878221 then (q == 18875467) else (q == 18878221)) else (if q < 18936163 then (q == 18879756) else (if q < 18943755 then (q == 18936163) else (q == 18943755)))) else (if q < 19052981 then (if q < 19024591 then (q == 18983404) else (if q < 19029464 then (q == 19024591) else (q == 19029464))) else (if q < 19092879 then (q == 19052981) else (if q < 19096325 then (q == 19092879) else (q == 19096325))))))) else (if q < 19590522 then (if q < 19384259 then (if q < 19205998 then (if q < 19164624 then (if q < 19161384 then (q == 19098935) else (q == 19161384)) else (if q < 19177738 then (q == 19164624) else (if q < 19201323 then (q == 19177738) else (q == 19201323)))) else (if q < 19328279 then (if q < 19313935 then (q == 19205998) else (q == 19313935)) else (if q < 19352566 then (q == 19328279) else (if q < 19355122 then (q == 19352566) else (q == 19355122))))) else (if q < 19502478 then (if q < 19426237 then (if q < 19423627 then (q == 19384259) else (q == 19423627)) else (if q < 19495155 then (q == 19426237) else (if q < 19501077 then (q == 19495155) else (q == 19501077)))) else (if q < 19512440 then (if q < 19508269 then (q == 19502478) else (if q < 19510879 then (q == 19508269) else (q == 19510879))) else (if q < 19534146 then (q == 19512440) else (if q < 19570176 then (q == 19534146) else (q == 19570176)))))) else (if q < 19772126 then (if q < 19629258 then (if q < 19613267 then (if q < 19593132 then (q == 19590522) else (q == 19593132)) else (if q < 19619296 then (q == 19613267) else (if q < 19623002 then (q == 19619296) else (q == 19623002)))) else (if q < 19740901 then (if q < 19662148 then (q == 19629258) else (if q < 19683698 then (q == 19662148) else (q == 19683698))) else (if q < 19751396 then (q == 19740901) else (if q < 19764510 then (q == 19751396) else (q == 19764510))))) else (if q < 19956143 then (if q < 19800516 then (if q < 19778966 then (q == 19772126) else (q == 19778966)) else (if q < 19890609 then (q == 19800516) else (if q < 19953533 then (q == 19890609) else (q == 19953533)))) else (if q < 20058531 then (if q < 19969675 then (q == 19956143) else (if q < 19985250 then (q == 19969675) else (q == 19985250))) else (if q < 20071432 then (q == 20058531) else (if q < 20102068 then (q == 20071432) else (q == 20102068))))))))) else (if q < 22297520 then (if q < 21075208 then (if q < 20526501 then (if q < 20317711 then (if q < 20209774 then (if q < 20173772 then (if q < 20105267 then (q == 20102657) else (q == 20105267)) else (if q < 20199492 then (q == 20173772) else (if q < 20207655 then (q == 20199492) else (q == 20207655)))) else (if q < 20221140 then (if q < 20213711 then (q == 20209774) else (q == 20213711)) else (if q < 20231918 then (q == 20221140) else (if q < 20259975 then (q == 20231918) else (q == 20259975))))) else (if q < 20387392 then (if q < 20340667 then (if q < 20327673 then (q == 20317711) else (q == 20327673)) else (if q < 20358898 then (q == 20340667) else (if q < 20376793 then (q == 20358898) else (q == 20376793)))) else (if q < 20477381 then (if q < 20397194 then (q == 20387392) else (if q < 20409683 then (q == 20397194) else (q == 20409683))) else (if q < 20498931 then (q == 20477381) else (if q < 20514012 then (q == 20498931) else (q == 20514012)))))) else (if q < 20871544 then (if q < 20776196 then (if q < 20609301 then (if q < 20544242 then (q == 20526501) else (q == 20544242)) else (if q < 20625655 then (q == 20609301) else (if q < 20732785 then (q == 20625655) else (q == 20732785)))) else (if q < 20838752 then (if q < 20800483 then (q == 20776196) else (q == 20800483)) else (if q < 20842458 then (q == 20838752) else (if q < 20849603 then (q == 20842458) else (q == 20849603))))) else (if q < 20982063 then (if q < 20956186 then (if q < 20950395 then (q == 20871544) else (q == 20950395)) else (if q < 20959276 then (q == 20956186) else (if q < 20979453 then (q == 20959276) else (q == 20979453)))) else (if q < 21038439 then (if q < 20991582 then (q == 20982063) else (if q < 21019972 then (q == 20991582) else (q == 21019972))) else (if q < 21067213 then (q == 21038439) else (if q < 21070919 then (q == 21067213) else (q == 21070919))))))) else (if q < 21706811 then (if q < 21399780 then (if q < 21212427 then (if q < 21131615 then (if q < 21108400 then (q == 21075208) else (q == 21108400)) else (if q < 21134927 then (q == 21131615) else (if q < 21144729 then (q == 21134927) else (q == 21144729)))) else (if q < 21224916 then (if q < 21220043 then (q == 21212427) else (q == 21220043)) else (if q < 21248433 then (q == 21224916) else (if q < 21261547 then (q == 21248433) else (q == 21261547))))) else (if q < 21586287 then (if q < 21468068 then (if q < 21401450 then (q == 21399780) else (q == 21401450)) else (if q < 21548018 then (q == 21468068) else (if q < 21550574 then (q == 21548018) else (q == 21550574)))) else (if q < 21619079 then (if q < 21589993 then (q == 21586287) else (if q < 21596249 then (q == 21589993) else (q == 21596249))) else (if q < 21621689 then (q == 21619079) else (if q < 21657691 then (q == 21621689) else (q == 21657691)))))) else (if q < 21851140 then (if q < 21767507 then (if q < 21730311 then (if q < 21707892 then (q == 21706811) else (q == 21707892)) else (if q < 21739117 then (q == 21730311) else (if q < 21745957 then (q == 21739117) else (q == 21745957)))) else (if q < 21806815 then (if q < 21785974 then (q == 21767507) else (if q < 21788584 then (q == 21785974) else (q == 21788584))) else (if q < 21824710 then (q == 21806815) else (if q < 21848530 then (q == 21824710) else (q == 21848530))))) else (if q < 21993844 then (if q < 21857600 then (if q < 21855935 then (q == 21851140) else (q == 21855935)) else (if q < 21959962 then (q == 21857600) else (if q < 21974418 then (q == 21959962) else (q == 21974418)))) else (if q < 22069059 then (if q < 22029750 then (q == 21993844) else (if q < 22032360 then (q == 22029750) else (q == 22032360))) else (if q < 22147315 then (q == 22069059) else (if q < 22180702 then (q == 22147315) else (q == 22180702)))))))) else (if q < 23595232 then (if q < 22816594 then (if q < 22598675 then (if q < 22481003 then (if q < 22405226 then (if q < 22343784 then (q == 22297520) else (q == 22343784)) else (if q < 22477846 then (q == 22405226) else (if q < 22480456 then (q == 22477846) else (q == 22480456)))) else (if q < 22554350 then (if q < 22493492 then (q == 22481003) else (q == 22493492)) else (if q < 22582844 then (q == 22554350) else (if q < 22592646 then (q == 22582844) else (q == 22592646))))) else (if q < 22734087 then (if q < 22608637 then (if q < 22606027 then (q == 22598675) else (q == 22606027)) else (if q < 22633470 then (q == 22608637) else (if q < 22709464 then (q == 22633470) else (q == 22709464)))) else (if q < 22758345 then (if q < 22741379 then (q == 22734087) else (if q < 22755735 then (q == 22741379) else (q == 22755735))) else (if q < 22779895 then (q == 22758345) else (if q < 22800365 then (q == 22779895) else (q == 22800365)))))) else (if q < 23296447 then (if q < 23078837 then (if q < 23034204 then (if q < 22926267 then (q == 22816594) else (q == 22926267)) else (if q < 23037910 then (q == 23034204) else (if q < 23075391 then (q == 23037910) else (q == 23075391)))) else (if q < 23187034 then (if q < 23081447 then (q == 23078837) else (if q < 23154728 then (q == 23081447) else (q == 23154728))) else (if q < 23215424 then (q == 23187034) else (if q < 23228538 then (q == 23215424) else (q == 23228538))))) else (if q < 23477667 then (if q < 23356172 then (if q < 23303852 then (q == 23296447) else (q == 23303852)) else (if q < 23366771 then (q == 23356172) else (if q < 23381005 then (q == 23366771) else (q == 23381005)))) else (if q < 23493391 then (if q < 23483589 then (q == 23477667) else (if q < 23490781 then (q == 23483589) else (q == 23490781))) else (if q < 23505880 then (q == 23493391) else (if q < 23547900 then (q == 23505880) else (q == 23547900))))))) else (if q < 24231124 then (if q < 24046592 then (if q < 23925763 then (if q < 23791701 then (if q < 23673802 then (q == 23595232) else (q == 23673802)) else (if q < 23822926 then (q == 23791701) else (if q < 23828982 then (q == 23822926) else (q == 23828982)))) else (if q < 23938655 then (if q < 23936045 then (q == 23925763) else (q == 23936045)) else (if q < 23941409 then (q == 23938655) else (if q < 24043982 then (q == 23941409) else (q == 24043982))))) else (if q < 24114306 then (if q < 24077653 then (if q < 24053944 then (q == 24046592) else (q == 24053944)) else (if q < 24085169 then (q == 24077653) else (if q < 24087779 then (q == 24085169) else (q == 24087779)))) else (if q < 24203652 then (if q < 24182004 then (q == 24114306) else (if q < 24189296 then (q == 24182004) else (q == 24189296))) else (if q < 24225202 then (q == 24203652) else (if q < 24227812 then (q == 24225202) else (q == 24227812)))))) else (if q < 24835314 then (if q < 24686190 then (if q < 24264511 then (if q < 24240926 then (q == 24231124) else (q == 24240926)) else (if q < 24526754 then (q == 24264511) else (if q < 24676455 then (q == 24526754) else (q == 24676455)))) else (if q < 24804089 then (if q < 24717279 then (q == 24686190) else (if q < 24801479 then (q == 24717279) else (q == 24801479))) else (if q < 24825188 then (q == 24804089) else (if q < 24828922 then (q == 24825188) else (q == 24828922))))) else (if q < 24953797 then (if q < 24929539 then (if q < 24884174 then (q == 24835314) else (q == 24884174)) else (if q < 24938698 then (q == 24929539) else (if q < 24951187 then (q == 24938698) else (q == 24951187)))) else (if q < 25090041 then (if q < 24995817 then (q == 24953797) else (if q < 25058373 then (q == 24995817) else (q == 25058373))) else (if q < 25121719 then (q == 25090041) else (if q < 25239593 then (q == 25121719) else (q == 25239593)))))))))) else (if q < 32358200 then (if q < 29120024 then (if q < 27285493 then (if q < 26198115 then (if q < 25686233 then (if q < 25464814 then (if q < 25276899 then (if q < 25274289 then (q == 25270843) else (q == 25274289)) else (if q < 25383962 then (q == 25276899) else (if q < 25450580 then (q == 25383962) else (q == 25450580)))) else (if q < 25562223 then (if q < 25533086 then (q == 25464814) else (q == 25533086)) else (if q < 25631709 then (q == 25562223) else (if q < 25679041 then (q == 25631709) else (q == 25679041))))) else (if q < 25837576 then (if q < 25729667 then (if q < 25688843 then (q == 25686233) else (q == 25688843)) else (if q < 25805908 then (q == 25729667) else (if q < 25815870 then (q == 25805908) else (q == 25815870)))) else (if q < 25987128 then (if q < 25896562 then (q == 25837576) else (if q < 25965578 then (q == 25896562) else (q == 25965578))) else (if q < 26131497 then (q == 25987128) else (if q < 26134107 then (q == 26131497) else (q == 26134107)))))) else (if q < 26700624 then (if q < 26460358 then (if q < 26280621 then (if q < 26273105 then (q == 26198115) else (q == 26273105)) else (if q < 26283231 then (q == 26280621) else (if q < 26288680 then (q == 26283231) else (q == 26288680)))) else (if q < 26477202 then (if q < 26462968 then (q == 26460358) else (q == 26462968)) else (if q < 26563405 then (q == 26477202) else (if q < 26644097 then (q == 26563405) else (q == 26644097))))) else (if q < 27057032 then (if q < 26723891 then (if q < 26713113 then (q == 26700624) else (q == 26713113)) else (if q < 26912731 then (q == 26723891) else (if q < 27036215 then (q == 26912731) else (q == 27036215)))) else (if q < 27145888 then (if q < 27079626 then (q == 27057032) else (if q < 27142182 then (q == 27079626) else (q == 27142182))) else (if q < 27210503 then (q == 27145888) else (if q < 27253825 then (q == 27210503) else (q == 27253825))))))) else (if q < 28154570 then (if q < 27863553 then (if q < 27448159 then (if q < 27323402 then (if q < 27295012 then (q == 27285493) else (q == 27295012)) else (if q < 27363517 then (q == 27323402) else (if q < 27435045 then (q == 27363517) else (q == 27435045)))) else (if q < 27646032 then (if q < 27530412 then (q == 27448159) else (q == 27530412)) else (if q < 27696658 then (q == 27646032) else (if q < 27804567 then (q == 27696658) else (q == 27804567))))) else (if q < 27925119 then (if q < 27893423 then (if q < 27889717 then (q == 27863553) else (q == 27889717)) else (if q < 27899679 then (q == 27893423) else (if q < 27908275 then (q == 27899679) else (q == 27908275)))) else (if q < 28049387 then (if q < 28011322 then (q == 27925119) else (if q < 28042547 then (q == 28011322) else (q == 28042547))) else (if q < 28070937 then (q == 28049387) else (if q < 28092014 then (q == 28070937) else (q == 28092014)))))) else (if q < 28784433 then (if q < 28444193 then (if q < 28171808 then (if q < 28161030 then (q == 28154570) else (q == 28161030)) else (if q < 28335790 then (q == 28171808) else (if q < 28372489 then (q == 28335790) else (q == 28372489)))) else (if q < 28647214 then (if q < 28484132 then (q == 28444193) else (if q < 28611088 then (q == 28484132) else (q == 28611088))) else (if q < 28655810 then (q == 28647214) else (if q < 28658420 then (q == 28655810) else (q == 28658420))))) else (if q < 28902105 then (if q < 28807700 then (if q < 28796922 then (q == 28784433) else (q == 28796922)) else (if q < 28811434 then (q == 28807700) else (if q < 28896076 then (q == 28811434) else (q == 28896076)))) else (if q < 28978329 then (if q < 28912067 then (q == 28902105) else (if q < 28919343 then (q == 28912067) else (q == 28919343))) else (if q < 29061775 then (q == 28978329) else (if q < 29083325 then (q == 29061775) else (q == 29083325)))))))) else (if q < 30879058 then (if q < 29969640 then (if q < 29531968 then (if q < 29378821 then (if q < 29252484 then (if q < 29229697 then (q == 29120024) else (q == 29229697)) else (if q < 29337634 then (q == 29252484) else (if q < 29341340 then (q == 29337634) else (q == 29341340)))) else (if q < 29447326 then (if q < 29384877 then (q == 29378821) else (q == 29384877)) else (if q < 29490464 then (q == 29447326) else (if q < 29518854 then (q == 29490464) else (q == 29518854))))) else (if q < 29725864 then (if q < 29614221 then (if q < 29558969 then (q == 29531968) else (q == 29558969)) else (if q < 29659602 then (q == 29614221) else (if q < 29670201 then (q == 29659602) else (q == 29670201)))) else (if q < 29809310 then (if q < 29788420 then (q == 29725864) else (if q < 29796821 then (q == 29788420) else (q == 29796821))) else (if q < 29820088 then (q == 29809310) else (if q < 29892110 then (q == 29820088) else (q == 29892110)))))) else (if q < 30350022 then (if q < 30126356 then (if q < 30059005 then (if q < 29977232 then (q == 29969640) else (q == 29977232)) else (if q < 30095131 then (q == 30059005) else (if q < 30121561 then (q == 30095131) else (q == 30121561)))) else (if q < 30244839 then (if q < 30132412 then (q == 30126356) else (if q < 30242085 then (q == 30132412) else (q == 30242085))) else (if q < 30255617 then (q == 30244839) else (if q < 30302781 then (q == 30255617) else (q == 30302781))))) else (if q < 30544356 then (if q < 30417736 then (if q < 30391209 then (q == 30350022) else (q == 30391209)) else (if q < 30459714 then (q == 30417736) else (if q < 30531242 then (q == 30459714) else (q == 30531242)))) else (if q < 30626609 then (if q < 30545917 then (q == 30544356) else (if q < 30567941 then (q == 30545917) else (q == 30567941))) else (if q < 30695625 then (q == 30626609) else (if q < 30869096 then (q == 30695625) else (q == 30869096))))))) else (if q < 31642778 then (if q < 31138744 then (if q < 31018727 then (if q < 30979885 then (if q < 30895243 then (q == 30879058) else (q == 30895243)) else (if q < 30989620 then (q == 30979885) else (if q < 31003152 then (q == 30989620) else (q == 31003152)))) else (if q < 31050316 then (if q < 31028766 then (q == 31018727) else (q == 31028766)) else (if q < 31062138 then (q == 31050316) else (if q < 31107519 then (q == 31062138) else (q == 31107519))))) else (if q < 31417557 then (if q < 31257227 then (if q < 31236337 then (q == 31138744) else (q == 31236337)) else (if q < 31268005 then (q == 31257227) else (if q < 31351868 then (q == 31268005) else (q == 31351868)))) else (if q < 31574273 then (if q < 31425149 then (q == 31417557) else (if q < 31430671 then (q == 31425149) else (q == 31430671))) else (if q < 31580329 then (q == 31574273) else (if q < 31626593 then (q == 31580329) else (q == 31626593)))))) else (if q < 31992273 then (if q < 31809673 then (if q < 31763812 then (if q < 31754010 then (q == 31642778) else (q == 31754010)) else (if q < 31776301 then (q == 31763812) else (if q < 31787079 then (q == 31776301) else (q == 31787079)))) else (if q < 31875935 then (if q < 31865653 then (q == 31809673) else (if q < 31872229 then (q == 31865653) else (q == 31872229))) else (if q < 31907631 then (q == 31875935) else (if q < 31983872 then (q == 31907631) else (q == 31983872))))) else (if q < 32074526 then (if q < 32015540 then (if q < 31993834 then (q == 31992273) else (q == 31993834)) else (if q < 32025059 then (q == 32015540) else (if q < 32053449 then (q == 32025059) else (q == 32053449)))) else (if q < 32165092 then (if q < 32099403 then (q == 32074526) else (if q < 32143542 then (q == 32099403) else (q == 32143542))) else (if q < 32209076 then (q == 32165092) else (if q < 32317013 then (q == 32209076) else (q == 32317013))))))))) else (if q < 36155196 then (if q < 34067681 then (if q < 33102536 then (if q < 32655166 then (if q < 32501545 then (if q < 32437537 then (if q < 32426705 then (q == 32358200) else (q == 32426705)) else (if q < 32466644 then (q == 32437537) else (if q < 32498233 then (q == 32466644) else (q == 32498233)))) else (if q < 32586661 then (if q < 32511347 then (q == 32501545) else (q == 32511347)) else (if q < 32593600 then (q == 32586661) else (if q < 32629726 then (q == 32593600) else (q == 32629726))))) else (if q < 32878588 then (if q < 32766398 then (if q < 32741369 then (q == 32655166) else (q == 32741369)) else (if q < 32779434 then (q == 32766398) else (if q < 32822061 then (q == 32779434) else (q == 32822061)))) else (if q < 32956611 then (if q < 32884617 then (q == 32878588) else (if q < 32891077 then (q == 32884617) else (q == 32891077))) else (if q < 33065837 then (q == 32956611) else (if q < 33074510 then (q == 33065837) else (q == 33074510)))))) else (if q < 33514480 then (if q < 33320146 then (if q < 33214179 then (if q < 33105735 then (q == 33102536) else (q == 33105735)) else (if q < 33224218 then (q == 33214179) else (if q < 33234996 then (q == 33224218) else (q == 33234996)))) else (if q < 33472976 then (if q < 33323852 then (q == 33320146) else (q == 33323852)) else (if q < 33501366 then (q == 33472976) else (if q < 33513933 then (q == 33501366) else (q == 33513933))))) else (if q < 33874622 then (if q < 33626123 then (if q < 33547320 then (q == 33514480) else (q == 33547320)) else (if q < 33642114 then (q == 33626123) else (if q < 33791822 then (q == 33642114) else (q == 33791822)))) else (if q < 33959744 then (if q < 33949462 then (q == 33874622) else (if q < 33959264 then (q == 33949462) else (q == 33959264))) else (if q < 33982531 then (q == 33959744) else (if q < 34041517 then (q == 33982531) else (q == 34041517))))))) else (if q < 34962397 then (if q < 34404528 then (if q < 34220511 then (if q < 34077643 then (if q < 34071387 then (q == 34067681) else (q == 34071387)) else (if q < 34108868 then (q == 34077643) else (if q < 34114924 then (q == 34108868) else (q == 34114924)))) else (if q < 34248901 then (if q < 34227351 then (q == 34220511) else (q == 34227351)) else (if q < 34332534 then (q == 34248901) else (if q < 34400248 then (q == 34332534) else (q == 34400248))))) else (if q < 34622157 then (if q < 34526868 then (if q < 34513754 then (q == 34404528) else (q == 34513754)) else (if q < 34550453 then (q == 34526868) else (if q < 34553652 then (q == 34550453) else (q == 34553652)))) else (if q < 34825178 then (if q < 34733389 then (q == 34622157) else (if q < 34789052 then (q == 34733389) else (q == 34789052))) else (if q < 34851608 then (q == 34825178) else (if q < 34961850 then (q == 34851608) else (q == 34961850)))))) else (if q < 35480924 then (if q < 35090031 then (if q < 34974886 then (if q < 34972132 then (q == 34962397) else (q == 34972132)) else (if q < 35032828 then (q == 34974886) else (if q < 35080069 then (q == 35032828) else (q == 35080069)))) else (if q < 35261289 then (if q < 35121256 then (q == 35090031) else (if q < 35239739 then (q == 35121256) else (q == 35239739))) else (if q < 35297988 then (q == 35261289) else (if q < 35407661 then (q == 35297988) else (q == 35407661))))) else (if q < 35758813 then (if q < 35562841 then (if q < 35556785 then (q == 35480924) else (q == 35556785)) else (if q < 35609105 then (q == 35562841) else (if q < 35709932 then (q == 35609105) else (q == 35709932)))) else (if q < 35974785 then (if q < 35837566 then (q == 35758813) else (if q < 35848165 then (q == 35837566) else (q == 35848165))) else (if q < 35987274 then (q == 35974785) else (if q < 36081915 then (q == 35987274) else (q == 36081915)))))))) else (if q < 40911353 then (if q < 37529832 then (if q < 36722320 then (if q < 36480745 then (if q < 36304320 then (if q < 36299525 then (q == 36155196) else (q == 36299525)) else (if q < 36310376 then (q == 36304320) else (if q < 36420049 then (q == 36310376) else (q == 36420049)))) else (if q < 36493859 then (if q < 36484057 then (q == 36480745) else (q == 36484057)) else (if q < 36569173 then (q == 36493859) else (if q < 36595700 then (q == 36569173) else (q == 36595700))))) else (if q < 37088247 then (if q < 36939123 then (if q < 36928841 then (q == 36722320) else (q == 36928841)) else (if q < 37047060 then (q == 36939123) else (if q < 37057022 then (q == 37047060) else (q == 37057022)))) else (if q < 37228280 then (if q < 37167584 then (q == 37088247) else (if q < 37206730 then (q == 37167584) else (q == 37206730))) else (if q < 37316708 then (q == 37228280) else (if q < 37496445 then (q == 37316708) else (q == 37496445)))))) else (if q < 38730135 then (if q < 38090509 then (if q < 37931974 then (if q < 37804557 then (q == 37529832) else (q == 37804557)) else (if q < 37941776 then (q == 37931974) else (if q < 37954265 then (q == 37941776) else (q == 37954265)))) else (if q < 38536164 then (if q < 38277367 then (q == 38090509) else (if q < 38387040 then (q == 38277367) else (q == 38387040))) else (if q < 38679509 then (q == 38536164) else (if q < 38689311 then (q == 38679509) else (q == 38689311))))) else (if q < 39463436 then (if q < 38944362 then (if q < 38897030 then (q == 38730135) else (q == 38897030)) else (if q < 39134575 then (q == 38944362) else (if q < 39283699 then (q == 39134575) else (q == 39283699)))) else (if q < 40178052 then (if q < 39538426 then (q == 39463436) else (if q < 39691897 then (q == 39538426) else (q == 39691897))) else (if q < 40285961 then (q == 40178052) else (if q < 40344947 then (q == 40285961) else (q == 40344947))))))) else (if q < 44257695 then (if q < 42784175 then (if q < 41658888 then (if q < 41092482 then (if q < 40925587 then (q == 40911353) else (q == 40925587)) else (if q < 41155038 then (q == 41092482) else (if q < 41336258 then (q == 41155038) else (q == 41336258)))) else (if q < 42062243 then (if q < 41912535 then (q == 41658888) else (q == 41912535)) else (if q < 42385345 then (q == 42062243) else (if q < 42602955 then (q == 42385345) else (q == 42602955))))) else (if q < 43391677 then (if q < 43242553 then (if q < 42797289 then (q == 42784175) else (q == 42797289)) else (if q < 43350490 then (q == 43242553) else (if q < 43360452 then (q == 43350490) else (q == 43360452)))) else (if q < 43833262 then (if q < 43510160 then (q == 43391677) else (if q < 43531710 then (q == 43510160) else (q == 43531710))) else (if q < 44107987 then (q == 43833262) else (if q < 44245206 then (q == 44107987) else (q == 44245206)))))) else (if q < 47214783 then (if q < 44908099 then (if q < 44580797 then (if q < 44268473 then (q == 44257695) else (q == 44268473)) else (if q < 44690470 then (q == 44580797) else (if q < 44839594 then (q == 44690470) else (q == 44839594)))) else (if q < 45438005 then (if q < 44992741 then (q == 44908099) else (if q < 45074994 then (q == 44992741) else (q == 45074994))) else (if q < 45587129 then (q == 45438005) else (if q < 45766866 then (q == 45587129) else (q == 45766866))))) else (if q < 48240207 then (if q < 47514222 then (if q < 47333002 then (q == 47214783) else (q == 47333002)) else (if q < 47962318 then (q == 47514222) else (if q < 48090499 then (q == 47962318) else (q == 48090499)))) else (if q < 49420517 then (if q < 48563309 then (q == 48240207) else (if q < 48975253 then (q == 48563309) else (q == 48975253))) else (if q < 49569641 then (q == 49420517) else (if q < 51944830 then (q == 49569641) else (q == 51944830))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up3 : scan (rejectedDemand queries 239061468 3194567 hit3) (upCost.drop 0) 3 58565619 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk0 : scan (hit3) (downCost.drop 10) 3 51944830 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk1 : scan (hit3) (downCost.drop 10) 2 40535069 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk2 : scan (hit3) (downCost.drop 9) 3 51944830 0 = false := by
  change scan (hit3) (11409761 :: downCost.drop 10) 3 51944830 0 = false
  exact scan_reassemble (hit3) 11409761 (downCost.drop 10) 3 51944830 0
    (by decide) (by decide) down3Chunk0 down3Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk3 : scan (hit3) (downCost.drop 9) 2 40930155 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk4 : scan (hit3) (downCost.drop 8) 3 51944830 0 = false := by
  change scan (hit3) (11014675 :: downCost.drop 9) 3 51944830 0 = false
  exact scan_reassemble (hit3) 11014675 (downCost.drop 9) 3 51944830 0
    (by decide) (by decide) down3Chunk2 down3Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk5 : scan (hit3) (downCost.drop 8) 2 41751976 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk6 : scan (hit3) (downCost.drop 7) 3 51944830 0 = false := by
  change scan (hit3) (10192854 :: downCost.drop 8) 3 51944830 0 = false
  exact scan_reassemble (hit3) 10192854 (downCost.drop 8) 3 51944830 0
    (by decide) (by decide) down3Chunk4 down3Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk7 : scan (hit3) (downCost.drop 9) 2 43066614 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk8 : scan (hit3) (downCost.drop 9) 1 32051939 19892891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk9 : scan (hit3) (downCost.drop 8) 2 43066614 8878216 = false := by
  change scan (hit3) (11014675 :: downCost.drop 9) 2 43066614 8878216 = false
  exact scan_reassemble (hit3) 11014675 (downCost.drop 9) 2 43066614 8878216
    (by decide) (by decide) down3Chunk7 down3Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk10 : scan (hit3) (downCost.drop 8) 1 32873760 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk11 : scan (hit3) (downCost.drop 7) 2 43066614 8878216 = false := by
  change scan (hit3) (10192854 :: downCost.drop 8) 2 43066614 8878216 = false
  exact scan_reassemble (hit3) 10192854 (downCost.drop 8) 2 43066614 8878216
    (by decide) (by decide) down3Chunk9 down3Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk12 : scan (hit3) (downCost.drop 6) 3 51944830 0 = false := by
  change scan (hit3) (8878216 :: downCost.drop 7) 3 51944830 0 = false
  exact scan_reassemble (hit3) 8878216 (downCost.drop 7) 3 51944830 0
    (by decide) (by decide) down3Chunk6 down3Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk13 : scan (hit3) (downCost.drop 10) 2 43527422 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk14 : scan (hit3) (downCost.drop 10) 1 32117661 19827169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk15 : scan (hit3) (downCost.drop 9) 2 43527422 8417408 = false := by
  change scan (hit3) (11409761 :: downCost.drop 10) 2 43527422 8417408 = false
  exact scan_reassemble (hit3) 11409761 (downCost.drop 10) 2 43527422 8417408
    (by decide) (by decide) down3Chunk13 down3Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk16 : scan (hit3) (downCost.drop 9) 1 32512747 19432083 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk17 : scan (hit3) (downCost.drop 8) 2 43527422 8417408 = false := by
  change scan (hit3) (11014675 :: downCost.drop 9) 2 43527422 8417408 = false
  exact scan_reassemble (hit3) 11014675 (downCost.drop 9) 2 43527422 8417408
    (by decide) (by decide) down3Chunk15 down3Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk18 : scan (hit3) (downCost.drop 8) 1 33334568 18610262 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk19 : scan (hit3) (downCost.drop 7) 2 43527422 8417408 = false := by
  change scan (hit3) (10192854 :: downCost.drop 8) 2 43527422 8417408 = false
  exact scan_reassemble (hit3) 10192854 (downCost.drop 8) 2 43527422 8417408
    (by decide) (by decide) down3Chunk17 down3Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk20 : scan (hit3) (downCost.drop 7) 1 34649206 17295624 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk21 : scan (hit3) (downCost.drop 6) 2 43527422 8417408 = false := by
  change scan (hit3) (8878216 :: downCost.drop 7) 2 43527422 8417408 = false
  exact scan_reassemble (hit3) 8878216 (downCost.drop 7) 2 43527422 8417408
    (by decide) (by decide) down3Chunk19 down3Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk22 : scan (hit3) (downCost.drop 5) 3 51944830 0 = false := by
  change scan (hit3) (8417408 :: downCost.drop 6) 3 51944830 0 = false
  exact scan_reassemble (hit3) 8417408 (downCost.drop 6) 3 51944830 0
    (by decide) (by decide) down3Chunk12 down3Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk23 : scan (hit3) (downCost.drop 21) 2 46009603 5935227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk24 : scan (hit3) (downCost.drop 21) 1 26477650 25467180 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk25 : scan (hit3) (downCost.drop 20) 2 46009603 5935227 = false := by
  change scan (hit3) (19531953 :: downCost.drop 21) 2 46009603 5935227 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 21) 2 46009603 5935227
    (by decide) (by decide) down3Chunk23 down3Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk26 : scan (hit3) (downCost.drop 20) 1 26777169 25167661 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk27 : scan (hit3) (downCost.drop 19) 2 46009603 5935227 = false := by
  change scan (hit3) (19232434 :: downCost.drop 20) 2 46009603 5935227 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 20) 2 46009603 5935227
    (by decide) (by decide) down3Chunk25 down3Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk28 : scan (hit3) (downCost.drop 19) 1 27268622 24676208 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk29 : scan (hit3) (downCost.drop 18) 2 46009603 5935227 = false := by
  change scan (hit3) (18740981 :: downCost.drop 19) 2 46009603 5935227 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 19) 2 46009603 5935227
    (by decide) (by decide) down3Chunk27 down3Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk30 : scan (hit3) (downCost.drop 18) 1 27813958 24130872 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk31 : scan (hit3) (downCost.drop 17) 2 46009603 5935227 = false := by
  change scan (hit3) (18195645 :: downCost.drop 18) 2 46009603 5935227 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 18) 2 46009603 5935227
    (by decide) (by decide) down3Chunk29 down3Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk32 : scan (hit3) (downCost.drop 17) 1 28008364 23936466 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk33 : scan (hit3) (downCost.drop 16) 2 46009603 5935227 = false := by
  change scan (hit3) (18001239 :: downCost.drop 17) 2 46009603 5935227 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 17) 2 46009603 5935227
    (by decide) (by decide) down3Chunk31 down3Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk34 : scan (hit3) (downCost.drop 16) 1 29081615 22863215 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk35 : scan (hit3) (downCost.drop 15) 2 46009603 5935227 = false := by
  change scan (hit3) (16927988 :: downCost.drop 16) 2 46009603 5935227 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 16) 2 46009603 5935227
    (by decide) (by decide) down3Chunk33 down3Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk36 : scan (hit3) (downCost.drop 15) 1 29317551 22627279 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk37 : scan (hit3) (downCost.drop 14) 2 46009603 5935227 = false := by
  change scan (hit3) (16692052 :: downCost.drop 15) 2 46009603 5935227 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 15) 2 46009603 5935227
    (by decide) (by decide) down3Chunk35 down3Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk38 : scan (hit3) (downCost.drop 14) 1 29811928 22132902 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk39 : scan (hit3) (downCost.drop 13) 2 46009603 5935227 = false := by
  change scan (hit3) (16197675 :: downCost.drop 14) 2 46009603 5935227 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 14) 2 46009603 5935227
    (by decide) (by decide) down3Chunk37 down3Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk40 : scan (hit3) (downCost.drop 13) 1 30070681 21874149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk41 : scan (hit3) (downCost.drop 12) 2 46009603 5935227 = false := by
  change scan (hit3) (15938922 :: downCost.drop 13) 2 46009603 5935227 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 13) 2 46009603 5935227
    (by decide) (by decide) down3Chunk39 down3Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk42 : scan (hit3) (downCost.drop 12) 1 31795182 20149648 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk43 : scan (hit3) (downCost.drop 11) 2 46009603 5935227 = false := by
  change scan (hit3) (14214421 :: downCost.drop 12) 2 46009603 5935227 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 12) 2 46009603 5935227
    (by decide) (by decide) down3Chunk41 down3Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk44 : scan (hit3) (downCost.drop 11) 1 33840407 18104423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk45 : scan (hit3) (downCost.drop 10) 2 46009603 5935227 = false := by
  change scan (hit3) (12169196 :: downCost.drop 11) 2 46009603 5935227 = false
  exact scan_reassemble (hit3) 12169196 (downCost.drop 11) 2 46009603 5935227
    (by decide) (by decide) down3Chunk43 down3Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk46 : scan (hit3) (downCost.drop 10) 1 34599842 17344988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk47 : scan (hit3) (downCost.drop 9) 2 46009603 5935227 = false := by
  change scan (hit3) (11409761 :: downCost.drop 10) 2 46009603 5935227 = false
  exact scan_reassemble (hit3) 11409761 (downCost.drop 10) 2 46009603 5935227
    (by decide) (by decide) down3Chunk45 down3Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk48 : scan (hit3) (downCost.drop 9) 1 34994928 16949902 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk49 : scan (hit3) (downCost.drop 8) 2 46009603 5935227 = false := by
  change scan (hit3) (11014675 :: downCost.drop 9) 2 46009603 5935227 = false
  exact scan_reassemble (hit3) 11014675 (downCost.drop 9) 2 46009603 5935227
    (by decide) (by decide) down3Chunk47 down3Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk50 : scan (hit3) (downCost.drop 8) 1 35816749 16128081 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk51 : scan (hit3) (downCost.drop 7) 2 46009603 5935227 = false := by
  change scan (hit3) (10192854 :: downCost.drop 8) 2 46009603 5935227 = false
  exact scan_reassemble (hit3) 10192854 (downCost.drop 8) 2 46009603 5935227
    (by decide) (by decide) down3Chunk49 down3Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk52 : scan (hit3) (downCost.drop 7) 1 37131387 14813443 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk53 : scan (hit3) (downCost.drop 6) 2 46009603 5935227 = false := by
  change scan (hit3) (8878216 :: downCost.drop 7) 2 46009603 5935227 = false
  exact scan_reassemble (hit3) 8878216 (downCost.drop 7) 2 46009603 5935227
    (by decide) (by decide) down3Chunk51 down3Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk54 : scan (hit3) (downCost.drop 6) 1 37592195 14352635 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk55 : scan (hit3) (downCost.drop 5) 2 46009603 5935227 = false := by
  change scan (hit3) (8417408 :: downCost.drop 6) 2 46009603 5935227 = false
  exact scan_reassemble (hit3) 8417408 (downCost.drop 6) 2 46009603 5935227
    (by decide) (by decide) down3Chunk53 down3Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk56 : scan (hit3) (downCost.drop 4) 3 51944830 0 = false := by
  change scan (hit3) (5935227 :: downCost.drop 5) 3 51944830 0 = false
  exact scan_reassemble (hit3) 5935227 (downCost.drop 5) 3 51944830 0
    (by decide) (by decide) down3Chunk22 down3Chunk55

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk57 : scan (hit3) (downCost.drop 21) 2 47648538 4296292 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk58 : scan (hit3) (downCost.drop 21) 1 28116585 23828245 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk59 : scan (hit3) (downCost.drop 20) 2 47648538 4296292 = false := by
  change scan (hit3) (19531953 :: downCost.drop 21) 2 47648538 4296292 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 21) 2 47648538 4296292
    (by decide) (by decide) down3Chunk57 down3Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk60 : scan (hit3) (downCost.drop 20) 1 28416104 23528726 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk61 : scan (hit3) (downCost.drop 19) 2 47648538 4296292 = false := by
  change scan (hit3) (19232434 :: downCost.drop 20) 2 47648538 4296292 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 20) 2 47648538 4296292
    (by decide) (by decide) down3Chunk59 down3Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk62 : scan (hit3) (downCost.drop 19) 1 28907557 23037273 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk63 : scan (hit3) (downCost.drop 18) 2 47648538 4296292 = false := by
  change scan (hit3) (18740981 :: downCost.drop 19) 2 47648538 4296292 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 19) 2 47648538 4296292
    (by decide) (by decide) down3Chunk61 down3Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk64 : scan (hit3) (downCost.drop 18) 1 29452893 22491937 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk65 : scan (hit3) (downCost.drop 17) 2 47648538 4296292 = false := by
  change scan (hit3) (18195645 :: downCost.drop 18) 2 47648538 4296292 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 18) 2 47648538 4296292
    (by decide) (by decide) down3Chunk63 down3Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk66 : scan (hit3) (downCost.drop 17) 1 29647299 22297531 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk67 : scan (hit3) (downCost.drop 16) 2 47648538 4296292 = false := by
  change scan (hit3) (18001239 :: downCost.drop 17) 2 47648538 4296292 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 17) 2 47648538 4296292
    (by decide) (by decide) down3Chunk65 down3Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk68 : scan (hit3) (downCost.drop 16) 1 30720550 21224280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk69 : scan (hit3) (downCost.drop 15) 2 47648538 4296292 = false := by
  change scan (hit3) (16927988 :: downCost.drop 16) 2 47648538 4296292 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 16) 2 47648538 4296292
    (by decide) (by decide) down3Chunk67 down3Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk70 : scan (hit3) (downCost.drop 15) 1 30956486 20988344 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk71 : scan (hit3) (downCost.drop 14) 2 47648538 4296292 = false := by
  change scan (hit3) (16692052 :: downCost.drop 15) 2 47648538 4296292 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 15) 2 47648538 4296292
    (by decide) (by decide) down3Chunk69 down3Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk72 : scan (hit3) (downCost.drop 14) 1 31450863 20493967 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk73 : scan (hit3) (downCost.drop 13) 2 47648538 4296292 = false := by
  change scan (hit3) (16197675 :: downCost.drop 14) 2 47648538 4296292 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 14) 2 47648538 4296292
    (by decide) (by decide) down3Chunk71 down3Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk74 : scan (hit3) (downCost.drop 13) 1 31709616 20235214 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk75 : scan (hit3) (downCost.drop 12) 2 47648538 4296292 = false := by
  change scan (hit3) (15938922 :: downCost.drop 13) 2 47648538 4296292 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 13) 2 47648538 4296292
    (by decide) (by decide) down3Chunk73 down3Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk76 : scan (hit3) (downCost.drop 12) 1 33434117 18510713 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk77 : scan (hit3) (downCost.drop 11) 2 47648538 4296292 = false := by
  change scan (hit3) (14214421 :: downCost.drop 12) 2 47648538 4296292 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 12) 2 47648538 4296292
    (by decide) (by decide) down3Chunk75 down3Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk78 : scan (hit3) (downCost.drop 11) 1 35479342 16465488 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk79 : scan (hit3) (downCost.drop 10) 2 47648538 4296292 = false := by
  change scan (hit3) (12169196 :: downCost.drop 11) 2 47648538 4296292 = false
  exact scan_reassemble (hit3) 12169196 (downCost.drop 11) 2 47648538 4296292
    (by decide) (by decide) down3Chunk77 down3Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk80 : scan (hit3) (downCost.drop 10) 1 36238777 15706053 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk81 : scan (hit3) (downCost.drop 9) 2 47648538 4296292 = false := by
  change scan (hit3) (11409761 :: downCost.drop 10) 2 47648538 4296292 = false
  exact scan_reassemble (hit3) 11409761 (downCost.drop 10) 2 47648538 4296292
    (by decide) (by decide) down3Chunk79 down3Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk82 : scan (hit3) (downCost.drop 9) 1 36633863 15310967 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk83 : scan (hit3) (downCost.drop 8) 2 47648538 4296292 = false := by
  change scan (hit3) (11014675 :: downCost.drop 9) 2 47648538 4296292 = false
  exact scan_reassemble (hit3) 11014675 (downCost.drop 9) 2 47648538 4296292
    (by decide) (by decide) down3Chunk81 down3Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk84 : scan (hit3) (downCost.drop 8) 1 37455684 14489146 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk85 : scan (hit3) (downCost.drop 7) 2 47648538 4296292 = false := by
  change scan (hit3) (10192854 :: downCost.drop 8) 2 47648538 4296292 = false
  exact scan_reassemble (hit3) 10192854 (downCost.drop 8) 2 47648538 4296292
    (by decide) (by decide) down3Chunk83 down3Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk86 : scan (hit3) (downCost.drop 7) 1 38770322 13174508 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk87 : scan (hit3) (downCost.drop 6) 2 47648538 4296292 = false := by
  change scan (hit3) (8878216 :: downCost.drop 7) 2 47648538 4296292 = false
  exact scan_reassemble (hit3) 8878216 (downCost.drop 7) 2 47648538 4296292
    (by decide) (by decide) down3Chunk85 down3Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk88 : scan (hit3) (downCost.drop 6) 1 39231130 12713700 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk89 : scan (hit3) (downCost.drop 5) 2 47648538 4296292 = false := by
  change scan (hit3) (8417408 :: downCost.drop 6) 2 47648538 4296292 = false
  exact scan_reassemble (hit3) 8417408 (downCost.drop 6) 2 47648538 4296292
    (by decide) (by decide) down3Chunk87 down3Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk90 : scan (hit3) (downCost.drop 5) 1 41713311 10231519 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk91 : scan (hit3) (downCost.drop 4) 2 47648538 4296292 = false := by
  change scan (hit3) (5935227 :: downCost.drop 5) 2 47648538 4296292 = false
  exact scan_reassemble (hit3) 5935227 (downCost.drop 5) 2 47648538 4296292
    (by decide) (by decide) down3Chunk89 down3Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk92 : scan (hit3) (downCost.drop 3) 3 51944830 0 = false := by
  change scan (hit3) (4296292 :: downCost.drop 4) 3 51944830 0 = false
  exact scan_reassemble (hit3) 4296292 (downCost.drop 4) 3 51944830 0
    (by decide) (by decide) down3Chunk56 down3Chunk91

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk93 : scan (hit3) (downCost.drop 21) 2 49406372 2538458 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk94 : scan (hit3) (downCost.drop 21) 1 29874419 22070411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk95 : scan (hit3) (downCost.drop 20) 2 49406372 2538458 = false := by
  change scan (hit3) (19531953 :: downCost.drop 21) 2 49406372 2538458 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 21) 2 49406372 2538458
    (by decide) (by decide) down3Chunk93 down3Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk96 : scan (hit3) (downCost.drop 20) 1 30173938 21770892 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk97 : scan (hit3) (downCost.drop 19) 2 49406372 2538458 = false := by
  change scan (hit3) (19232434 :: downCost.drop 20) 2 49406372 2538458 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 20) 2 49406372 2538458
    (by decide) (by decide) down3Chunk95 down3Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk98 : scan (hit3) (downCost.drop 19) 1 30665391 21279439 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk99 : scan (hit3) (downCost.drop 18) 2 49406372 2538458 = false := by
  change scan (hit3) (18740981 :: downCost.drop 19) 2 49406372 2538458 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 19) 2 49406372 2538458
    (by decide) (by decide) down3Chunk97 down3Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk100 : scan (hit3) (downCost.drop 18) 1 31210727 20734103 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk101 : scan (hit3) (downCost.drop 17) 2 49406372 2538458 = false := by
  change scan (hit3) (18195645 :: downCost.drop 18) 2 49406372 2538458 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 18) 2 49406372 2538458
    (by decide) (by decide) down3Chunk99 down3Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk102 : scan (hit3) (downCost.drop 17) 1 31405133 20539697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk103 : scan (hit3) (downCost.drop 16) 2 49406372 2538458 = false := by
  change scan (hit3) (18001239 :: downCost.drop 17) 2 49406372 2538458 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 17) 2 49406372 2538458
    (by decide) (by decide) down3Chunk101 down3Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk104 : scan (hit3) (downCost.drop 16) 1 32478384 19466446 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk105 : scan (hit3) (downCost.drop 15) 2 49406372 2538458 = false := by
  change scan (hit3) (16927988 :: downCost.drop 16) 2 49406372 2538458 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 16) 2 49406372 2538458
    (by decide) (by decide) down3Chunk103 down3Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk106 : scan (hit3) (downCost.drop 15) 1 32714320 19230510 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk107 : scan (hit3) (downCost.drop 14) 2 49406372 2538458 = false := by
  change scan (hit3) (16692052 :: downCost.drop 15) 2 49406372 2538458 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 15) 2 49406372 2538458
    (by decide) (by decide) down3Chunk105 down3Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk108 : scan (hit3) (downCost.drop 14) 1 33208697 18736133 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk109 : scan (hit3) (downCost.drop 13) 2 49406372 2538458 = false := by
  change scan (hit3) (16197675 :: downCost.drop 14) 2 49406372 2538458 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 14) 2 49406372 2538458
    (by decide) (by decide) down3Chunk107 down3Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk110 : scan (hit3) (downCost.drop 13) 1 33467450 18477380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk111 : scan (hit3) (downCost.drop 12) 2 49406372 2538458 = false := by
  change scan (hit3) (15938922 :: downCost.drop 13) 2 49406372 2538458 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 13) 2 49406372 2538458
    (by decide) (by decide) down3Chunk109 down3Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk112 : scan (hit3) (downCost.drop 12) 1 35191951 16752879 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk113 : scan (hit3) (downCost.drop 11) 2 49406372 2538458 = false := by
  change scan (hit3) (14214421 :: downCost.drop 12) 2 49406372 2538458 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 12) 2 49406372 2538458
    (by decide) (by decide) down3Chunk111 down3Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk114 : scan (hit3) (downCost.drop 11) 1 37237176 14707654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk115 : scan (hit3) (downCost.drop 10) 2 49406372 2538458 = false := by
  change scan (hit3) (12169196 :: downCost.drop 11) 2 49406372 2538458 = false
  exact scan_reassemble (hit3) 12169196 (downCost.drop 11) 2 49406372 2538458
    (by decide) (by decide) down3Chunk113 down3Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk116 : scan (hit3) (downCost.drop 10) 1 37996611 13948219 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk117 : scan (hit3) (downCost.drop 9) 2 49406372 2538458 = false := by
  change scan (hit3) (11409761 :: downCost.drop 10) 2 49406372 2538458 = false
  exact scan_reassemble (hit3) 11409761 (downCost.drop 10) 2 49406372 2538458
    (by decide) (by decide) down3Chunk115 down3Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk118 : scan (hit3) (downCost.drop 9) 1 38391697 13553133 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk119 : scan (hit3) (downCost.drop 8) 2 49406372 2538458 = false := by
  change scan (hit3) (11014675 :: downCost.drop 9) 2 49406372 2538458 = false
  exact scan_reassemble (hit3) 11014675 (downCost.drop 9) 2 49406372 2538458
    (by decide) (by decide) down3Chunk117 down3Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk120 : scan (hit3) (downCost.drop 8) 1 39213518 12731312 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk121 : scan (hit3) (downCost.drop 7) 2 49406372 2538458 = false := by
  change scan (hit3) (10192854 :: downCost.drop 8) 2 49406372 2538458 = false
  exact scan_reassemble (hit3) 10192854 (downCost.drop 8) 2 49406372 2538458
    (by decide) (by decide) down3Chunk119 down3Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk122 : scan (hit3) (downCost.drop 7) 1 40528156 11416674 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk123 : scan (hit3) (downCost.drop 6) 2 49406372 2538458 = false := by
  change scan (hit3) (8878216 :: downCost.drop 7) 2 49406372 2538458 = false
  exact scan_reassemble (hit3) 8878216 (downCost.drop 7) 2 49406372 2538458
    (by decide) (by decide) down3Chunk121 down3Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk124 : scan (hit3) (downCost.drop 6) 1 40988964 10955866 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk125 : scan (hit3) (downCost.drop 5) 2 49406372 2538458 = false := by
  change scan (hit3) (8417408 :: downCost.drop 6) 2 49406372 2538458 = false
  exact scan_reassemble (hit3) 8417408 (downCost.drop 6) 2 49406372 2538458
    (by decide) (by decide) down3Chunk123 down3Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk126 : scan (hit3) (downCost.drop 5) 1 43471145 8473685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk127 : scan (hit3) (downCost.drop 4) 2 49406372 2538458 = false := by
  change scan (hit3) (5935227 :: downCost.drop 5) 2 49406372 2538458 = false
  exact scan_reassemble (hit3) 5935227 (downCost.drop 5) 2 49406372 2538458
    (by decide) (by decide) down3Chunk125 down3Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk128 : scan (hit3) (downCost.drop 4) 1 45110080 6834750 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk129 : scan (hit3) (downCost.drop 3) 2 49406372 2538458 = false := by
  change scan (hit3) (4296292 :: downCost.drop 4) 2 49406372 2538458 = false
  exact scan_reassemble (hit3) 4296292 (downCost.drop 4) 2 49406372 2538458
    (by decide) (by decide) down3Chunk127 down3Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk130 : scan (hit3) (downCost.drop 2) 3 51944830 0 = false := by
  change scan (hit3) (2538458 :: downCost.drop 3) 3 51944830 0 = false
  exact scan_reassemble (hit3) 2538458 (downCost.drop 3) 3 51944830 0
    (by decide) (by decide) down3Chunk92 down3Chunk129

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk131 : scan (hit3) (downCost.drop 21) 2 51288721 656109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk132 : scan (hit3) (downCost.drop 21) 1 31756768 20188062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk133 : scan (hit3) (downCost.drop 20) 2 51288721 656109 = false := by
  change scan (hit3) (19531953 :: downCost.drop 21) 2 51288721 656109 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 21) 2 51288721 656109
    (by decide) (by decide) down3Chunk131 down3Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk134 : scan (hit3) (downCost.drop 20) 1 32056287 19888543 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk135 : scan (hit3) (downCost.drop 19) 2 51288721 656109 = false := by
  change scan (hit3) (19232434 :: downCost.drop 20) 2 51288721 656109 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 20) 2 51288721 656109
    (by decide) (by decide) down3Chunk133 down3Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk136 : scan (hit3) (downCost.drop 19) 1 32547740 19397090 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk137 : scan (hit3) (downCost.drop 18) 2 51288721 656109 = false := by
  change scan (hit3) (18740981 :: downCost.drop 19) 2 51288721 656109 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 19) 2 51288721 656109
    (by decide) (by decide) down3Chunk135 down3Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk138 : scan (hit3) (downCost.drop 18) 1 33093076 18851754 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk139 : scan (hit3) (downCost.drop 17) 2 51288721 656109 = false := by
  change scan (hit3) (18195645 :: downCost.drop 18) 2 51288721 656109 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 18) 2 51288721 656109
    (by decide) (by decide) down3Chunk137 down3Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk140 : scan (hit3) (downCost.drop 17) 1 33287482 18657348 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk141 : scan (hit3) (downCost.drop 16) 2 51288721 656109 = false := by
  change scan (hit3) (18001239 :: downCost.drop 17) 2 51288721 656109 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 17) 2 51288721 656109
    (by decide) (by decide) down3Chunk139 down3Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk142 : scan (hit3) (downCost.drop 16) 1 34360733 17584097 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk143 : scan (hit3) (downCost.drop 15) 2 51288721 656109 = false := by
  change scan (hit3) (16927988 :: downCost.drop 16) 2 51288721 656109 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 16) 2 51288721 656109
    (by decide) (by decide) down3Chunk141 down3Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk144 : scan (hit3) (downCost.drop 15) 1 34596669 17348161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk145 : scan (hit3) (downCost.drop 14) 2 51288721 656109 = false := by
  change scan (hit3) (16692052 :: downCost.drop 15) 2 51288721 656109 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 15) 2 51288721 656109
    (by decide) (by decide) down3Chunk143 down3Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk146 : scan (hit3) (downCost.drop 14) 1 35091046 16853784 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk147 : scan (hit3) (downCost.drop 13) 2 51288721 656109 = false := by
  change scan (hit3) (16197675 :: downCost.drop 14) 2 51288721 656109 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 14) 2 51288721 656109
    (by decide) (by decide) down3Chunk145 down3Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk148 : scan (hit3) (downCost.drop 13) 1 35349799 16595031 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk149 : scan (hit3) (downCost.drop 12) 2 51288721 656109 = false := by
  change scan (hit3) (15938922 :: downCost.drop 13) 2 51288721 656109 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 13) 2 51288721 656109
    (by decide) (by decide) down3Chunk147 down3Chunk148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk150 : scan (hit3) (downCost.drop 12) 1 37074300 14870530 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk151 : scan (hit3) (downCost.drop 11) 2 51288721 656109 = false := by
  change scan (hit3) (14214421 :: downCost.drop 12) 2 51288721 656109 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 12) 2 51288721 656109
    (by decide) (by decide) down3Chunk149 down3Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk152 : scan (hit3) (downCost.drop 11) 1 39119525 12825305 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk153 : scan (hit3) (downCost.drop 10) 2 51288721 656109 = false := by
  change scan (hit3) (12169196 :: downCost.drop 11) 2 51288721 656109 = false
  exact scan_reassemble (hit3) 12169196 (downCost.drop 11) 2 51288721 656109
    (by decide) (by decide) down3Chunk151 down3Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk154 : scan (hit3) (downCost.drop 10) 1 39878960 12065870 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk155 : scan (hit3) (downCost.drop 9) 2 51288721 656109 = false := by
  change scan (hit3) (11409761 :: downCost.drop 10) 2 51288721 656109 = false
  exact scan_reassemble (hit3) 11409761 (downCost.drop 10) 2 51288721 656109
    (by decide) (by decide) down3Chunk153 down3Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk156 : scan (hit3) (downCost.drop 9) 1 40274046 11670784 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk157 : scan (hit3) (downCost.drop 8) 2 51288721 656109 = false := by
  change scan (hit3) (11014675 :: downCost.drop 9) 2 51288721 656109 = false
  exact scan_reassemble (hit3) 11014675 (downCost.drop 9) 2 51288721 656109
    (by decide) (by decide) down3Chunk155 down3Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk158 : scan (hit3) (downCost.drop 8) 1 41095867 10848963 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk159 : scan (hit3) (downCost.drop 7) 2 51288721 656109 = false := by
  change scan (hit3) (10192854 :: downCost.drop 8) 2 51288721 656109 = false
  exact scan_reassemble (hit3) 10192854 (downCost.drop 8) 2 51288721 656109
    (by decide) (by decide) down3Chunk157 down3Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk160 : scan (hit3) (downCost.drop 7) 1 42410505 9534325 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk161 : scan (hit3) (downCost.drop 6) 2 51288721 656109 = false := by
  change scan (hit3) (8878216 :: downCost.drop 7) 2 51288721 656109 = false
  exact scan_reassemble (hit3) 8878216 (downCost.drop 7) 2 51288721 656109
    (by decide) (by decide) down3Chunk159 down3Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk162 : scan (hit3) (downCost.drop 6) 1 42871313 9073517 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk163 : scan (hit3) (downCost.drop 5) 2 51288721 656109 = false := by
  change scan (hit3) (8417408 :: downCost.drop 6) 2 51288721 656109 = false
  exact scan_reassemble (hit3) 8417408 (downCost.drop 6) 2 51288721 656109
    (by decide) (by decide) down3Chunk161 down3Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk164 : scan (hit3) (downCost.drop 5) 1 45353494 6591336 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk165 : scan (hit3) (downCost.drop 4) 2 51288721 656109 = false := by
  change scan (hit3) (5935227 :: downCost.drop 5) 2 51288721 656109 = false
  exact scan_reassemble (hit3) 5935227 (downCost.drop 5) 2 51288721 656109
    (by decide) (by decide) down3Chunk163 down3Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk166 : scan (hit3) (downCost.drop 4) 1 46992429 4952401 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk167 : scan (hit3) (downCost.drop 3) 2 51288721 656109 = false := by
  change scan (hit3) (4296292 :: downCost.drop 4) 2 51288721 656109 = false
  exact scan_reassemble (hit3) 4296292 (downCost.drop 4) 2 51288721 656109
    (by decide) (by decide) down3Chunk165 down3Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk168 : scan (hit3) (downCost.drop 3) 1 48750263 3194567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk169 : scan (hit3) (downCost.drop 2) 2 51288721 656109 = false := by
  change scan (hit3) (2538458 :: downCost.drop 3) 2 51288721 656109 = false
  exact scan_reassemble (hit3) 2538458 (downCost.drop 3) 2 51288721 656109
    (by decide) (by decide) down3Chunk167 down3Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk170 : scan (hit3) (downCost.drop 1) 3 51944830 0 = false := by
  change scan (hit3) (656109 :: downCost.drop 2) 3 51944830 0 = false
  exact scan_reassemble (hit3) 656109 (downCost.drop 2) 3 51944830 0
    (by decide) (by decide) down3Chunk130 down3Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk171 : scan (hit3) (downCost.drop 21) 2 51944830 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk172 : scan (hit3) (downCost.drop 21) 1 32412877 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk173 : scan (hit3) (downCost.drop 20) 2 51944830 0 = false := by
  change scan (hit3) (19531953 :: downCost.drop 21) 2 51944830 0 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 21) 2 51944830 0
    (by decide) (by decide) down3Chunk171 down3Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk174 : scan (hit3) (downCost.drop 20) 1 32712396 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk175 : scan (hit3) (downCost.drop 19) 2 51944830 0 = false := by
  change scan (hit3) (19232434 :: downCost.drop 20) 2 51944830 0 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 20) 2 51944830 0
    (by decide) (by decide) down3Chunk173 down3Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk176 : scan (hit3) (downCost.drop 19) 1 33203849 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk177 : scan (hit3) (downCost.drop 18) 2 51944830 0 = false := by
  change scan (hit3) (18740981 :: downCost.drop 19) 2 51944830 0 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 19) 2 51944830 0
    (by decide) (by decide) down3Chunk175 down3Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk178 : scan (hit3) (downCost.drop 18) 1 33749185 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk179 : scan (hit3) (downCost.drop 17) 2 51944830 0 = false := by
  change scan (hit3) (18195645 :: downCost.drop 18) 2 51944830 0 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 18) 2 51944830 0
    (by decide) (by decide) down3Chunk177 down3Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk180 : scan (hit3) (downCost.drop 17) 1 33943591 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk181 : scan (hit3) (downCost.drop 16) 2 51944830 0 = false := by
  change scan (hit3) (18001239 :: downCost.drop 17) 2 51944830 0 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 17) 2 51944830 0
    (by decide) (by decide) down3Chunk179 down3Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk182 : scan (hit3) (downCost.drop 16) 1 35016842 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk183 : scan (hit3) (downCost.drop 15) 2 51944830 0 = false := by
  change scan (hit3) (16927988 :: downCost.drop 16) 2 51944830 0 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 16) 2 51944830 0
    (by decide) (by decide) down3Chunk181 down3Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk184 : scan (hit3) (downCost.drop 15) 1 35252778 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk185 : scan (hit3) (downCost.drop 14) 2 51944830 0 = false := by
  change scan (hit3) (16692052 :: downCost.drop 15) 2 51944830 0 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 15) 2 51944830 0
    (by decide) (by decide) down3Chunk183 down3Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk186 : scan (hit3) (downCost.drop 14) 1 35747155 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk187 : scan (hit3) (downCost.drop 13) 2 51944830 0 = false := by
  change scan (hit3) (16197675 :: downCost.drop 14) 2 51944830 0 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 14) 2 51944830 0
    (by decide) (by decide) down3Chunk185 down3Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk188 : scan (hit3) (downCost.drop 13) 1 36005908 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk189 : scan (hit3) (downCost.drop 12) 2 51944830 0 = false := by
  change scan (hit3) (15938922 :: downCost.drop 13) 2 51944830 0 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 13) 2 51944830 0
    (by decide) (by decide) down3Chunk187 down3Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk190 : scan (hit3) (downCost.drop 12) 1 37730409 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk191 : scan (hit3) (downCost.drop 11) 2 51944830 0 = false := by
  change scan (hit3) (14214421 :: downCost.drop 12) 2 51944830 0 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 12) 2 51944830 0
    (by decide) (by decide) down3Chunk189 down3Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk192 : scan (hit3) (downCost.drop 11) 1 39775634 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk193 : scan (hit3) (downCost.drop 10) 2 51944830 0 = false := by
  change scan (hit3) (12169196 :: downCost.drop 11) 2 51944830 0 = false
  exact scan_reassemble (hit3) 12169196 (downCost.drop 11) 2 51944830 0
    (by decide) (by decide) down3Chunk191 down3Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk194 : scan (hit3) (downCost.drop 10) 1 40535069 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk195 : scan (hit3) (downCost.drop 9) 2 51944830 0 = false := by
  change scan (hit3) (11409761 :: downCost.drop 10) 2 51944830 0 = false
  exact scan_reassemble (hit3) 11409761 (downCost.drop 10) 2 51944830 0
    (by decide) (by decide) down3Chunk193 down3Chunk194

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk196 : scan (hit3) (downCost.drop 9) 1 40930155 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk197 : scan (hit3) (downCost.drop 8) 2 51944830 0 = false := by
  change scan (hit3) (11014675 :: downCost.drop 9) 2 51944830 0 = false
  exact scan_reassemble (hit3) 11014675 (downCost.drop 9) 2 51944830 0
    (by decide) (by decide) down3Chunk195 down3Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk198 : scan (hit3) (downCost.drop 8) 1 41751976 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk199 : scan (hit3) (downCost.drop 7) 2 51944830 0 = false := by
  change scan (hit3) (10192854 :: downCost.drop 8) 2 51944830 0 = false
  exact scan_reassemble (hit3) 10192854 (downCost.drop 8) 2 51944830 0
    (by decide) (by decide) down3Chunk197 down3Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk200 : scan (hit3) (downCost.drop 7) 1 43066614 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk201 : scan (hit3) (downCost.drop 6) 2 51944830 0 = false := by
  change scan (hit3) (8878216 :: downCost.drop 7) 2 51944830 0 = false
  exact scan_reassemble (hit3) 8878216 (downCost.drop 7) 2 51944830 0
    (by decide) (by decide) down3Chunk199 down3Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk202 : scan (hit3) (downCost.drop 6) 1 43527422 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk203 : scan (hit3) (downCost.drop 5) 2 51944830 0 = false := by
  change scan (hit3) (8417408 :: downCost.drop 6) 2 51944830 0 = false
  exact scan_reassemble (hit3) 8417408 (downCost.drop 6) 2 51944830 0
    (by decide) (by decide) down3Chunk201 down3Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk204 : scan (hit3) (downCost.drop 5) 1 46009603 5935227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk205 : scan (hit3) (downCost.drop 4) 2 51944830 0 = false := by
  change scan (hit3) (5935227 :: downCost.drop 5) 2 51944830 0 = false
  exact scan_reassemble (hit3) 5935227 (downCost.drop 5) 2 51944830 0
    (by decide) (by decide) down3Chunk203 down3Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk206 : scan (hit3) (downCost.drop 4) 1 47648538 4296292 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk207 : scan (hit3) (downCost.drop 3) 2 51944830 0 = false := by
  change scan (hit3) (4296292 :: downCost.drop 4) 2 51944830 0 = false
  exact scan_reassemble (hit3) 4296292 (downCost.drop 4) 2 51944830 0
    (by decide) (by decide) down3Chunk205 down3Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk208 : scan (hit3) (downCost.drop 3) 1 49406372 2538458 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk209 : scan (hit3) (downCost.drop 2) 2 51944830 0 = false := by
  change scan (hit3) (2538458 :: downCost.drop 3) 2 51944830 0 = false
  exact scan_reassemble (hit3) 2538458 (downCost.drop 3) 2 51944830 0
    (by decide) (by decide) down3Chunk207 down3Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk210 : scan (hit3) (downCost.drop 2) 1 51288721 656109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk211 : scan (hit3) (downCost.drop 1) 2 51944830 0 = false := by
  change scan (hit3) (656109 :: downCost.drop 2) 2 51944830 0 = false
  exact scan_reassemble (hit3) 656109 (downCost.drop 2) 2 51944830 0
    (by decide) (by decide) down3Chunk209 down3Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3 : scan (hit3) (downCost.drop 0) 3 51944830 0 = false := by
  change scan (hit3) (0 :: downCost.drop 1) 3 51944830 0 = false
  exact scan_reassemble (hit3) 0 (downCost.drop 1) 3 51944830 0
    (by decide) (by decide) down3Chunk170 down3Chunk211

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=3) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239061468 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239061468 61760186 3 3 3194567 9815356 downCost upCost queries hit3 downOrder upOrder qBound
  · exact floor ([0,656109,2538458] : List ℕ).toFinset downCost.toFinset 3 2538458 3194567
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2057329,3505246,4252781] : List ℕ).toFinset upCost.toFinset 3 4252781 9815356
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up3
  · simpa only [List.drop_zero] using down3
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

set_option maxRecDepth 30000 in
private theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro x y hx hy same lower upper q hq
  have fixed : y.card=3 := by omega
  exact row3 x y hx hy (by omega) fixed hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := SparseExchangePoints.answer
