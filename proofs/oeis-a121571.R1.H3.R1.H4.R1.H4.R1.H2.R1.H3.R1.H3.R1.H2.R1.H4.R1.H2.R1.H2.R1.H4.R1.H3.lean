import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 247478876+99542607 := by decide +kernel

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
private def hit3 (q : ℕ) : Bool := (if q < 37069321 then (if q < 27604059 then (if q < 23156366 then (if q < 21051019 then (if q < 20203295 then (if q < 19742732 then (if q < 19525638 then (if q < 19450070 then (if q < 19223684 then (q == 19090964) else (if q < 19430095 then (q == 19223684) else (q == 19430095))) else (if q < 19480824 then (q == 19450070) else (if q < 19516185 then (q == 19480824) else (q == 19516185)))) else (if q < 19659146 then (if q < 19530868 then (q == 19525638) else (if q < 19591315 then (q == 19530868) else (q == 19591315))) else (if q < 19682689 then (if q < 19664169 then (q == 19659146) else (q == 19664169)) else (if q < 19702958 then (q == 19682689) else (q == 19702958))))) else (if q < 19923999 then (if q < 19861399 then (if q < 19753200 then (q == 19742732) else (if q < 19778428 then (q == 19753200) else (q == 19778428))) else (if q < 19870857 then (q == 19861399) else (if q < 19923298 then (q == 19870857) else (q == 19923298)))) else (if q < 20083731 then (if q < 20008163 then (q == 19923999) else (if q < 20038053 then (q == 20008163) else (q == 20038053))) else (if q < 20117640 then (if q < 20094097 then (q == 20083731) else (q == 20094097)) else (if q < 20198334 then (q == 20117640) else (q == 20198334)))))) else (if q < 20603703 then (if q < 20338850 then (if q < 20297228 then (if q < 20205740 then (q == 20203295) else (if q < 20207570 then (q == 20205740) else (q == 20207570))) else (if q < 20303484 then (q == 20297228) else (if q < 20315373 then (q == 20303484) else (q == 20315373)))) else (if q < 20432191 then (if q < 20339972 then (q == 20338850) else (if q < 20406170 then (q == 20339972) else (q == 20406170))) else (if q < 20525963 then (if q < 20448674 then (q == 20432191) else (q == 20448674)) else (if q < 20528573 then (q == 20525963) else (q == 20528573))))) else (if q < 20749400 then (if q < 20674436 then (if q < 20618392 then (q == 20603703) else (if q < 20671534 then (q == 20618392) else (q == 20671534))) else (if q < 20697979 then (q == 20674436) else (if q < 20698671 then (q == 20697979) else (q == 20698671)))) else (if q < 20935686 then (if q < 20841632 then (q == 20749400) else (if q < 20865175 then (q == 20841632) else (q == 20865175))) else (if q < 21011643 then (if q < 20960914 then (q == 20935686) else (q == 20960914)) else (if q < 21044763 then (q == 21011643) else (q == 21044763))))))) else (if q < 21854020 then (if q < 21522458 then (if q < 21190649 then (if q < 21107063 then (if q < 21087507 then (q == 21051019) else (if q < 21106485 then (q == 21087507) else (q == 21106485))) else (if q < 21130606 then (q == 21107063) else (if q < 21130823 then (q == 21130606) else (q == 21130823)))) else (if q < 21307493 then (if q < 21210722 then (q == 21190649) else (if q < 21266217 then (q == 21210722) else (q == 21266217))) else (if q < 21485970 then (if q < 21351238 then (q == 21307493) else (q == 21351238)) else (if q < 21497859 then (q == 21485970) else (q == 21497859))))) else (if q < 21711059 then (if q < 21631160 then (if q < 21541253 then (q == 21522458) else (if q < 21614677 then (q == 21541253) else (q == 21614677))) else (if q < 21686824 then (q == 21631160) else (if q < 21708449 then (q == 21686824) else (q == 21708449)))) else (if q < 21761788 then (if q < 21720191 then (q == 21711059) else (if q < 21759178 then (q == 21720191) else (q == 21759178))) else (if q < 21797494 then (if q < 21786767 then (q == 21761788) else (q == 21786767)) else (if q < 21837009 then (q == 21797494) else (q == 21837009)))))) else (if q < 22535424 then (if q < 22233505 then (if q < 22066309 then (if q < 21890990 then (q == 21854020) else (if q < 21973880 then (q == 21890990) else (q == 21973880))) else (if q < 22102797 then (q == 22066309) else (if q < 22119451 then (q == 22102797) else (q == 22119451)))) else (if q < 22313092 then (if q < 22269993 then (q == 22233505) else (if q < 22289549 then (q == 22269993) else (q == 22289549))) else (if q < 22399182 then (if q < 22319881 then (q == 22313092) else (q == 22319881)) else (if q < 22489979 then (q == 22399182) else (q == 22489979))))) else (if q < 22661425 then (if q < 22570694 then (if q < 22542758 then (q == 22535424) else (if q < 22545029 then (q == 22542758) else (q == 22545029))) else (if q < 22573139 then (q == 22570694) else (if q < 22638525 then (q == 22573139) else (q == 22638525)))) else (if q < 23019495 then (if q < 22799155 then (q == 22661425) else (if q < 22902677 then (q == 22799155) else (q == 22902677))) else (if q < 23081331 then (if q < 23073476 then (q == 23019495) else (q == 23073476)) else (if q < 23128787 then (q == 23081331) else (q == 23128787)))))))) else (if q < 25248729 then (if q < 24086442 then (if q < 23581668 then (if q < 23301937 then (if q < 23207095 then (if q < 23177713 then (q == 23156366) else (if q < 23206196 then (q == 23177713) else (q == 23206196))) else (if q < 23214632 then (q == 23207095) else (if q < 23294531 then (q == 23214632) else (q == 23294531)))) else (if q < 23408960 then (if q < 23318229 then (q == 23301937) else (if q < 23320674 then (q == 23318229) else (q == 23320674))) else (if q < 23502367 then (if q < 23411570 then (q == 23408960) else (q == 23411570)) else (if q < 23558048 then (q == 23502367) else (q == 23558048))))) else (if q < 23821011 then (if q < 23725244 then (if q < 23653815 then (q == 23581668) else (if q < 23717910 then (q == 23653815) else (q == 23717910))) else (if q < 23735806 then (q == 23725244) else (if q < 23804000 then (q == 23735806) else (q == 23804000)))) else (if q < 23953731 then (if q < 23843911 then (q == 23821011) else (if q < 23876322 then (q == 23843911) else (q == 23876322))) else (if q < 23992946 then (if q < 23990675 then (q == 23953731) else (q == 23990675)) else (if q < 24066243 then (q == 23992946) else (q == 24066243)))))) else (if q < 24680491 then (if q < 24388682 then (if q < 24286872 then (if q < 24093719 then (q == 24086442) else (if q < 24227020 then (q == 24093719) else (q == 24227020))) else (if q < 24305583 then (q == 24286872) else (if q < 24311273 then (q == 24305583) else (q == 24311273)))) else (if q < 24591446 then (if q < 24424250 then (q == 24388682) else (if q < 24486149 then (q == 24424250) else (q == 24486149))) else (if q < 24600904 then (if q < 24594056 then (q == 24591446) else (q == 24594056)) else (if q < 24656948 then (q == 24600904) else (q == 24656948))))) else (if q < 24856877 then (if q < 24768591 then (if q < 24738210 then (q == 24680491) else (if q < 24766146 then (q == 24738210) else (q == 24766146))) else (if q < 24813778 then (q == 24768591) else (if q < 24816388 then (q == 24813778) else (q == 24816388)))) else (if q < 24986486 then (if q < 24918292 then (q == 24856877) else (if q < 24969021 then (q == 24918292) else (q == 24969021))) else (if q < 25136217 then (if q < 25058808 then (q == 24986486) else (q == 25058808)) else (if q < 25173161 then (q == 25136217) else (q == 25173161))))))) else (if q < 26261695 then (if q < 25753500 then (if q < 25404483 then (if q < 25290005 then (if q < 25261522 then (q == 25248729) else (if q < 25268928 then (q == 25261522) else (q == 25268928))) else (if q < 25324239 then (q == 25290005) else (if q < 25401648 then (q == 25324239) else (q == 25401648)))) else (if q < 25469358 then (if q < 25409185 then (q == 25404483) else (if q < 25428026 then (q == 25409185) else (q == 25428026))) else (if q < 25523765 then (if q < 25498537 then (q == 25469358) else (q == 25498537)) else (if q < 25669336 then (q == 25523765) else (q == 25669336))))) else (if q < 26037540 then (if q < 25920696 then (if q < 25819615 then (q == 25753500) else (if q < 25829068 then (q == 25819615) else (q == 25829068))) else (if q < 25996264 then (q == 25920696) else (if q < 25998874 then (q == 25996264) else (q == 25998874)))) else (if q < 26060710 then (if q < 26039363 then (q == 26037540) else (if q < 26048821 then (q == 26039363) else (q == 26048821))) else (if q < 26177528 then (if q < 26085309 then (q == 26060710) else (q == 26085309)) else (if q < 26194011 then (q == 26177528) else (q == 26194011)))))) else (if q < 26832003 then (if q < 26472491 then (if q < 26302393 then (if q < 26271300 then (q == 26261695) else (if q < 26273910 then (q == 26271300) else (q == 26273910))) else (if q < 26416871 then (q == 26302393) else (if q < 26421573 then (q == 26416871) else (q == 26421573)))) else (if q < 26591671 then (if q < 26506725 then (q == 26472491) else (if q < 26584134 then (q == 26506725) else (q == 26584134))) else (if q < 26752104 then (if q < 26618803 then (q == 26591671) else (q == 26618803)) else (if q < 26796356 then (q == 26752104) else (q == 26796356))))) else (if q < 27052830 then (if q < 26875943 then (if q < 26832844 then (q == 26832003) else (if q < 26852400 then (q == 26832844) else (q == 26852400))) else (if q < 27002101 then (q == 26875943) else (if q < 27049928 then (q == 27002101) else (q == 27049928)))) else (if q < 27465528 then (if q < 27220026 then (q == 27052830) else (if q < 27444181 then (q == 27220026) else (q == 27444181))) else (if q < 27485457 then (if q < 27484879 then (q == 27465528) else (q == 27484879)) else (if q < 27582346 then (q == 27485457) else (q == 27582346))))))))) else (if q < 32166910 then (if q < 29885098 then (if q < 28874124 then (if q < 28232414 then (if q < 27864788 then (if q < 27719217 then (if q < 27636327 then (q == 27604059) else (if q < 27718318 then (q == 27636327) else (q == 27718318))) else (if q < 27801289 then (q == 27719217) else (if q < 27858834 then (q == 27801289) else (q == 27858834)))) else (if q < 28023621 then (if q < 27934590 then (q == 27864788) else (if q < 28014489 then (q == 27934590) else (q == 28014489))) else (if q < 28144519 then (if q < 28065218 then (q == 28023621) else (q == 28065218)) else (if q < 28194420 then (q == 28144519) else (q == 28194420))))) else (if q < 28406762 then (if q < 28288095 then (if q < 28269384 then (q == 28232414) else (if q < 28280761 then (q == 28269384) else (q == 28280761))) else (if q < 28383862 then (q == 28288095) else (if q < 28388564 then (q == 28383862) else (q == 28388564)))) else (if q < 28505382 then (if q < 28465853 then (q == 28406762) else (if q < 28497845 then (q == 28465853) else (q == 28497845))) else (if q < 28702612 then (if q < 28667943 then (q == 28505382) else (q == 28667943)) else (if q < 28798994 then (q == 28702612) else (q == 28798994)))))) else (if q < 29481143 then (if q < 29135456 then (if q < 28951533 then (if q < 28900804 then (q == 28874124) else (if q < 28941955 then (q == 28900804) else (q == 28941955))) else (if q < 29016919 then (q == 28951533) else (if q < 29041320 then (q == 29016919) else (q == 29041320)))) else (if q < 29206107 then (if q < 29154297 then (q == 29135456) else (if q < 29156907 then (q == 29154297) else (q == 29156907))) else (if q < 29376906 then (if q < 29306751 then (q == 29206107) else (q == 29306751)) else (if q < 29451870 then (q == 29376906) else (q == 29451870))))) else (if q < 29687868 then (if q < 29621659 then (if q < 29549337 then (q == 29481143) else (if q < 29571050 then (q == 29549337) else (q == 29571050))) else (if q < 29648339 then (q == 29621659) else (if q < 29680331 then (q == 29648339) else (q == 29680331)))) else (if q < 29736012 then (if q < 29699068 then (q == 29687868) else (if q < 29715000 then (q == 29699068) else (q == 29715000))) else (if q < 29811580 then (if q < 29802127 then (q == 29736012) else (q == 29802127)) else (if q < 29831779 then (q == 29811580) else (q == 29831779))))))) else (if q < 31096256 then (if q < 30483547 then (if q < 30124441 then (if q < 30032209 then (if q < 29913770 then (q == 29885098) else (if q < 29981480 then (q == 29913770) else (q == 29981480))) else (if q < 30054286 then (q == 30032209) else (if q < 30107430 then (q == 30054286) else (q == 30107430)))) else (if q < 30317942 then (if q < 30147844 then (q == 30124441) else (if q < 30199405 then (q == 30147844) else (q == 30199405))) else (if q < 30464836 then (if q < 30389872 then (q == 30317942) else (q == 30389872)) else (if q < 30472373 then (q == 30464836) else (q == 30472373))))) else (if q < 30602214 then (if q < 30559115 then (if q < 30489237 then (q == 30483547) else (if q < 30549662 then (q == 30489237) else (q == 30549662))) else (if q < 30561725 then (q == 30559115) else (if q < 30601315 then (q == 30561725) else (q == 30601315)))) else (if q < 30897486 then (if q < 30734616 then (q == 30602214) else (if q < 30814515 then (q == 30734616) else (q == 30814515))) else (if q < 31035342 then (if q < 30984613 then (q == 30897486) else (q == 30984613)) else (if q < 31069576 then (q == 31035342) else (q == 31069576)))))) else (if q < 31647322 then (if q < 31330330 then (if q < 31154522 then (if q < 31119818 then (q == 31096256) else (if q < 31146985 then (q == 31119818) else (q == 31146985))) else (if q < 31236772 then (q == 31154522) else (if q < 31289916 then (q == 31236772) else (q == 31289916)))) else (if q < 31484761 then (if q < 31348850 then (q == 31330330) else (if q < 31482151 then (q == 31348850) else (q == 31482151))) else (if q < 31564952 then (if q < 31562050 then (q == 31484761) else (q == 31562050)) else (if q < 31572358 then (q == 31564952) else (q == 31572358))))) else (if q < 31917102 then (if q < 31732148 then (if q < 31654859 then (q == 31647322) else (if q < 31681991 then (q == 31654859) else (q == 31681991))) else (if q < 31782877 then (q == 31732148) else (if q < 31783801 then (q == 31782877) else (q == 31783801)))) else (if q < 32006133 then (if q < 31997001 then (q == 31917102) else (if q < 31997579 then (q == 31997001) else (q == 31997579))) else (if q < 32047730 then (if q < 32007032 then (q == 32006133) else (q == 32007032)) else (if q < 32114835 then (q == 32047730) else (q == 32114835)))))))) else (if q < 34572814 then (if q < 33463655 then (if q < 32795265 then (if q < 32577340 then (if q < 32364140 then (if q < 32231653 then (q == 32166910) else (if q < 32302304 then (q == 32231653) else (q == 32302304))) else (if q < 32497441 then (q == 32364140) else (if q < 32531336 then (q == 32497441) else (q == 32531336)))) else (if q < 32685124 then (if q < 32664637 then (q == 32577340) else (if q < 32667247 then (q == 32664637) else (q == 32667247))) else (if q < 32753668 then (if q < 32744536 then (q == 32685124) else (q == 32744536)) else (if q < 32781506 then (q == 32753668) else (q == 32781506))))) else (if q < 33086809 then (if q < 32924467 then (if q < 32796767 then (q == 32795265) else (if q < 32864477 then (q == 32796767) else (q == 32864477))) else (if q < 32930068 then (q == 32924467) else (if q < 33009967 then (q == 32930068) else (q == 33009967)))) else (if q < 33230794 then (if q < 33180065 then (q == 33086809) else (if q < 33188619 then (q == 33180065) else (q == 33188619))) else (if q < 33414139 then (if q < 33297321 then (q == 33230794) else (q == 33297321)) else (if q < 33432659 then (q == 33414139) else (q == 33432659)))))) else (if q < 34112554 then (if q < 33936154 then (if q < 33697512 then (if q < 33529041 then (q == 33463655) else (if q < 33604171 then (q == 33529041) else (q == 33604171))) else (if q < 33768958 then (q == 33697512) else (if q < 33867610 then (q == 33768958) else (q == 33867610)))) else (if q < 33979253 then (if q < 33939757 then (q == 33936154) else (if q < 33963992 then (q == 33939757) else (q == 33963992))) else (if q < 34089942 then (if q < 34014721 then (q == 33979253) else (q == 34014721)) else (if q < 34106953 then (q == 34089942) else (q == 34106953))))) else (if q < 34243182 then (if q < 34198644 then (if q < 34133901 then (q == 34112554) else (if q < 34192453 then (q == 34133901) else (q == 34192453))) else (if q < 34201585 then (q == 34198644) else (if q < 34211190 then (q == 34201585) else (q == 34211190)))) else (if q < 34372384 then (if q < 34250719 then (q == 34243182) else (if q < 34269295 then (q == 34250719) else (q == 34269295))) else (if q < 34447949 then (if q < 34445047 then (q == 34372384) else (q == 34445047)) else (if q < 34544331 then (q == 34447949) else (q == 34544331))))))) else (if q < 35799623 then (if q < 35119919 then (if q < 34837477 then (if q < 34691994 then (if q < 34615145 then (q == 34572814) else (if q < 34687292 then (q == 34615145) else (q == 34687292))) else (if q < 34711527 then (q == 34691994) else (if q < 34762256 then (q == 34711527) else (q == 34762256)))) else (if q < 34880793 then (if q < 34879998 then (q == 34837477) else (if q < 34880576 then (q == 34879998) else (q == 34880576))) else (if q < 35052088 then (if q < 34976958 then (q == 34880793) else (q == 34976958)) else (if q < 35102330 then (q == 35052088) else (q == 35102330))))) else (if q < 35460337 then (if q < 35320349 then (if q < 35211032 then (q == 35119919) else (if q < 35272428 then (q == 35211032) else (q == 35272428))) else (if q < 35381130 then (q == 35320349) else (if q < 35384071 then (q == 35381130) else (q == 35384071)))) else (if q < 35627533 then (if q < 35547464 then (q == 35460337) else (if q < 35554870 then (q == 35547464) else (q == 35554870))) else (if q < 35664503 then (if q < 35659107 then (q == 35627533) else (q == 35659107)) else (if q < 35755300 then (q == 35664503) else (q == 35755300)))))) else (if q < 36285394 then (if q < 36019963 then (if q < 35874480 then (if q < 35849865 then (q == 35799623) else (if q < 35852767 then (q == 35849865) else (q == 35852767))) else (if q < 35892964 then (q == 35874480) else (if q < 35893181 then (q == 35892964) else (q == 35893181)))) else (if q < 36159444 then (if q < 36063062 then (q == 36019963) else (if q < 36135209 then (q == 36063062) else (q == 36135209))) else (if q < 36217710 then (if q < 36210173 then (q == 36159444) else (q == 36210173)) else (if q < 36284816 then (q == 36217710) else (q == 36284816))))) else (if q < 36502835 then (if q < 36346652 then (if q < 36294999 then (q == 36285394) else (if q < 36302405 then (q == 36294999) else (q == 36302405))) else (if q < 36412038 then (if q < 36393518 then (q == 36346652) else (q == 36393518)) else (if q < 36479953 then (q == 36412038) else (q == 36479953)))) else (if q < 36775803 then (if q < 36559852 then (q == 36502835) else (if q < 36768266 then (q == 36559852) else (q == 36768266))) else (if q < 36865155 then (if q < 36846989 then (q == 36775803) else (q == 36846989)) else (if q < 37032351 then (q == 36865155) else (q == 37032351)))))))))) else (if q < 50733201 then (if q < 43372751 then (if q < 40318151 then (if q < 38669804 then (if q < 37816856 then (if q < 37307387 then (if q < 37227488 then (if q < 37075450 then (q == 37069321) else (if q < 37094187 then (q == 37075450) else (q == 37094187))) else (if q < 37230098 then (q == 37227488) else (if q < 37297782 then (q == 37230098) else (q == 37297782)))) else (if q < 37594524 then (if q < 37427328 then (q == 37307387) else (if q < 37467880 then (q == 37427328) else (q == 37467880))) else (if q < 37751470 then (if q < 37742916 then (q == 37594524) else (q == 37742916)) else (if q < 37788191 then (q == 37751470) else (q == 37788191))))) else (if q < 38251807 then (if q < 37950752 then (if q < 37859955 then (q == 37816856) else (if q < 37860172 then (q == 37859955) else (q == 37860172))) else (if q < 37958289 then (q == 37950752) else (if q < 37976990 then (q == 37958289) else (q == 37976990)))) else (if q < 38480268 then (if q < 38418265 then (q == 38251807) else (if q < 38430461 then (q == 38418265) else (q == 38430461))) else (if q < 38526843 then (if q < 38499005 then (q == 38480268) else (q == 38499005)) else (if q < 38542104 then (q == 38526843) else (q == 38542104)))))) else (if q < 39422041 then (if q < 38999342 then (if q < 38755304 then (if q < 38674506 then (q == 38669804) else (if q < 38675405 then (q == 38674506) else (q == 38675405))) else (if q < 38832146 then (q == 38755304) else (if q < 38970677 then (q == 38832146) else (q == 38970677)))) else (if q < 39177996 then (if q < 39042441 then (q == 38999342) else (if q < 39084936 then (q == 39042441) else (q == 39084936))) else (if q < 39274378 then (if q < 39264773 then (q == 39177996) else (q == 39264773)) else (if q < 39302861 then (q == 39274378) else (q == 39302861))))) else (if q < 39856992 then (if q < 39755182 then (if q < 39442849 then (q == 39422041) else (if q < 39600751 then (q == 39442849) else (q == 39600751))) else (if q < 39832471 then (q == 39755182) else (if q < 39835279 then (q == 39832471) else (q == 39835279)))) else (if q < 40117721 then (if q < 39943981 then (q == 39856992) else (if q < 39946922 then (q == 39943981) else (q == 39946922))) else (if q < 40190384 then (if q < 40171543 then (q == 40117721) else (q == 40171543)) else (if q < 40267422 then (q == 40190384) else (q == 40267422))))))) else (if q < 41684560 then (if q < 40869958 then (if q < 40604527 then (if q < 40485347 then (if q < 40437331 then (q == 40318151) else (if q < 40447259 then (q == 40437331) else (q == 40447259))) else (if q < 40502074 then (q == 40485347) else (if q < 40582814 then (q == 40502074) else (q == 40582814)))) else (if q < 40750778 then (if q < 40625913 then (q == 40604527) else (if q < 40722295 then (q == 40625913) else (q == 40722295))) else (if q < 40847667 then (if q < 40758315 then (q == 40750778) else (q == 40758315)) else (if q < 40865256 then (q == 40847667) else (q == 40865256))))) else (if q < 41354029 then (if q < 41014957 then (if q < 40937668 then (q == 40869958) else (if q < 40956369 then (q == 40937668) else (q == 40956369))) else (if q < 41065686 then (q == 41014957) else (if q < 41280388 then (q == 41065686) else (q == 41280388)))) else (if q < 41505850 then (if q < 41409840 then (q == 41354029) else (if q < 41498313 then (q == 41409840) else (q == 41498313))) else (if q < 41595202 then (if q < 41514462 then (q == 41505850) else (q == 41514462)) else (if q < 41638301 then (q == 41595202) else (q == 41638301)))))) else (if q < 42521140 then (if q < 42052444 then (if q < 41940801 then (if q < 41770703 then (q == 41684560) else (if q < 41933264 then (q == 41770703) else (q == 41933264))) else (if q < 41967933 then (q == 41940801) else (if q < 42030731 then (q == 41967933) else (q == 42030731)))) else (if q < 42400777 then (if q < 42138534 then (q == 42052444) else (if q < 42157375 then (q == 42138534) else (q == 42157375))) else (if q < 42513603 then (if q < 42462874 then (q == 42400777) else (q == 42462874)) else (if q < 42518238 then (q == 42513603) else (q == 42518238))))) else (if q < 42953189 then (if q < 42696948 then (if q < 42680799 then (q == 42521140) else (if q < 42688336 then (q == 42680799) else (q == 42688336))) else (if q < 42715468 then (q == 42696948) else (if q < 42814658 then (q == 42715468) else (q == 42814658)))) else (if q < 43148312 then (if q < 42953767 then (q == 42953189) else (if q < 43043119 then (q == 42953767) else (q == 43043119))) else (if q < 43150922 then (if q < 43150419 then (q == 43148312) else (q == 43150419)) else (if q < 43321020 then (q == 43150922) else (q == 43321020)))))))) else (if q < 46615295 then (if q < 45010110 then (if q < 44163385 then (if q < 43700724 then (if q < 43562193 then (if q < 43481453 then (q == 43372751) else (if q < 43533528 then (q == 43481453) else (q == 43533528))) else (if q < 43583263 then (q == 43562193) else (if q < 43605292 then (q == 43583263) else (q == 43605292)))) else (if q < 43897954 then (if q < 43737694 then (q == 43700724) else (if q < 43814983 then (q == 43737694) else (q == 43814983))) else (if q < 44120286 then (if q < 43966155 then (q == 43897954) else (q == 43966155)) else (if q < 44136253 then (q == 44120286) else (q == 44136253))))) else (if q < 44485229 then (if q < 44333408 then (if q < 44163602 then (q == 44163385) else (if q < 44330798 then (q == 44163602) else (q == 44330798))) else (if q < 44419843 then (q == 44333408) else (if q < 44484586 then (q == 44419843) else (q == 44484586)))) else (if q < 44663939 then (if q < 44555237 then (q == 44485229) else (if q < 44596229 then (q == 44555237) else (q == 44596229))) else (if q < 44920180 then (if q < 44830273 then (q == 44663939) else (q == 44830273)) else (if q < 44997469 then (q == 44920180) else (q == 44997469)))))) else (if q < 45667072 then (if q < 45262900 then (if q < 45167378 then (if q < 45048198 then (q == 45010110) else (if q < 45148641 then (q == 45048198) else (q == 45148641))) else (if q < 45232121 then (q == 45167378) else (if q < 45234731 then (q == 45232121) else (q == 45234731)))) else (if q < 45496974 then (if q < 45302772 then (q == 45262900) else (if q < 45345871 then (q == 45302772) else (q == 45345871))) else (if q < 45568203 then (if q < 45500519 then (q == 45496974) else (q == 45500519)) else (if q < 45577808 then (q == 45568203) else (q == 45577808))))) else (if q < 46244509 then (if q < 45916880 then (if q < 45667715 then (q == 45667072) else (if q < 45778715 then (q == 45667715) else (q == 45778715))) else (if q < 45933146 then (q == 45916880) else (if q < 46010435 then (q == 45933146) else (q == 46010435)))) else (if q < 46417217 then (if q < 46247411 then (q == 46244509) else (if q < 46414607 then (q == 46247411) else (q == 46414607))) else (if q < 46496115 then (if q < 46445386 then (q == 46417217) else (q == 46445386)) else (if q < 46503652 then (q == 46496115) else (q == 46503652))))))) else (if q < 48646451 then (if q < 47516040 then (if q < 47115632 then (if q < 46697980 then (if q < 46679460 then (q == 46615295) else (if q < 46680038 then (q == 46679460) else (q == 46680038))) else (if q < 46750689 then (q == 46697980) else (if q < 47025725 then (q == 46750689) else (q == 47025725)))) else (if q < 47251187 then (if q < 47192921 then (q == 47115632) else (if q < 47243650 then (q == 47192921) else (q == 47243650))) else (if q < 47426995 then (if q < 47259799 then (q == 47251187) else (q == 47259799)) else (if q < 47463965 then (q == 47426995) else (q == 47463965))))) else (if q < 48102798 then (if q < 47862524 then (if q < 47692426 then (q == 47516040) else (if q < 47713270 then (q == 47692426) else (q == 47713270))) else (if q < 47880466 then (q == 47862524) else (if q < 47883871 then (q == 47880466) else (q == 47883871)))) else (if q < 48211500 then (if q < 48145897 then (q == 48102798) else (if q < 48146114 then (q == 48145897) else (q == 48146114))) else (if q < 48441964 then (if q < 48263575 then (q == 48211500) else (q == 48263575)) else (if q < 48460805 then (q == 48441964) else (q == 48460805)))))) else (if q < 49550715 then (if q < 49118088 then (if q < 48893432 then (if q < 48699104 then (q == 48646451) else (if q < 48874912 then (q == 48699104) else (q == 48874912))) else (if q < 48893649 then (q == 48893432) else (if q < 48896259 then (q == 48893649) else (q == 48896259)))) else (if q < 49328383 then (if q < 49226790 then (q == 49118088) else (if q < 49285284 then (q == 49226790) else (q == 49285284))) else (if q < 49454352 then (if q < 49393986 then (q == 49328383) else (q == 49393986)) else (if q < 49483031 then (q == 49454352) else (q == 49483031))))) else (if q < 50041124 then (if q < 49659417 then (if q < 49560320 then (q == 49550715) else (if q < 49624450 then (q == 49560320) else (q == 49624450))) else (if q < 49865623 then (if q < 49711492 then (q == 49659417) else (q == 49711492)) else (if q < 49908722 then (q == 49865623) else (q == 49908722)))) else (if q < 50230566 then (if q < 50075918 then (q == 50041124) else (if q < 50229923 then (q == 50075918) else (q == 50229923))) else (if q < 50341566 then (if q < 50298250 then (q == 50230566) else (q == 50298250)) else (if q < 50636838 then (q == 50341566) else (q == 50636838))))))))) else (if q < 61149192 then (if q < 55700026 then (if q < 53437763 then (if q < 51755772 then (if q < 51223610 then (if q < 50977458 then (if q < 50788659 then (q == 50733201) else (if q < 50841903 then (q == 50788659) else (q == 50841903))) else (if q < 50980068 then (q == 50977458) else (if q < 51008237 then (q == 50980068) else (q == 51008237)))) else (if q < 51421343 then (if q < 51242311 then (q == 51223610) else (if q < 51313540 then (q == 51242311) else (q == 51313540))) else (if q < 51538161 then (if q < 51480736 then (q == 51421343) else (q == 51480736)) else (if q < 51678483 then (q == 51538161) else (q == 51678483))))) else (if q < 52443317 then (if q < 52236576 then (if q < 51971145 then (q == 51755772) else (if q < 51989846 then (q == 51971145) else (q == 51989846))) else (if q < 52424476 then (q == 52236576) else (if q < 52425375 then (q == 52424476) else (q == 52425375)))) else (if q < 53172011 then (if q < 52603829 then (q == 52443317) else (if q < 52720647 then (q == 52603829) else (q == 52720647))) else (if q < 53419062 then (if q < 53209302 then (q == 53172011) else (q == 53209302)) else (if q < 53436864 then (q == 53419062) else (q == 53436864)))))) else (if q < 54619928 then (if q < 53956837 then (if q < 53767395 then (if q < 53505152 then (q == 53437763) else (if q < 53606962 then (q == 53505152) else (q == 53606962))) else (if q < 53848135 then (q == 53767395) else (if q < 53891234 then (q == 53848135) else (q == 53891234)))) else (if q < 54354497 then (if q < 54184399 then (q == 53956837) else (if q < 54187301 then (q == 54184399) else (q == 54187301))) else (if q < 54517540 then (if q < 54514930 then (q == 54354497) else (q == 54514930)) else (if q < 54619350 then (q == 54517540) else (q == 54619350))))) else (if q < 55296052 then (if q < 54771171 then (if q < 54638769 then (q == 54619928) else (if q < 54687638 then (q == 54638769) else (q == 54687638))) else (if q < 54949881 then (q == 54771171) else (if q < 55199689 then (q == 54949881) else (q == 55199689)))) else (if q < 55404754 then (if q < 55366885 then (q == 55296052) else (if q < 55403855 then (q == 55366885) else (q == 55403855))) else (if q < 55632316 then (if q < 55520673 then (q == 55404754) else (q == 55520673)) else (if q < 55697416 then (q == 55632316) else (q == 55697416))))))) else (if q < 58235199 then (if q < 56966623 then (if q < 56151390 then (if q < 55953657 then (if q < 55786461 then (q == 55700026) else (if q < 55802414 then (q == 55786461) else (q == 55802414))) else (if q < 55962847 then (q == 55953657) else (if q < 56043587 then (q == 55962847) else (q == 56043587)))) else (if q < 56533996 then (if q < 56219088 then (q == 56151390) else (if q < 56268208 then (q == 56219088) else (q == 56268208))) else (if q < 56703159 then (if q < 56586341 then (q == 56533996) else (q == 56586341)) else (if q < 56814802 then (q == 56703159) else (q == 56814802))))) else (if q < 57450694 then (if q < 57283498 then (if q < 57145333 then (q == 56966623) else (if q < 57166680 then (q == 57145333) else (q == 57166680))) else (if q < 57333876 then (q == 57283498) else (if q < 57401574 then (q == 57333876) else (q == 57401574)))) else (if q < 57716125 then (if q < 57487664 then (q == 57450694) else (if q < 57599307 then (q == 57487664) else (q == 57599307))) else (if q < 58149109 then (if q < 57981913 then (q == 57716125) else (q == 57981913)) else (if q < 58169813 then (q == 58149109) else (q == 58169813)))))) else (if q < 59682538 then (if q < 58917348 then (if q < 58670150 then (if q < 58497442 then (q == 58235199) else (if q < 58500052 then (q == 58497442) else (q == 58500052))) else (if q < 58781793 then (q == 58670150) else (if q < 58898611 then (q == 58781793) else (q == 58898611)))) else (if q < 59250489 then (if q < 59182201 then (q == 58917348) else (if q < 59247587 then (q == 59182201) else (q == 59247587))) else (if q < 59512732 then (if q < 59417685 then (q == 59250489) else (q == 59417685)) else (if q < 59679928 then (q == 59512732) else (q == 59679928))))) else (if q < 60365265 then (if q < 59945359 then (if q < 59683116 then (q == 59682538) else (if q < 59929736 then (q == 59683116) else (q == 59929736))) else (if q < 60260267 then (q == 59945359) else (if q < 60262877 then (q == 60260267) else (q == 60262877)))) else (if q < 60692894 then (if q < 60430073 then (q == 60365265) else (if q < 60516508 then (q == 60430073) else (q == 60516508))) else (if q < 60865602 then (if q < 60695504 then (q == 60692894) else (q == 60695504)) else (if q < 61127845 then (q == 60865602) else (q == 61127845)))))))) else (if q < 69533529 then (if q < 65085223 then (if q < 63233001 then (if q < 61877990 then (if q < 61707285 then (if q < 61266010 then (q == 61149192) else (if q < 61377653 then (q == 61266010) else (q == 61377653))) else (if q < 61708184 then (q == 61707285) else (if q < 61875380 then (q == 61708184) else (q == 61875380)))) else (if q < 62013545 then (if q < 61896727 then (q == 61877990) else (if q < 61964425 then (q == 61896727) else (q == 61964425))) else (if q < 62711960 then (if q < 62454820 then (q == 62013545) else (q == 62454820)) else (if q < 62889771 then (q == 62711960) else (q == 62889771))))) else (if q < 63980536 then (if q < 63637306 then (if q < 63344644 then (q == 63233001) else (if q < 63461462 then (q == 63344644) else (q == 63461462))) else (if q < 63791094 then (q == 63637306) else (if q < 63902737 then (q == 63791094) else (q == 63902737)))) else (if q < 64538629 then (if q < 64242779 then (q == 63980536) else (if q < 64245389 then (q == 64242779) else (q == 64245389))) else (if q < 64973580 then (if q < 64803482 then (q == 64538629) else (q == 64803482)) else (if q < 64992924 then (q == 64973580) else (q == 64992924)))))) else (if q < 67169032 then (if q < 65986546 then (if q < 65690696 then (if q < 65428453 then (q == 65085223) else (if q < 65551017 then (q == 65428453) else (q == 65551017))) else (if q < 65721115 then (q == 65690696) else (if q < 65985968 then (q == 65721115) else (q == 65985968)))) else (if q < 66440841 then (if q < 66437332 then (q == 65986546) else (if q < 66438231 then (q == 66437332) else (q == 66438231))) else (if q < 66770473 then (if q < 66733503 then (q == 66440841) else (q == 66733503)) else (if q < 66998934 then (q == 66770473) else (q == 66998934))))) else (if q < 68181420 then (if q < 67619818 then (if q < 67452622 then (q == 67169032) else (if q < 67518008 then (q == 67452622) else (q == 67518008))) else (if q < 67885249 then (q == 67619818) else (if q < 67952959 then (q == 67885249) else (q == 67952959)))) else (if q < 68632784 then (if q < 68200157 then (q == 68181420) else (if q < 68521141 then (q == 68200157) else (q == 68521141))) else (if q < 68965925 then (if q < 68700494 then (q == 68632784) else (q == 68700494)) else (if q < 69067735 then (q == 68965925) else (q == 69067735))))))) else (if q < 73630586 then (if q < 71296354 then (if q < 70148411 then (if q < 69703627 then (if q < 69536431 then (q == 69533529) else (if q < 69648074 then (q == 69536431) else (q == 69648074))) else (if q < 69815270 then (q == 69703627) else (if q < 69969058 then (q == 69815270) else (q == 69969058)))) else (if q < 70716015 then (if q < 70283966 then (q == 70148411) else (if q < 70548819 then (q == 70283966) else (q == 70548819))) else (if q < 70981446 then (if q < 70716593 then (q == 70716015) else (q == 70716593)) else (if q < 71151544 then (q == 70981446) else (q == 71151544))))) else (if q < 72182669 then (if q < 71731883 then (if q < 71500520 then (q == 71296354) else (if q < 71728981 then (q == 71500520) else (q == 71728981))) else (if q < 71899079 then (q == 71731883) else (if q < 72163932 then (q == 71899079) else (q == 72163932)))) else (if q < 72744271 then (if q < 72515810 then (q == 72182669) else (if q < 72683006 then (q == 72515810) else (q == 72683006))) else (if q < 72948437 then (if q < 72911467 then (q == 72744271) else (q == 72911467)) else (if q < 73263345 then (q == 72948437) else (q == 73263345)))))) else (if q < 77803950 then (if q < 74878458 then (if q < 74266478 then (if q < 73695972 then (q == 73630586) else (if q < 74130923 then (q == 73695972) else (q == 74130923))) else (if q < 74378121 then (q == 74266478) else (if q < 74711262 then (q == 74378121) else (q == 74711262)))) else (if q < 76461930 then (if q < 75278866 then (q == 74878458) else (if q < 75714395 then (q == 75278866) else (q == 75714395))) else (if q < 77245857 then (if q < 76726783 then (q == 76461930) else (q == 76726783)) else (if q < 77474318 then (q == 77245857) else (q == 77474318))))) else (if q < 81181888 then (if q < 79251867 then (if q < 78693774 then (q == 77803950) else (if q < 78986436 then (q == 78693774) else (q == 78986436))) else (if q < 79999402 then (if q < 79441309 then (q == 79251867) else (q == 79441309)) else (if q < 80434353 then (q == 79999402) else (q == 80434353)))) else (if q < 84997204 then (if q < 83549287 then (q == 81181888) else (if q < 83981914 then (q == 83549287) else (q == 83981914))) else (if q < 85744739 then (if q < 85164400 then (q == 84997204) else (q == 85164400)) else (if q < 89727251 then (q == 85744739) else (q == 89727251)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up3 : scan (rejectedDemand queries 247478876 19071070 hit3) (upCost.drop 0) 3 80471537 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk0 : scan (hit3) (downCost.drop 15) 2 89727251 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk1 : scan (hit3) (downCost.drop 15) 1 70195298 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk2 : scan (hit3) (downCost.drop 14) 2 89727251 0 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 89727251 0 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 89727251 0
    (by decide) (by decide) down3Chunk0 down3Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk3 : scan (hit3) (downCost.drop 14) 1 70494817 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk4 : scan (hit3) (downCost.drop 13) 2 89727251 0 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 89727251 0 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 89727251 0
    (by decide) (by decide) down3Chunk2 down3Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk5 : scan (hit3) (downCost.drop 13) 1 70986270 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk6 : scan (hit3) (downCost.drop 12) 2 89727251 0 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 89727251 0 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 89727251 0
    (by decide) (by decide) down3Chunk4 down3Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk7 : scan (hit3) (downCost.drop 12) 1 71531606 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk8 : scan (hit3) (downCost.drop 11) 2 89727251 0 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 89727251 0 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 89727251 0
    (by decide) (by decide) down3Chunk6 down3Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk9 : scan (hit3) (downCost.drop 11) 1 71726012 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk10 : scan (hit3) (downCost.drop 10) 2 89727251 0 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 2 89727251 0 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 2 89727251 0
    (by decide) (by decide) down3Chunk8 down3Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk11 : scan (hit3) (downCost.drop 10) 1 72799263 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk12 : scan (hit3) (downCost.drop 9) 2 89727251 0 = false := by
  change scan (hit3) (16927988 :: downCost.drop 10) 2 89727251 0 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 10) 2 89727251 0
    (by decide) (by decide) down3Chunk10 down3Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk13 : scan (hit3) (downCost.drop 9) 1 73035199 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk14 : scan (hit3) (downCost.drop 8) 2 89727251 0 = false := by
  change scan (hit3) (16692052 :: downCost.drop 9) 2 89727251 0 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 9) 2 89727251 0
    (by decide) (by decide) down3Chunk12 down3Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk15 : scan (hit3) (downCost.drop 8) 1 73529576 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk16 : scan (hit3) (downCost.drop 7) 2 89727251 0 = false := by
  change scan (hit3) (16197675 :: downCost.drop 8) 2 89727251 0 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 8) 2 89727251 0
    (by decide) (by decide) down3Chunk14 down3Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk17 : scan (hit3) (downCost.drop 7) 1 73788329 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk18 : scan (hit3) (downCost.drop 6) 2 89727251 0 = false := by
  change scan (hit3) (15938922 :: downCost.drop 7) 2 89727251 0 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 7) 2 89727251 0
    (by decide) (by decide) down3Chunk16 down3Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk19 : scan (hit3) (downCost.drop 6) 1 75512830 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk20 : scan (hit3) (downCost.drop 5) 2 89727251 0 = false := by
  change scan (hit3) (14214421 :: downCost.drop 6) 2 89727251 0 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 6) 2 89727251 0
    (by decide) (by decide) down3Chunk18 down3Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk21 : scan (hit3) (downCost.drop 5) 1 77558055 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk22 : scan (hit3) (downCost.drop 4) 2 89727251 0 = false := by
  change scan (hit3) (12169196 :: downCost.drop 5) 2 89727251 0 = false
  exact scan_reassemble (hit3) 12169196 (downCost.drop 5) 2 89727251 0
    (by decide) (by decide) down3Chunk20 down3Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk23 : scan (hit3) (downCost.drop 4) 1 78317490 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk24 : scan (hit3) (downCost.drop 3) 2 89727251 0 = false := by
  change scan (hit3) (11409761 :: downCost.drop 4) 2 89727251 0 = false
  exact scan_reassemble (hit3) 11409761 (downCost.drop 4) 2 89727251 0
    (by decide) (by decide) down3Chunk22 down3Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk25 : scan (hit3) (downCost.drop 3) 1 78712576 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk26 : scan (hit3) (downCost.drop 2) 2 89727251 0 = false := by
  change scan (hit3) (11014675 :: downCost.drop 3) 2 89727251 0 = false
  exact scan_reassemble (hit3) 11014675 (downCost.drop 3) 2 89727251 0
    (by decide) (by decide) down3Chunk24 down3Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk27 : scan (hit3) (downCost.drop 2) 1 79534397 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk28 : scan (hit3) (downCost.drop 1) 2 89727251 0 = false := by
  change scan (hit3) (10192854 :: downCost.drop 2) 2 89727251 0 = false
  exact scan_reassemble (hit3) 10192854 (downCost.drop 2) 2 89727251 0
    (by decide) (by decide) down3Chunk26 down3Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk29 : scan (hit3) (downCost.drop 1) 1 80849035 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3 : scan (hit3) (downCost.drop 0) 2 89727251 0 = false := by
  change scan (hit3) (8878216 :: downCost.drop 1) 2 89727251 0 = false
  exact scan_reassemble (hit3) 8878216 (downCost.drop 1) 2 89727251 0
    (by decide) (by decide) down3Chunk28 down3Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=3) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 247478876 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 247478876 99542607 2 3 19071070 9815356 downCost upCost queries hit3 downOrder upOrder qBound
  · exact floor ([8878216,10192854] : List ℕ).toFinset downCost.toFinset 2 10192854 19071070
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
set_option maxHeartbeats 0 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=3 := by omega
  exact row3 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H3 := SparseExchangePoints.answer
