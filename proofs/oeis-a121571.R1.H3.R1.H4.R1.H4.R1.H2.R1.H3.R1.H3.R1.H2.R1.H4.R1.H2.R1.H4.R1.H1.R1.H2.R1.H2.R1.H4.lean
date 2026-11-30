import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def queries : List ℕ := [341276146,342458632,347021483]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 244013869+103007614 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 40717090 then (if q < 36323307 then (if q < 34297953 then (if q < 33495171 then (if q < 33113464 then (if q < 33004762 then (if q < 32783225 then (if q < 32782430 then (q == 32680837) else (q == 32782430)) else (if q < 32785835 then (q == 32783225) else (if q < 32937078 then (q == 32785835) else (q == 32937078)))) else (if q < 33029377 then (if q < 33007664 then (q == 33004762) else (q == 33007664)) else (if q < 33048078 then (q == 33029377) else (if q < 33078497 then (q == 33048078) else (q == 33078497))))) else (if q < 33283562 then (if q < 33116366 then (if q < 33115467 then (q == 33113464) else (q == 33115467)) else (if q < 33134308 then (q == 33116366) else (if q < 33174860 then (q == 33134308) else (q == 33174860)))) else (if q < 33362769 then (if q < 33343928 then (q == 33283562) else (q == 33343928)) else (if q < 33372607 then (q == 33362769) else (if q < 33449896 then (q == 33372607) else (q == 33449896)))))) else (if q < 33863002 then (if q < 33665269 then (if q < 33566935 then (if q < 33548415 then (q == 33495171) else (q == 33548415)) else (if q < 33567152 then (q == 33566935) else (if q < 33657732 then (q == 33567152) else (q == 33657732)))) else (if q < 33755199 then (if q < 33683970 then (q == 33665269) else (q == 33683970)) else (if q < 33776912 then (q == 33755199) else (if q < 33795613 then (q == 33776912) else (q == 33795613))))) else (if q < 34127855 then (if q < 34020052 then (if q < 33930700 then (q == 33863002) else (q == 33930700)) else (if q < 34120142 then (q == 34020052) else (if q < 34125245 then (q == 34120142) else (q == 34125245)))) else (if q < 34187248 then (if q < 34128754 then (q == 34127855) else (q == 34128754)) else (if q < 34249084 then (q == 34187248) else (if q < 34295950 then (q == 34249084) else (q == 34295950))))))) else (if q < 35310341 then (if q < 34767587 then (if q < 34539126 then (if q < 34384995 then (if q < 34382385 then (q == 34297953) else (q == 34382385)) else (if q < 34462284 then (q == 34384995) else (if q < 34526414 then (q == 34462284) else (q == 34526414)))) else (if q < 34677657 then (if q < 34582225 then (q == 34539126) else (q == 34582225)) else (if q < 34678235 then (q == 34677657) else (if q < 34749421 then (q == 34678235) else (q == 34749421))))) else (if q < 35045488 then (if q < 34943088 then (if q < 34875390 then (q == 34767587) else (q == 34875390)) else (if q < 34971753 then (q == 34943088) else (if q < 35015069 then (q == 34971753) else (q == 35015069)))) else (if q < 35131887 then (if q < 35113186 then (q == 35045488) else (q == 35113186)) else (if q < 35132530 then (q == 35131887) else (if q < 35307731 then (q == 35132530) else (q == 35307731)))))) else (if q < 35878523 then (if q < 35650961 then (if q < 35329760 then (if q < 35310919 then (q == 35310341) else (q == 35310919)) else (if q < 35462162 then (q == 35329760) else (if q < 35573162 then (q == 35462162) else (q == 35573162)))) else (if q < 35690623 then (if q < 35653902 then (q == 35650961) else (q == 35653902)) else (if q < 35762604 then (q == 35690623) else (if q < 35860721 then (q == 35762604) else (q == 35860721))))) else (if q < 36144311 then (if q < 35987043 then (if q < 35879422 then (q == 35878523) else (q == 35879422)) else (if q < 36057876 then (q == 35987043) else (if q < 36125574 then (q == 36057876) else (q == 36125574)))) else (if q < 36209054 then (if q < 36154239 then (q == 36144311) else (q == 36154239)) else (if q < 36211664 then (q == 36209054) else (if q < 36320697 then (q == 36211664) else (q == 36320697)))))))) else (if q < 38404506 then (if q < 37394150 then (if q < 36893813 then (if q < 36644648 then (if q < 36429275 then (if q < 36332893 then (q == 36323307) else (q == 36332893)) else (if q < 36493405 then (q == 36429275) else (if q < 36576938 then (q == 36493405) else (q == 36576938)))) else (if q < 36734578 then (if q < 36663349 then (q == 36644648) else (q == 36663349)) else (if q < 36755648 then (q == 36734578) else (if q < 36873109 then (q == 36755648) else (q == 36873109))))) else (if q < 37098878 then (if q < 36959199 then (if q < 36910079 then (q == 36893813) else (q == 36910079)) else (if q < 36987368 then (q == 36959199) else (if q < 37061009 then (q == 36987368) else (q == 37061009)))) else (if q < 37326440 then (if q < 37221442 then (q == 37098878) else (q == 37221442)) else (if q < 37345281 then (q == 37326440) else (if q < 37391540 then (q == 37345281) else (q == 37391540)))))) else (if q < 37846413 then (if q < 37656971 then (if q < 37505793 then (if q < 37503183 then (q == 37394150) else (q == 37503183)) else (if q < 37592228 then (q == 37505793) else (if q < 37641348 then (q == 37592228) else (q == 37641348)))) else (if q < 37737711 then (if q < 37657614 then (q == 37656971) else (q == 37657614)) else (if q < 37759424 then (q == 37737711) else (if q < 37845514 then (q == 37759424) else (q == 37845514))))) else (if q < 38169854 then (if q < 38092565 then (if q < 38073975 then (q == 37846413) else (q == 38073975)) else (if q < 38111266 then (q == 38092565) else (if q < 38141685 then (q == 38111266) else (q == 38141685)))) else (if q < 38228120 then (if q < 38220583 then (q == 38169854) else (q == 38220583)) else (if q < 38339763 then (q == 38228120) else (if q < 38403928 then (q == 38339763) else (q == 38403928))))))) else (if q < 39589602 then (if q < 38860804 then (if q < 38750099 then (if q < 38508926 then (if q < 38407116 then (q == 38404506) else (q == 38407116)) else (if q < 38660747 then (q == 38508926) else (if q < 38669359 then (q == 38660747) else (q == 38669359)))) else (if q < 38840100 then (if q < 38839457 then (q == 38750099) else (q == 38839457)) else (if q < 38857902 then (q == 38840100) else (if q < 38858801 then (q == 38857902) else (q == 38858801))))) else (if q < 39256461 then (if q < 39089265 then (if q < 39028000 then (q == 38860804) else (q == 39028000)) else (if q < 39188433 then (q == 39089265) else (if q < 39240508 then (q == 39188433) else (q == 39240508)))) else (if q < 39312272 then (if q < 39293431 then (q == 39256461) else (q == 39293431)) else (if q < 39416894 then (q == 39312272) else (if q < 39586992 then (q == 39416894) else (q == 39586992)))))) else (if q < 40040966 then (if q < 39851845 then (if q < 39673135 then (if q < 39608339 then (q == 39589602) else (q == 39608339)) else (if q < 39676037 then (q == 39673135) else (if q < 39843233 then (q == 39676037) else (q == 39843233)))) else (if q < 39870582 then (if q < 39870365 then (q == 39851845) else (q == 39870365)) else (if q < 39873192 then (q == 39870582) else (if q < 40040388 then (q == 39873192) else (q == 40040388))))) else (if q < 40475917 then (if q < 40305819 then (if q < 40303209 then (q == 40040966) else (q == 40303209)) else (if q < 40370919 then (q == 40305819) else (if q < 40423572 then (q == 40370919) else (q == 40423572)))) else (if q < 40620727 then (if q < 40599380 then (q == 40475917) else (q == 40599380)) else (if q < 40636350 then (q == 40620727) else (if q < 40688425 then (q == 40636350) else (q == 40688425))))))))) else (if q < 48134965 then (if q < 43590851 then (if q < 42068644 then (if q < 41383885 then (if q < 41056256 then (if q < 40941711 then (if q < 40855621 then (q == 40717090) else (q == 40855621)) else (if q < 41052851 then (q == 40941711) else (if q < 41053354 then (q == 41052851) else (q == 41053354)))) else (if q < 41223452 then (if q < 41207499 then (q == 41056256) else (q == 41207499)) else (if q < 41275183 then (q == 41223452) else (if q < 41318499 then (q == 41275183) else (q == 41318499))))) else (if q < 41640126 then (if q < 41485695 then (if q < 41435960 then (q == 41383885) else (q == 41435960)) else (if q < 41488305 then (q == 41485695) else (if q < 41623860 then (q == 41488305) else (q == 41623860)))) else (if q < 41954391 then (if q < 41818836 then (q == 41640126) else (q == 41818836)) else (if q < 41957001 then (q == 41954391) else (if q < 42066034 then (q == 41957001) else (q == 42066034)))))) else (if q < 42732705 then (if q < 42389628 then (if q < 42235840 then (if q < 42124197 then (q == 42068644) else (q == 42124197)) else (if q < 42322275 then (q == 42235840) else (if q < 42387018 then (q == 42322275) else (q == 42387018)))) else (if q < 42566371 then (if q < 42457669 then (q == 42389628) else (q == 42457669)) else (if q < 42655416 then (q == 42566371) else (if q < 42704536 then (q == 42655416) else (q == 42704536))))) else (if q < 43399406 then (if q < 42966779 then (if q < 42822612 then (q == 42732705) else (q == 42822612)) else (if q < 43071777 then (q == 42966779) else (if q < 43137163 then (q == 43071777) else (q == 43137163)))) else (if q < 43402951 then (if q < 43402308 then (q == 43399406) else (q == 43402308)) else (if q < 43569504 then (q == 43402951) else (if q < 43572114 then (q == 43569504) else (q == 43572114))))))) else (if q < 46048546 then (if q < 44933770 then (if q < 44319649 then (if q < 44148944 then (if q < 43819312 then (q == 43590851) else (q == 43819312)) else (if q < 44149843 then (q == 44148944) else (if q < 44152453 then (q == 44149843) else (q == 44152453)))) else (if q < 44414696 then (if q < 44406084 then (q == 44319649) else (q == 44406084)) else (if q < 44581892 then (q == 44414696) else (if q < 44603239 then (q == 44581892) else (q == 44603239))))) else (if q < 45366397 then (if q < 45161332 then (if q < 45038768 then (q == 44933770) else (q == 45038768)) else (if q < 45162231 then (q == 45161332) else (if q < 45331430 then (q == 45162231) else (q == 45331430)))) else (if q < 45596861 then (if q < 45418472 then (q == 45366397) else (q == 45418472)) else (if q < 45615702 then (q == 45596861) else (if q < 45786303 then (q == 45615702) else (q == 45786303)))))) else (if q < 47020520 then (if q < 46548883 then (if q < 46343818 then (if q < 46051156 then (q == 46048546) else (q == 46051156)) else (if q < 46344396 then (q == 46343818) else (if q < 46381687 then (q == 46344396) else (q == 46381687)))) else (if q < 46687048 then (if q < 46609249 then (q == 46548883) else (q == 46609249)) else (if q < 46779347 then (q == 46687048) else (if q < 46798691 then (q == 46779347) else (q == 46798691))))) else (if q < 47385463 then (if q < 47129222 then (if q < 47128323 then (q == 47020520) else (q == 47128323)) else (if q < 47245141 then (q == 47129222) else (if q < 47356784 then (q == 47245141) else (q == 47356784)))) else (if q < 47791735 then (if q < 47526882 then (q == 47385463) else (q == 47526882)) else (if q < 47943556 then (q == 47791735) else (if q < 48132355 then (q == 47943556) else (q == 48132355)))))))) else (if q < 53102121 then (if q < 50660049 then (if q < 49323775 then (if q < 48693058 then (if q < 48427627 then (if q < 48310809 then (q == 48134965) else (q == 48310809)) else (if q < 48539270 then (q == 48427627) else (if q < 48576240 then (q == 48539270) else (q == 48576240)))) else (if q < 49126042 then (if q < 48882500 then (q == 48693058) else (q == 48882500)) else (if q < 49144743 then (q == 49126042) else (if q < 49212132 then (q == 49144743) else (q == 49212132))))) else (if q < 50224520 then (if q < 49758726 then (if q < 49440593 then (q == 49323775) else (q == 49440593)) else (if q < 49875544 then (q == 49758726) else (if q < 49894281 then (q == 49875544) else (q == 49894281)))) else (if q < 50394618 then (if q < 50326908 then (q == 50224520) else (q == 50326908)) else (if q < 50506261 then (q == 50394618) else (if q < 50623079 then (q == 50506261) else (q == 50623079)))))) else (if q < 51842535 then (if q < 51407006 then (if q < 51111734 then (if q < 50906669 then (q == 50660049) else (q == 50906669)) else (if q < 51339296 then (q == 51111734) else (if q < 51342198 then (q == 51339296) else (q == 51342198)))) else (if q < 51509394 then (if q < 51407584 then (q == 51407006) else (q == 51407584)) else (if q < 51669827 then (q == 51509394) else (if q < 51672437 then (q == 51669827) else (q == 51672437))))) else (if q < 52590070 then (if q < 52354586 then (if q < 52089733 then (q == 51842535) else (q == 52089733)) else (if q < 52419972 then (q == 52354586) else (if q < 52521782 then (q == 52419972) else (q == 52521782)))) else (if q < 52854923 then (if q < 52852313 then (q == 52590070) else (q == 52852313)) else (if q < 52873660 then (q == 52854923) else (if q < 52990478 then (q == 52873660) else (q == 52990478))))))) else (if q < 57415164 then (if q < 55069112 then (if q < 54321577 then (if q < 53423105 then (if q < 53306287 then (q == 53102121) else (q == 53306287)) else (if q < 53602458 then (q == 53423105) else (if q < 53688893 then (q == 53602458) else (q == 53688893)))) else (if q < 54488773 then (if q < 54438395 then (q == 54321577) else (q == 54438395)) else (if q < 54605591 then (q == 54488773) else (if q < 54957469 then (q == 54605591) else (q == 54957469))))) else (if q < 56402484 then (if q < 55390096 then (if q < 55185930 then (q == 55069112) else (q == 55185930)) else (if q < 55969857 then (q == 55390096) else (if q < 56072245 then (q == 55969857) else (q == 56072245)))) else (if q < 56572582 then (if q < 56405386 then (q == 56402484) else (q == 56405386)) else (if q < 57084633 then (q == 56572582) else (if q < 57152921 then (q == 57084633) else (q == 57152921)))))) else (if q < 62147821 then (if q < 59168442 then (if q < 57584970 then (if q < 57417774 then (q == 57415164) else (q == 57417774)) else (if q < 58165309 then (q == 57584970) else (if q < 59051624 then (q == 58165309) else (q == 59051624)))) else (if q < 60792203 then (if q < 59609717 then (q == 59168442) else (q == 59609717)) else (if q < 61135433 then (q == 60792203) else (if q < 61693526 then (q == 61135433) else (q == 61693526))))) else (if q < 65355054 then (if q < 62876012 then (if q < 62705914 then (q == 62147821) else (q == 62705914)) else (if q < 63888400 then (q == 62876012) else (if q < 64672905 then (q == 63888400) else (q == 64672905)))) else (if q < 67438863 then (if q < 65855391 then (q == 65355054) else (q == 65855391)) else (if q < 68451251 then (q == 67438863) else (if q < 70418242 then (q == 68451251) else (q == 70418242))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 244013869 32617290 hit5) (upCost.drop 0) 5 70390324 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 33) 3 70418242 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 33) 2 48028953 22389289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 32) 3 70418242 0 = false := by
  change scan (hit5) (22389289 :: downCost.drop 33) 3 70418242 0 = false
  exact scan_reassemble (hit5) 22389289 (downCost.drop 33) 3 70418242 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 32) 2 48050872 22367370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 31) 3 70418242 0 = false := by
  change scan (hit5) (22367370 :: downCost.drop 32) 3 70418242 0 = false
  exact scan_reassemble (hit5) 22367370 (downCost.drop 32) 3 70418242 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 31) 2 48063316 22354926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 30) 3 70418242 0 = false := by
  change scan (hit5) (22354926 :: downCost.drop 31) 3 70418242 0 = false
  exact scan_reassemble (hit5) 22354926 (downCost.drop 31) 3 70418242 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 30) 2 48107282 22310960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 29) 3 70418242 0 = false := by
  change scan (hit5) (22310960 :: downCost.drop 30) 3 70418242 0 = false
  exact scan_reassemble (hit5) 22310960 (downCost.drop 30) 3 70418242 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 29) 2 48142733 22275509 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 28) 3 70418242 0 = false := by
  change scan (hit5) (22275509 :: downCost.drop 29) 3 70418242 0 = false
  exact scan_reassemble (hit5) 22275509 (downCost.drop 29) 3 70418242 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 28) 2 48206416 22211826 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 27) 3 70418242 0 = false := by
  change scan (hit5) (22211826 :: downCost.drop 28) 3 70418242 0 = false
  exact scan_reassemble (hit5) 22211826 (downCost.drop 28) 3 70418242 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 27) 2 48313862 22104380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 26) 3 70418242 0 = false := by
  change scan (hit5) (22104380 :: downCost.drop 27) 3 70418242 0 = false
  exact scan_reassemble (hit5) 22104380 (downCost.drop 27) 3 70418242 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 26) 2 48378575 22039667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 25) 3 70418242 0 = false := by
  change scan (hit5) (22039667 :: downCost.drop 26) 3 70418242 0 = false
  exact scan_reassemble (hit5) 22039667 (downCost.drop 26) 3 70418242 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 25) 2 48413952 22004290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 24) 3 70418242 0 = false := by
  change scan (hit5) (22004290 :: downCost.drop 25) 3 70418242 0 = false
  exact scan_reassemble (hit5) 22004290 (downCost.drop 25) 3 70418242 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 24) 2 48491155 21927087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 23) 3 70418242 0 = false := by
  change scan (hit5) (21927087 :: downCost.drop 24) 3 70418242 0 = false
  exact scan_reassemble (hit5) 21927087 (downCost.drop 24) 3 70418242 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 23) 2 48533149 21885093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 22) 3 70418242 0 = false := by
  change scan (hit5) (21885093 :: downCost.drop 23) 3 70418242 0 = false
  exact scan_reassemble (hit5) 21885093 (downCost.drop 23) 3 70418242 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 22) 2 48624354 21793888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 21) 3 70418242 0 = false := by
  change scan (hit5) (21793888 :: downCost.drop 22) 3 70418242 0 = false
  exact scan_reassemble (hit5) 21793888 (downCost.drop 22) 3 70418242 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 21) 2 49028926 21389316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 20) 3 70418242 0 = false := by
  change scan (hit5) (21389316 :: downCost.drop 21) 3 70418242 0 = false
  exact scan_reassemble (hit5) 21389316 (downCost.drop 21) 3 70418242 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 20) 2 49172073 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 19) 3 70418242 0 = false := by
  change scan (hit5) (21246169 :: downCost.drop 20) 3 70418242 0 = false
  exact scan_reassemble (hit5) 21246169 (downCost.drop 20) 3 70418242 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 19) 2 49412804 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 18) 3 70418242 0 = false := by
  change scan (hit5) (21005438 :: downCost.drop 19) 3 70418242 0 = false
  exact scan_reassemble (hit5) 21005438 (downCost.drop 19) 3 70418242 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 18) 2 49500411 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 17) 3 70418242 0 = false := by
  change scan (hit5) (20917831 :: downCost.drop 18) 3 70418242 0 = false
  exact scan_reassemble (hit5) 20917831 (downCost.drop 18) 3 70418242 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 17) 2 49998675 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 16) 3 70418242 0 = false := by
  change scan (hit5) (20419567 :: downCost.drop 17) 3 70418242 0 = false
  exact scan_reassemble (hit5) 20419567 (downCost.drop 17) 3 70418242 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 16) 2 50111180 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 15) 3 70418242 0 = false := by
  change scan (hit5) (20307062 :: downCost.drop 16) 3 70418242 0 = false
  exact scan_reassemble (hit5) 20307062 (downCost.drop 16) 3 70418242 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 15) 2 50476545 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 14) 3 70418242 0 = false := by
  change scan (hit5) (19941697 :: downCost.drop 15) 3 70418242 0 = false
  exact scan_reassemble (hit5) 19941697 (downCost.drop 15) 3 70418242 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 14) 2 50886289 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 13) 3 70418242 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 3 70418242 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 3 70418242 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 14) 2 51185808 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 14) 1 31653855 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 13) 2 51185808 19232434 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 51185808 19232434 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 51185808 19232434
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 12) 3 70418242 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 3 70418242 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 3 70418242 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 14) 2 51677261 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 14) 1 32145308 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 13) 2 51677261 18740981 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 51677261 18740981 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 51677261 18740981
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 13) 1 32444827 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 12) 2 51677261 18740981 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 51677261 18740981 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 51677261 18740981
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 11) 3 70418242 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 3 70418242 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 3 70418242 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 14) 2 52222597 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 14) 1 32690644 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 13) 2 52222597 18195645 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 52222597 18195645 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 52222597 18195645
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 13) 1 32990163 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 12) 2 52222597 18195645 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 52222597 18195645 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 52222597 18195645
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 12) 1 33481616 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 11) 2 52222597 18195645 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 52222597 18195645 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 52222597 18195645
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 10) 3 70418242 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 3 70418242 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 3 70418242 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 14) 2 52417003 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 14) 1 32885050 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 13) 2 52417003 18001239 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 52417003 18001239 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 52417003 18001239
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 13) 1 33184569 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 12) 2 52417003 18001239 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 52417003 18001239 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 52417003 18001239
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 12) 1 33676022 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 11) 2 52417003 18001239 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 52417003 18001239 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 52417003 18001239
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 11) 1 34221358 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 10) 2 52417003 18001239 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 52417003 18001239 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 52417003 18001239
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 9) 3 70418242 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 3 70418242 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 3 70418242 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 14) 2 53490254 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 14) 1 33958301 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 13) 2 53490254 16927988 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 53490254 16927988 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 53490254 16927988
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 13) 1 34257820 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 12) 2 53490254 16927988 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 53490254 16927988 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 53490254 16927988
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 12) 1 34749273 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 11) 2 53490254 16927988 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 53490254 16927988 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 53490254 16927988
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 11) 1 35294609 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 10) 2 53490254 16927988 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 53490254 16927988 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 53490254 16927988
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 10) 1 35489015 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 9) 2 53490254 16927988 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 53490254 16927988 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 53490254 16927988
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 8) 3 70418242 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 3 70418242 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 3 70418242 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 14) 2 53726190 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 14) 1 34194237 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 13) 2 53726190 16692052 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 53726190 16692052 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 53726190 16692052
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 13) 1 34493756 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 12) 2 53726190 16692052 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 53726190 16692052 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 53726190 16692052
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 12) 1 34985209 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 11) 2 53726190 16692052 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 53726190 16692052 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 53726190 16692052
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 11) 1 35530545 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 10) 2 53726190 16692052 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 53726190 16692052 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 53726190 16692052
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 10) 1 35724951 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 9) 2 53726190 16692052 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 53726190 16692052 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 53726190 16692052
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 9) 1 36798202 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 8) 2 53726190 16692052 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 53726190 16692052 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 53726190 16692052
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 7) 3 70418242 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 3 70418242 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 3 70418242 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 14) 2 54220567 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 14) 1 34688614 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 13) 2 54220567 16197675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 54220567 16197675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 54220567 16197675
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 13) 1 34988133 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 12) 2 54220567 16197675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 54220567 16197675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 54220567 16197675
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 12) 1 35479586 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 11) 2 54220567 16197675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 54220567 16197675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 54220567 16197675
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 11) 1 36024922 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 10) 2 54220567 16197675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 54220567 16197675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 54220567 16197675
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 10) 1 36219328 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 9) 2 54220567 16197675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 54220567 16197675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 54220567 16197675
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 9) 1 37292579 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 8) 2 54220567 16197675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 54220567 16197675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 54220567 16197675
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 8) 1 37528515 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 7) 2 54220567 16197675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 54220567 16197675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 54220567 16197675
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 6) 3 70418242 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 3 70418242 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 3 70418242 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 14) 2 54479320 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 14) 1 34947367 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 13) 2 54479320 15938922 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 54479320 15938922 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 54479320 15938922
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 13) 1 35246886 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 12) 2 54479320 15938922 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 54479320 15938922 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 54479320 15938922
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 12) 1 35738339 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 11) 2 54479320 15938922 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 54479320 15938922 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 54479320 15938922
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 11) 1 36283675 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 10) 2 54479320 15938922 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 54479320 15938922 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 54479320 15938922
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 10) 1 36478081 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 9) 2 54479320 15938922 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 54479320 15938922 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 54479320 15938922
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 9) 1 37551332 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 8) 2 54479320 15938922 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 54479320 15938922 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 54479320 15938922
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 8) 1 37787268 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 7) 2 54479320 15938922 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 54479320 15938922 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 54479320 15938922
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 7) 1 38281645 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 6) 2 54479320 15938922 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 54479320 15938922 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 54479320 15938922
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 5) 3 70418242 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 3 70418242 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 3 70418242 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 14) 2 56203821 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 14) 1 36671868 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 13) 2 56203821 14214421 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 56203821 14214421 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 56203821 14214421
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 13) 1 36971387 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 12) 2 56203821 14214421 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 56203821 14214421 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 56203821 14214421
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 12) 1 37462840 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 11) 2 56203821 14214421 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 56203821 14214421 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 56203821 14214421
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 11) 1 38008176 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 10) 2 56203821 14214421 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 56203821 14214421 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 56203821 14214421
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 10) 1 38202582 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 9) 2 56203821 14214421 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 56203821 14214421 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 56203821 14214421
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 9) 1 39275833 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 8) 2 56203821 14214421 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 56203821 14214421 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 56203821 14214421
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 8) 1 39511769 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 7) 2 56203821 14214421 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 56203821 14214421 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 56203821 14214421
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 7) 1 40006146 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 6) 2 56203821 14214421 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 56203821 14214421 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 56203821 14214421
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 6) 1 40264899 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 5) 2 56203821 14214421 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 56203821 14214421 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 56203821 14214421
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 4) 3 70418242 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 3 70418242 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 3 70418242 0
    (by decide) (by decide) down5Chunk128 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 14) 2 58249046 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 14) 1 38717093 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 13) 2 58249046 12169196 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 58249046 12169196 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 58249046 12169196
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 13) 1 39016612 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 12) 2 58249046 12169196 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 58249046 12169196 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 58249046 12169196
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 12) 1 39508065 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 11) 2 58249046 12169196 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 58249046 12169196 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 58249046 12169196
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 11) 1 40053401 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 10) 2 58249046 12169196 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 58249046 12169196 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 58249046 12169196
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 10) 1 40247807 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 9) 2 58249046 12169196 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 58249046 12169196 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 58249046 12169196
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 9) 1 41321058 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 8) 2 58249046 12169196 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 58249046 12169196 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 58249046 12169196
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 8) 1 41556994 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 7) 2 58249046 12169196 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 58249046 12169196 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 58249046 12169196
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 7) 1 42051371 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 6) 2 58249046 12169196 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 58249046 12169196 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 58249046 12169196
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 6) 1 42310124 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 5) 2 58249046 12169196 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 58249046 12169196 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 58249046 12169196
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 5) 1 44034625 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 4) 2 58249046 12169196 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 58249046 12169196 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 58249046 12169196
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 3) 3 70418242 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 3 70418242 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 3 70418242 0
    (by decide) (by decide) down5Chunk148 down5Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 14) 2 59008481 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 14) 1 39476528 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 13) 2 59008481 11409761 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 59008481 11409761 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 59008481 11409761
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 13) 1 39776047 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 12) 2 59008481 11409761 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 59008481 11409761 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 59008481 11409761
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 12) 1 40267500 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 11) 2 59008481 11409761 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 59008481 11409761 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 59008481 11409761
    (by decide) (by decide) down5Chunk175 down5Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 11) 1 40812836 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 10) 2 59008481 11409761 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 59008481 11409761 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 59008481 11409761
    (by decide) (by decide) down5Chunk177 down5Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 10) 1 41007242 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 9) 2 59008481 11409761 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 59008481 11409761 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 59008481 11409761
    (by decide) (by decide) down5Chunk179 down5Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan (hit5) (downCost.drop 9) 1 42080493 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan (hit5) (downCost.drop 8) 2 59008481 11409761 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 59008481 11409761 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 59008481 11409761
    (by decide) (by decide) down5Chunk181 down5Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan (hit5) (downCost.drop 8) 1 42316429 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan (hit5) (downCost.drop 7) 2 59008481 11409761 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 59008481 11409761 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 59008481 11409761
    (by decide) (by decide) down5Chunk183 down5Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan (hit5) (downCost.drop 7) 1 42810806 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan (hit5) (downCost.drop 6) 2 59008481 11409761 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 59008481 11409761 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 59008481 11409761
    (by decide) (by decide) down5Chunk185 down5Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk188 : scan (hit5) (downCost.drop 6) 1 43069559 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk189 : scan (hit5) (downCost.drop 5) 2 59008481 11409761 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 59008481 11409761 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 59008481 11409761
    (by decide) (by decide) down5Chunk187 down5Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk190 : scan (hit5) (downCost.drop 5) 1 44794060 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk191 : scan (hit5) (downCost.drop 4) 2 59008481 11409761 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 59008481 11409761 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 59008481 11409761
    (by decide) (by decide) down5Chunk189 down5Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk192 : scan (hit5) (downCost.drop 4) 1 46839285 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk193 : scan (hit5) (downCost.drop 3) 2 59008481 11409761 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 2 59008481 11409761 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 2 59008481 11409761
    (by decide) (by decide) down5Chunk191 down5Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk194 : scan (hit5) (downCost.drop 2) 3 70418242 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 3 70418242 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 3 70418242 0
    (by decide) (by decide) down5Chunk170 down5Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk195 : scan (hit5) (downCost.drop 14) 2 59403567 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk196 : scan (hit5) (downCost.drop 14) 1 39871614 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk197 : scan (hit5) (downCost.drop 13) 2 59403567 11014675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 59403567 11014675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 59403567 11014675
    (by decide) (by decide) down5Chunk195 down5Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk198 : scan (hit5) (downCost.drop 13) 1 40171133 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk199 : scan (hit5) (downCost.drop 12) 2 59403567 11014675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 59403567 11014675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 59403567 11014675
    (by decide) (by decide) down5Chunk197 down5Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk200 : scan (hit5) (downCost.drop 12) 1 40662586 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk201 : scan (hit5) (downCost.drop 11) 2 59403567 11014675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 59403567 11014675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 59403567 11014675
    (by decide) (by decide) down5Chunk199 down5Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk202 : scan (hit5) (downCost.drop 11) 1 41207922 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk203 : scan (hit5) (downCost.drop 10) 2 59403567 11014675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 59403567 11014675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 59403567 11014675
    (by decide) (by decide) down5Chunk201 down5Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk204 : scan (hit5) (downCost.drop 10) 1 41402328 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk205 : scan (hit5) (downCost.drop 9) 2 59403567 11014675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 59403567 11014675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 59403567 11014675
    (by decide) (by decide) down5Chunk203 down5Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk206 : scan (hit5) (downCost.drop 9) 1 42475579 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk207 : scan (hit5) (downCost.drop 8) 2 59403567 11014675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 59403567 11014675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 59403567 11014675
    (by decide) (by decide) down5Chunk205 down5Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk208 : scan (hit5) (downCost.drop 8) 1 42711515 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk209 : scan (hit5) (downCost.drop 7) 2 59403567 11014675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 59403567 11014675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 59403567 11014675
    (by decide) (by decide) down5Chunk207 down5Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk210 : scan (hit5) (downCost.drop 7) 1 43205892 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk211 : scan (hit5) (downCost.drop 6) 2 59403567 11014675 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 59403567 11014675 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 59403567 11014675
    (by decide) (by decide) down5Chunk209 down5Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk212 : scan (hit5) (downCost.drop 6) 1 43464645 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk213 : scan (hit5) (downCost.drop 5) 2 59403567 11014675 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 59403567 11014675 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 59403567 11014675
    (by decide) (by decide) down5Chunk211 down5Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk214 : scan (hit5) (downCost.drop 5) 1 45189146 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk215 : scan (hit5) (downCost.drop 4) 2 59403567 11014675 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 59403567 11014675 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 59403567 11014675
    (by decide) (by decide) down5Chunk213 down5Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk216 : scan (hit5) (downCost.drop 4) 1 47234371 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk217 : scan (hit5) (downCost.drop 3) 2 59403567 11014675 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 2 59403567 11014675 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 2 59403567 11014675
    (by decide) (by decide) down5Chunk215 down5Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk218 : scan (hit5) (downCost.drop 3) 1 47993806 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk219 : scan (hit5) (downCost.drop 2) 2 59403567 11014675 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 2 59403567 11014675 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 2 59403567 11014675
    (by decide) (by decide) down5Chunk217 down5Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk220 : scan (hit5) (downCost.drop 1) 3 70418242 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 2) 3 70418242 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 2) 3 70418242 0
    (by decide) (by decide) down5Chunk194 down5Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk221 : scan (hit5) (downCost.drop 14) 2 60225388 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk222 : scan (hit5) (downCost.drop 14) 1 40693435 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk223 : scan (hit5) (downCost.drop 13) 2 60225388 10192854 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 60225388 10192854 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 60225388 10192854
    (by decide) (by decide) down5Chunk221 down5Chunk222

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk224 : scan (hit5) (downCost.drop 13) 1 40992954 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk225 : scan (hit5) (downCost.drop 12) 2 60225388 10192854 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 60225388 10192854 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 60225388 10192854
    (by decide) (by decide) down5Chunk223 down5Chunk224

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk226 : scan (hit5) (downCost.drop 12) 1 41484407 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk227 : scan (hit5) (downCost.drop 11) 2 60225388 10192854 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 60225388 10192854 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 60225388 10192854
    (by decide) (by decide) down5Chunk225 down5Chunk226

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk228 : scan (hit5) (downCost.drop 11) 1 42029743 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk229 : scan (hit5) (downCost.drop 10) 2 60225388 10192854 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 60225388 10192854 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 60225388 10192854
    (by decide) (by decide) down5Chunk227 down5Chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk230 : scan (hit5) (downCost.drop 10) 1 42224149 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk231 : scan (hit5) (downCost.drop 9) 2 60225388 10192854 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 60225388 10192854 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 60225388 10192854
    (by decide) (by decide) down5Chunk229 down5Chunk230

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk232 : scan (hit5) (downCost.drop 9) 1 43297400 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk233 : scan (hit5) (downCost.drop 8) 2 60225388 10192854 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 60225388 10192854 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 60225388 10192854
    (by decide) (by decide) down5Chunk231 down5Chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk234 : scan (hit5) (downCost.drop 8) 1 43533336 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk235 : scan (hit5) (downCost.drop 7) 2 60225388 10192854 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 60225388 10192854 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 60225388 10192854
    (by decide) (by decide) down5Chunk233 down5Chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk236 : scan (hit5) (downCost.drop 7) 1 44027713 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk237 : scan (hit5) (downCost.drop 6) 2 60225388 10192854 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 60225388 10192854 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 60225388 10192854
    (by decide) (by decide) down5Chunk235 down5Chunk236

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk238 : scan (hit5) (downCost.drop 6) 1 44286466 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk239 : scan (hit5) (downCost.drop 5) 2 60225388 10192854 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 60225388 10192854 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 60225388 10192854
    (by decide) (by decide) down5Chunk237 down5Chunk238

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk240 : scan (hit5) (downCost.drop 5) 1 46010967 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk241 : scan (hit5) (downCost.drop 4) 2 60225388 10192854 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 60225388 10192854 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 60225388 10192854
    (by decide) (by decide) down5Chunk239 down5Chunk240

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk242 : scan (hit5) (downCost.drop 4) 1 48056192 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk243 : scan (hit5) (downCost.drop 3) 2 60225388 10192854 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 2 60225388 10192854 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 2 60225388 10192854
    (by decide) (by decide) down5Chunk241 down5Chunk242

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk244 : scan (hit5) (downCost.drop 3) 1 48815627 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk245 : scan (hit5) (downCost.drop 2) 2 60225388 10192854 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 2 60225388 10192854 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 2 60225388 10192854
    (by decide) (by decide) down5Chunk243 down5Chunk244

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk246 : scan (hit5) (downCost.drop 2) 1 49210713 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk247 : scan (hit5) (downCost.drop 1) 2 60225388 10192854 = false := by
  change scan (hit5) (11014675 :: downCost.drop 2) 2 60225388 10192854 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 2) 2 60225388 10192854
    (by decide) (by decide) down5Chunk245 down5Chunk246

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 70418242 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 1) 3 70418242 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 1) 3 70418242 0
    (by decide) (by decide) down5Chunk220 down5Chunk247

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 244013869 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 244013869 103007614 3 5 32617290 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([10192854,11014675,11409761] : List ℕ).toFinset downCost.toFinset 3 11409761 32617290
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H4 := SparseExchangePoints.answer
