import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 250017334+97004149 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 37399486 then (if q < 33252996 then (if q < 31637883 then (if q < 30869644 then (if q < 30329428 then (if q < 30205589 then (if q < 30140846 then (q == 30122109) else (if q < 30150774 then (q == 30140846) else (q == 30150774))) else (if q < 30317232 then (if q < 30208199 then (q == 30205589) else (q == 30208199)) else (if q < 30319842 then (q == 30317232) else (q == 30319842)))) else (if q < 30641183 then (if q < 30489940 then (if q < 30425810 then (q == 30329428) else (q == 30425810)) else (if q < 30573473 then (q == 30489940) else (q == 30573473))) else (if q < 30731113 then (if q < 30659884 then (q == 30641183) else (q == 30659884)) else (if q < 30752183 then (q == 30731113) else (q == 30752183))))) else (if q < 31217977 then (if q < 30955734 then (if q < 30890348 then (q == 30869644) else (if q < 30906614 then (q == 30890348) else (q == 30906614))) else (if q < 31057544 then (if q < 30983903 then (q == 30955734) else (q == 30983903)) else (if q < 31095413 then (q == 31057544) else (q == 31095413)))) else (if q < 31390685 then (if q < 31341816 then (if q < 31322975 then (q == 31217977) else (q == 31322975)) else (if q < 31388075 then (q == 31341816) else (q == 31388075))) else (if q < 31502328 then (if q < 31499718 then (q == 31390685) else (q == 31499718)) else (if q < 31588763 then (q == 31502328) else (q == 31588763)))))) else (if q < 32400463 then (if q < 32070510 then (if q < 31734246 then (if q < 31653506 then (q == 31637883) else (if q < 31654149 then (q == 31653506) else (q == 31654149))) else (if q < 31842049 then (if q < 31755959 then (q == 31734246) else (q == 31755959)) else (if q < 31842948 then (q == 31842049) else (q == 31842948)))) else (if q < 32166389 then (if q < 32107801 then (if q < 32089100 then (q == 32070510) else (q == 32089100)) else (if q < 32138220 then (q == 32107801) else (q == 32138220))) else (if q < 32224655 then (if q < 32217118 then (q == 32166389) else (q == 32217118)) else (if q < 32336298 then (q == 32224655) else (q == 32336298))))) else (if q < 32836635 then (if q < 32657282 then (if q < 32403651 then (if q < 32401041 then (q == 32400463) else (q == 32401041)) else (if q < 32505461 then (q == 32403651) else (q == 32505461))) else (if q < 32746634 then (if q < 32665894 then (q == 32657282) else (q == 32665894)) else (if q < 32835992 then (q == 32746634) else (q == 32835992)))) else (if q < 33024535 then (if q < 32855336 then (if q < 32854437 then (q == 32836635) else (q == 32854437)) else (if q < 32857339 then (q == 32855336) else (q == 32857339))) else (if q < 33184968 then (if q < 33085800 then (q == 33024535) else (q == 33085800)) else (if q < 33237043 then (q == 33184968) else (q == 33237043))))))) else (if q < 35204034 then (if q < 34037501 then (if q < 33669670 then (if q < 33413429 then (if q < 33289966 then (q == 33252996) else (if q < 33308807 then (q == 33289966) else (q == 33308807))) else (if q < 33586137 then (if q < 33583527 then (q == 33413429) else (q == 33583527)) else (if q < 33604874 then (q == 33586137) else (q == 33604874)))) else (if q < 33866900 then (if q < 33839768 then (if q < 33672572 then (q == 33669670) else (q == 33672572)) else (if q < 33848380 then (q == 33839768) else (q == 33848380))) else (if q < 33869727 then (if q < 33867117 then (q == 33866900) else (q == 33867117)) else (if q < 34036923 then (q == 33869727) else (q == 34036923))))) else (if q < 34632885 then (if q < 34420107 then (if q < 34302354 then (if q < 34299744 then (q == 34037501) else (q == 34299744)) else (if q < 34367454 then (q == 34302354) else (q == 34367454))) else (if q < 34595915 then (if q < 34472452 then (q == 34420107) else (q == 34472452)) else (if q < 34617262 then (q == 34595915) else (q == 34617262)))) else (if q < 34938246 then (if q < 34713625 then (if q < 34684960 then (q == 34632885) else (q == 34684960)) else (if q < 34852156 then (q == 34713625) else (q == 34852156))) else (if q < 35049889 then (if q < 35049386 then (q == 34938246) else (q == 35049386)) else (if q < 35052791 then (q == 35049889) else (q == 35052791)))))) else (if q < 36120732 then (if q < 35484840 then (if q < 35315034 then (if q < 35219987 then (q == 35204034) else (if q < 35271718 then (q == 35219987) else (q == 35271718))) else (if q < 35432495 then (if q < 35380420 then (q == 35315034) else (q == 35380420)) else (if q < 35482230 then (q == 35432495) else (q == 35482230)))) else (if q < 35950926 then (if q < 35636661 then (if q < 35620395 then (q == 35484840) else (q == 35620395)) else (if q < 35815371 then (q == 35636661) else (q == 35815371))) else (if q < 36062569 then (if q < 35953536 then (q == 35950926) else (q == 35953536)) else (if q < 36065179 then (q == 36062569) else (q == 36065179))))) else (if q < 36701071 then (if q < 36386163 then (if q < 36318810 then (if q < 36232375 then (q == 36120732) else (q == 36232375)) else (if q < 36383553 then (q == 36318810) else (q == 36383553))) else (if q < 36562906 then (if q < 36454204 then (q == 36386163) else (q == 36454204)) else (if q < 36651951 then (q == 36562906) else (q == 36651951)))) else (if q < 37068312 then (if q < 36819147 then (if q < 36729240 then (q == 36701071) else (q == 36729240)) else (if q < 36963314 then (q == 36819147) else (q == 36963314))) else (if q < 37395941 then (if q < 37133698 then (q == 37068312) else (q == 37133698)) else (if q < 37398843 then (q == 37395941) else (q == 37398843)))))))) else (if q < 44502796 then (if q < 40683583 then (if q < 39157867 then (if q < 38148988 then (if q < 37587386 then (if q < 37566039 then (q == 37399486) else (if q < 37568649 then (q == 37566039) else (q == 37568649))) else (if q < 38145479 then (if q < 37815847 then (q == 37587386) else (q == 37815847)) else (if q < 38146378 then (q == 38145479) else (q == 38146378)))) else (if q < 38578427 then (if q < 38402619 then (if q < 38316184 then (q == 38148988) else (q == 38316184)) else (if q < 38411231 then (q == 38402619) else (q == 38411231))) else (if q < 38930305 then (if q < 38599774 then (q == 38578427) else (q == 38599774)) else (if q < 39035303 then (q == 38930305) else (q == 39035303))))) else (if q < 39782838 then (if q < 39362932 then (if q < 39158766 then (q == 39157867) else (if q < 39327965 then (q == 39158766) else (q == 39327965))) else (if q < 39593396 then (if q < 39415007 then (q == 39362932) else (q == 39415007)) else (if q < 39612237 then (q == 39593396) else (q == 39612237)))) else (if q < 40340931 then (if q < 40047691 then (if q < 40045081 then (q == 39782838) else (q == 40045081)) else (if q < 40340353 then (q == 40047691) else (q == 40340353))) else (if q < 40545418 then (if q < 40378222 then (q == 40340931) else (q == 40378222)) else (if q < 40605784 then (q == 40545418) else (q == 40605784)))))) else (if q < 42424162 then (if q < 41353319 then (if q < 41017055 then (if q < 40775882 then (q == 40683583) else (if q < 40795226 then (q == 40775882) else (q == 40795226))) else (if q < 41125757 then (if q < 41124858 then (q == 41017055) else (q == 41124858)) else (if q < 41241676 then (q == 41125757) else (q == 41241676)))) else (if q < 41940091 then (if q < 41523417 then (if q < 41381998 then (q == 41353319) else (q == 41381998)) else (if q < 41788270 then (q == 41523417) else (q == 41788270))) else (if q < 42131500 then (if q < 42128890 then (q == 41940091) else (q == 42128890)) else (if q < 42307344 then (q == 42131500) else (q == 42307344))))) else (if q < 43320310 then (if q < 42879035 then (if q < 42572775 then (if q < 42535805 then (q == 42424162) else (q == 42535805)) else (if q < 42689593 then (q == 42572775) else (q == 42689593))) else (if q < 43141278 then (if q < 43122577 then (q == 42879035) else (q == 43122577)) else (if q < 43208667 then (q == 43141278) else (q == 43208667)))) else (if q < 43890816 then (if q < 43755261 then (if q < 43437128 then (q == 43320310) else (q == 43437128)) else (if q < 43872079 then (q == 43755261) else (q == 43872079))) else (if q < 44323443 then (if q < 44221055 then (q == 43890816) else (q == 44221055)) else (if q < 44391153 then (q == 44323443) else (q == 44391153))))))) else (if q < 48954004 then (if q < 46416507 then (if q < 45403541 then (if q < 44903204 then (if q < 44619614 then (q == 44502796) else (if q < 44656584 then (q == 44619614) else (q == 44656584))) else (if q < 45335831 then (if q < 45108269 then (q == 44903204) else (q == 45108269)) else (if q < 45338733 then (q == 45335831) else (q == 45338733)))) else (if q < 45668972 then (if q < 45505929 then (if q < 45404119 then (q == 45403541) else (q == 45404119)) else (if q < 45666362 then (q == 45505929) else (q == 45666362))) else (if q < 46086268 then (if q < 45839070 then (q == 45668972) else (q == 45839070)) else (if q < 46351121 then (q == 46086268) else (q == 46351121))))) else (if q < 47302822 then (if q < 46851458 then (if q < 46586605 then (if q < 46518317 then (q == 46416507) else (q == 46518317)) else (if q < 46848848 then (q == 46586605) else (q == 46848848))) else (if q < 46987013 then (if q < 46870195 then (q == 46851458) else (q == 46870195)) else (if q < 47098656 then (q == 46987013) else (q == 47098656)))) else (if q < 48318112 then (if q < 47598993 then (if q < 47419640 then (q == 47302822) else (q == 47419640)) else (if q < 47685428 then (q == 47598993) else (q == 47685428))) else (if q < 48485308 then (if q < 48434930 then (q == 48318112) else (q == 48434930)) else (if q < 48602126 then (q == 48485308) else (q == 48602126)))))) else (if q < 53048159 then (if q < 50401921 then (if q < 49386631 then (if q < 49065647 then (q == 48954004) else (if q < 49182465 then (q == 49065647) else (q == 49182465))) else (if q < 50068780 then (if q < 49966392 then (q == 49386631) else (q == 49966392)) else (if q < 50399019 then (q == 50068780) else (q == 50399019)))) else (if q < 51411699 then (if q < 51081168 then (if q < 50569117 then (q == 50401921) else (q == 50569117)) else (if q < 51149456 then (q == 51081168) else (q == 51149456))) else (if q < 51581505 then (if q < 51414309 then (q == 51411699) else (q == 51414309)) else (if q < 52161844 then (q == 51581505) else (q == 52161844))))) else (if q < 56872547 then (if q < 55131968 then (if q < 53606252 then (if q < 53164977 then (q == 53048159) else (q == 53164977)) else (if q < 54788738 then (q == 53606252) else (q == 54788738))) else (if q < 56144356 then (if q < 55690061 then (q == 55131968) else (q == 55690061)) else (if q < 56702449 then (q == 56144356) else (q == 56702449)))) else (if q < 59851926 then (if q < 58669440 then (if q < 57884935 then (q == 56872547) else (q == 57884935)) else (if q < 59351589 then (q == 58669440) else (q == 59351589))) else (if q < 62447786 then (if q < 61435398 then (q == 59851926) else (q == 61435398)) else (if q < 64414777 then (q == 62447786) else (q == 64414777)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 250017334 30085745 hit5) (upCost.drop 0) 5 66918404 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 16) 3 64414777 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 16) 2 44473080 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 15) 3 64414777 0 = false := by
  change scan (hit5) (19941697 :: downCost.drop 16) 3 64414777 0 = false
  exact scan_reassemble (hit5) 19941697 (downCost.drop 16) 3 64414777 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 15) 2 44882824 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 14) 3 64414777 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 3 64414777 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 3 64414777 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 15) 2 45182343 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 15) 1 25650390 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 14) 2 45182343 19232434 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 45182343 19232434 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 45182343 19232434
    (by decide) (by decide) down5Chunk5 down5Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 13) 3 64414777 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 3 64414777 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 3 64414777 0
    (by decide) (by decide) down5Chunk4 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 15) 2 45673796 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 15) 1 26141843 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 14) 2 45673796 18740981 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 45673796 18740981 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 45673796 18740981
    (by decide) (by decide) down5Chunk9 down5Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 14) 1 26441362 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 13) 2 45673796 18740981 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 45673796 18740981 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 45673796 18740981
    (by decide) (by decide) down5Chunk11 down5Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 12) 3 64414777 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 3 64414777 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 3 64414777 0
    (by decide) (by decide) down5Chunk8 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 15) 2 46219132 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 15) 1 26687179 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 14) 2 46219132 18195645 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 46219132 18195645 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 46219132 18195645
    (by decide) (by decide) down5Chunk15 down5Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 14) 1 26986698 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 13) 2 46219132 18195645 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 46219132 18195645 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 46219132 18195645
    (by decide) (by decide) down5Chunk17 down5Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 13) 1 27478151 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 12) 2 46219132 18195645 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 46219132 18195645 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 46219132 18195645
    (by decide) (by decide) down5Chunk19 down5Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 11) 3 64414777 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 3 64414777 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 3 64414777 0
    (by decide) (by decide) down5Chunk14 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 15) 2 46413538 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 15) 1 26881585 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 14) 2 46413538 18001239 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 46413538 18001239 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 46413538 18001239
    (by decide) (by decide) down5Chunk23 down5Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 14) 1 27181104 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 13) 2 46413538 18001239 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 46413538 18001239 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 46413538 18001239
    (by decide) (by decide) down5Chunk25 down5Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 13) 1 27672557 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 12) 2 46413538 18001239 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 46413538 18001239 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 46413538 18001239
    (by decide) (by decide) down5Chunk27 down5Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 12) 1 28217893 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 11) 2 46413538 18001239 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 46413538 18001239 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 46413538 18001239
    (by decide) (by decide) down5Chunk29 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 10) 3 64414777 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 3 64414777 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 3 64414777 0
    (by decide) (by decide) down5Chunk22 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 15) 2 47486789 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 15) 1 27954836 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 14) 2 47486789 16927988 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 47486789 16927988 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 47486789 16927988
    (by decide) (by decide) down5Chunk33 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 14) 1 28254355 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 13) 2 47486789 16927988 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 47486789 16927988 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 47486789 16927988
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 13) 1 28745808 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 12) 2 47486789 16927988 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 47486789 16927988 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 47486789 16927988
    (by decide) (by decide) down5Chunk37 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 12) 1 29291144 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 11) 2 47486789 16927988 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 47486789 16927988 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 47486789 16927988
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 11) 1 29485550 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 10) 2 47486789 16927988 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 47486789 16927988 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 47486789 16927988
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 9) 3 64414777 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 3 64414777 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 3 64414777 0
    (by decide) (by decide) down5Chunk32 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 15) 2 47722725 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 15) 1 28190772 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 14) 2 47722725 16692052 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 47722725 16692052 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 47722725 16692052
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 14) 1 28490291 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 13) 2 47722725 16692052 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 47722725 16692052 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 47722725 16692052
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 13) 1 28981744 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 12) 2 47722725 16692052 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 47722725 16692052 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 47722725 16692052
    (by decide) (by decide) down5Chunk49 down5Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 12) 1 29527080 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 11) 2 47722725 16692052 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 47722725 16692052 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 47722725 16692052
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 11) 1 29721486 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 10) 2 47722725 16692052 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 47722725 16692052 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 47722725 16692052
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 10) 1 30794737 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 9) 2 47722725 16692052 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 47722725 16692052 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 47722725 16692052
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 8) 3 64414777 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 3 64414777 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 3 64414777 0
    (by decide) (by decide) down5Chunk44 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 15) 2 48217102 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 15) 1 28685149 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 14) 2 48217102 16197675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 48217102 16197675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 48217102 16197675
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 14) 1 28984668 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 13) 2 48217102 16197675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 48217102 16197675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 48217102 16197675
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 13) 1 29476121 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 12) 2 48217102 16197675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 48217102 16197675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 48217102 16197675
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 12) 1 30021457 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 11) 2 48217102 16197675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 48217102 16197675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 48217102 16197675
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 11) 1 30215863 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 10) 2 48217102 16197675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 48217102 16197675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 48217102 16197675
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 10) 1 31289114 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 9) 2 48217102 16197675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 48217102 16197675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 48217102 16197675
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 9) 1 31525050 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 8) 2 48217102 16197675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 48217102 16197675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 48217102 16197675
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 7) 3 64414777 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 3 64414777 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 3 64414777 0
    (by decide) (by decide) down5Chunk58 down5Chunk73

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 15) 2 48475855 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 15) 1 28943902 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 14) 2 48475855 15938922 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 48475855 15938922 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 48475855 15938922
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 14) 1 29243421 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 13) 2 48475855 15938922 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 48475855 15938922 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 48475855 15938922
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 13) 1 29734874 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 12) 2 48475855 15938922 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 48475855 15938922 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 48475855 15938922
    (by decide) (by decide) down5Chunk79 down5Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 12) 1 30280210 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 11) 2 48475855 15938922 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 48475855 15938922 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 48475855 15938922
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 11) 1 30474616 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 10) 2 48475855 15938922 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 48475855 15938922 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 48475855 15938922
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 10) 1 31547867 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 9) 2 48475855 15938922 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 48475855 15938922 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 48475855 15938922
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 9) 1 31783803 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 8) 2 48475855 15938922 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 48475855 15938922 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 48475855 15938922
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 8) 1 32278180 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 7) 2 48475855 15938922 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 48475855 15938922 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 48475855 15938922
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 6) 3 64414777 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 3 64414777 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 3 64414777 0
    (by decide) (by decide) down5Chunk74 down5Chunk91

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 15) 2 50200356 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 15) 1 30668403 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 14) 2 50200356 14214421 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 50200356 14214421 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 50200356 14214421
    (by decide) (by decide) down5Chunk93 down5Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 14) 1 30967922 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 13) 2 50200356 14214421 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 50200356 14214421 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 50200356 14214421
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 13) 1 31459375 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 12) 2 50200356 14214421 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 50200356 14214421 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 50200356 14214421
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 12) 1 32004711 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 11) 2 50200356 14214421 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 50200356 14214421 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 50200356 14214421
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 11) 1 32199117 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 10) 2 50200356 14214421 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 50200356 14214421 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 50200356 14214421
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 10) 1 33272368 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 9) 2 50200356 14214421 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 50200356 14214421 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 50200356 14214421
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 9) 1 33508304 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 8) 2 50200356 14214421 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 50200356 14214421 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 50200356 14214421
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 8) 1 34002681 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 7) 2 50200356 14214421 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 50200356 14214421 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 50200356 14214421
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 7) 1 34261434 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 6) 2 50200356 14214421 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 50200356 14214421 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 50200356 14214421
    (by decide) (by decide) down5Chunk109 down5Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 5) 3 64414777 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 3 64414777 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 3 64414777 0
    (by decide) (by decide) down5Chunk92 down5Chunk111

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 15) 2 52245581 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 15) 1 32713628 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 14) 2 52245581 12169196 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 52245581 12169196 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 52245581 12169196
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 14) 1 33013147 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 13) 2 52245581 12169196 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 52245581 12169196 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 52245581 12169196
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 13) 1 33504600 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 12) 2 52245581 12169196 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 52245581 12169196 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 52245581 12169196
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 12) 1 34049936 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 11) 2 52245581 12169196 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 52245581 12169196 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 52245581 12169196
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 11) 1 34244342 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 10) 2 52245581 12169196 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 52245581 12169196 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 52245581 12169196
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 10) 1 35317593 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 9) 2 52245581 12169196 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 52245581 12169196 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 52245581 12169196
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 9) 1 35553529 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 8) 2 52245581 12169196 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 52245581 12169196 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 52245581 12169196
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 8) 1 36047906 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 7) 2 52245581 12169196 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 52245581 12169196 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 52245581 12169196
    (by decide) (by decide) down5Chunk127 down5Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 7) 1 36306659 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 6) 2 52245581 12169196 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 52245581 12169196 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 52245581 12169196
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 6) 1 38031160 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 5) 2 52245581 12169196 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 52245581 12169196 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 52245581 12169196
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 4) 3 64414777 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 3 64414777 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 3 64414777 0
    (by decide) (by decide) down5Chunk112 down5Chunk133

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 15) 2 53005016 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 15) 1 33473063 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 14) 2 53005016 11409761 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 53005016 11409761 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 53005016 11409761
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 14) 1 33772582 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 13) 2 53005016 11409761 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 53005016 11409761 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 53005016 11409761
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 13) 1 34264035 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 12) 2 53005016 11409761 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 53005016 11409761 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 53005016 11409761
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 12) 1 34809371 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 11) 2 53005016 11409761 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 53005016 11409761 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 53005016 11409761
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 11) 1 35003777 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 10) 2 53005016 11409761 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 53005016 11409761 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 53005016 11409761
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 10) 1 36077028 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 9) 2 53005016 11409761 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 53005016 11409761 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 53005016 11409761
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 9) 1 36312964 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 8) 2 53005016 11409761 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 53005016 11409761 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 53005016 11409761
    (by decide) (by decide) down5Chunk147 down5Chunk148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 8) 1 36807341 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 7) 2 53005016 11409761 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 53005016 11409761 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 53005016 11409761
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 7) 1 37066094 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 6) 2 53005016 11409761 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 53005016 11409761 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 53005016 11409761
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 6) 1 38790595 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 5) 2 53005016 11409761 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 53005016 11409761 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 53005016 11409761
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 5) 1 40835820 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 4) 2 53005016 11409761 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 53005016 11409761 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 53005016 11409761
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 3) 3 64414777 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 3 64414777 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 3 64414777 0
    (by decide) (by decide) down5Chunk134 down5Chunk157

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 15) 2 53400102 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 15) 1 33868149 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 14) 2 53400102 11014675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 53400102 11014675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 53400102 11014675
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 14) 1 34167668 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 13) 2 53400102 11014675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 53400102 11014675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 53400102 11014675
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 13) 1 34659121 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 12) 2 53400102 11014675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 53400102 11014675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 53400102 11014675
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 12) 1 35204457 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 11) 2 53400102 11014675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 53400102 11014675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 53400102 11014675
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 11) 1 35398863 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 10) 2 53400102 11014675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 53400102 11014675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 53400102 11014675
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 10) 1 36472114 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 9) 2 53400102 11014675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 53400102 11014675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 53400102 11014675
    (by decide) (by decide) down5Chunk169 down5Chunk170

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 9) 1 36708050 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 8) 2 53400102 11014675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 53400102 11014675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 53400102 11014675
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 8) 1 37202427 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 7) 2 53400102 11014675 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 53400102 11014675 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 53400102 11014675
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 7) 1 37461180 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 6) 2 53400102 11014675 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 53400102 11014675 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 53400102 11014675
    (by decide) (by decide) down5Chunk175 down5Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 6) 1 39185681 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 5) 2 53400102 11014675 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 53400102 11014675 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 53400102 11014675
    (by decide) (by decide) down5Chunk177 down5Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 5) 1 41230906 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 4) 2 53400102 11014675 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 53400102 11014675 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 53400102 11014675
    (by decide) (by decide) down5Chunk179 down5Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan (hit5) (downCost.drop 4) 1 41990341 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan (hit5) (downCost.drop 3) 2 53400102 11014675 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 2 53400102 11014675 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 2 53400102 11014675
    (by decide) (by decide) down5Chunk181 down5Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan (hit5) (downCost.drop 2) 3 64414777 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 3 64414777 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 3 64414777 0
    (by decide) (by decide) down5Chunk158 down5Chunk183

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan (hit5) (downCost.drop 15) 2 54221923 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan (hit5) (downCost.drop 15) 1 34689970 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan (hit5) (downCost.drop 14) 2 54221923 10192854 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 54221923 10192854 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 54221923 10192854
    (by decide) (by decide) down5Chunk185 down5Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk188 : scan (hit5) (downCost.drop 14) 1 34989489 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk189 : scan (hit5) (downCost.drop 13) 2 54221923 10192854 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 54221923 10192854 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 54221923 10192854
    (by decide) (by decide) down5Chunk187 down5Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk190 : scan (hit5) (downCost.drop 13) 1 35480942 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk191 : scan (hit5) (downCost.drop 12) 2 54221923 10192854 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 54221923 10192854 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 54221923 10192854
    (by decide) (by decide) down5Chunk189 down5Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk192 : scan (hit5) (downCost.drop 12) 1 36026278 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk193 : scan (hit5) (downCost.drop 11) 2 54221923 10192854 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 54221923 10192854 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 54221923 10192854
    (by decide) (by decide) down5Chunk191 down5Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk194 : scan (hit5) (downCost.drop 11) 1 36220684 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk195 : scan (hit5) (downCost.drop 10) 2 54221923 10192854 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 54221923 10192854 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 54221923 10192854
    (by decide) (by decide) down5Chunk193 down5Chunk194

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk196 : scan (hit5) (downCost.drop 10) 1 37293935 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk197 : scan (hit5) (downCost.drop 9) 2 54221923 10192854 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 54221923 10192854 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 54221923 10192854
    (by decide) (by decide) down5Chunk195 down5Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk198 : scan (hit5) (downCost.drop 9) 1 37529871 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk199 : scan (hit5) (downCost.drop 8) 2 54221923 10192854 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 54221923 10192854 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 54221923 10192854
    (by decide) (by decide) down5Chunk197 down5Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk200 : scan (hit5) (downCost.drop 8) 1 38024248 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk201 : scan (hit5) (downCost.drop 7) 2 54221923 10192854 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 54221923 10192854 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 54221923 10192854
    (by decide) (by decide) down5Chunk199 down5Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk202 : scan (hit5) (downCost.drop 7) 1 38283001 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk203 : scan (hit5) (downCost.drop 6) 2 54221923 10192854 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 54221923 10192854 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 54221923 10192854
    (by decide) (by decide) down5Chunk201 down5Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk204 : scan (hit5) (downCost.drop 6) 1 40007502 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk205 : scan (hit5) (downCost.drop 5) 2 54221923 10192854 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 54221923 10192854 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 54221923 10192854
    (by decide) (by decide) down5Chunk203 down5Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk206 : scan (hit5) (downCost.drop 5) 1 42052727 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk207 : scan (hit5) (downCost.drop 4) 2 54221923 10192854 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 54221923 10192854 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 54221923 10192854
    (by decide) (by decide) down5Chunk205 down5Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk208 : scan (hit5) (downCost.drop 4) 1 42812162 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk209 : scan (hit5) (downCost.drop 3) 2 54221923 10192854 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 2 54221923 10192854 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 2 54221923 10192854
    (by decide) (by decide) down5Chunk207 down5Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk210 : scan (hit5) (downCost.drop 3) 1 43207248 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk211 : scan (hit5) (downCost.drop 2) 2 54221923 10192854 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 2 54221923 10192854 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 2 54221923 10192854
    (by decide) (by decide) down5Chunk209 down5Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk212 : scan (hit5) (downCost.drop 1) 3 64414777 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 2) 3 64414777 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 2) 3 64414777 0
    (by decide) (by decide) down5Chunk184 down5Chunk211

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk213 : scan (hit5) (downCost.drop 15) 2 55536561 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk214 : scan (hit5) (downCost.drop 15) 1 36004608 28410169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk215 : scan (hit5) (downCost.drop 14) 2 55536561 8878216 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 55536561 8878216 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 55536561 8878216
    (by decide) (by decide) down5Chunk213 down5Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk216 : scan (hit5) (downCost.drop 14) 1 36304127 28110650 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk217 : scan (hit5) (downCost.drop 13) 2 55536561 8878216 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 55536561 8878216 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 55536561 8878216
    (by decide) (by decide) down5Chunk215 down5Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk218 : scan (hit5) (downCost.drop 13) 1 36795580 27619197 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk219 : scan (hit5) (downCost.drop 12) 2 55536561 8878216 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 55536561 8878216 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 55536561 8878216
    (by decide) (by decide) down5Chunk217 down5Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk220 : scan (hit5) (downCost.drop 12) 1 37340916 27073861 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk221 : scan (hit5) (downCost.drop 11) 2 55536561 8878216 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 55536561 8878216 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 55536561 8878216
    (by decide) (by decide) down5Chunk219 down5Chunk220

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk222 : scan (hit5) (downCost.drop 11) 1 37535322 26879455 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk223 : scan (hit5) (downCost.drop 10) 2 55536561 8878216 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 55536561 8878216 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 55536561 8878216
    (by decide) (by decide) down5Chunk221 down5Chunk222

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk224 : scan (hit5) (downCost.drop 10) 1 38608573 25806204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk225 : scan (hit5) (downCost.drop 9) 2 55536561 8878216 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 55536561 8878216 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 55536561 8878216
    (by decide) (by decide) down5Chunk223 down5Chunk224

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk226 : scan (hit5) (downCost.drop 9) 1 38844509 25570268 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk227 : scan (hit5) (downCost.drop 8) 2 55536561 8878216 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 55536561 8878216 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 55536561 8878216
    (by decide) (by decide) down5Chunk225 down5Chunk226

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk228 : scan (hit5) (downCost.drop 8) 1 39338886 25075891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk229 : scan (hit5) (downCost.drop 7) 2 55536561 8878216 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 55536561 8878216 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 55536561 8878216
    (by decide) (by decide) down5Chunk227 down5Chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk230 : scan (hit5) (downCost.drop 7) 1 39597639 24817138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk231 : scan (hit5) (downCost.drop 6) 2 55536561 8878216 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 55536561 8878216 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 55536561 8878216
    (by decide) (by decide) down5Chunk229 down5Chunk230

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk232 : scan (hit5) (downCost.drop 6) 1 41322140 23092637 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk233 : scan (hit5) (downCost.drop 5) 2 55536561 8878216 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 55536561 8878216 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 55536561 8878216
    (by decide) (by decide) down5Chunk231 down5Chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk234 : scan (hit5) (downCost.drop 5) 1 43367365 21047412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk235 : scan (hit5) (downCost.drop 4) 2 55536561 8878216 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 55536561 8878216 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 55536561 8878216
    (by decide) (by decide) down5Chunk233 down5Chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk236 : scan (hit5) (downCost.drop 4) 1 44126800 20287977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk237 : scan (hit5) (downCost.drop 3) 2 55536561 8878216 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 2 55536561 8878216 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 2 55536561 8878216
    (by decide) (by decide) down5Chunk235 down5Chunk236

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk238 : scan (hit5) (downCost.drop 3) 1 44521886 19892891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk239 : scan (hit5) (downCost.drop 2) 2 55536561 8878216 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 2 55536561 8878216 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 2 55536561 8878216
    (by decide) (by decide) down5Chunk237 down5Chunk238

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk240 : scan (hit5) (downCost.drop 2) 1 45343707 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk241 : scan (hit5) (downCost.drop 1) 2 55536561 8878216 = false := by
  change scan (hit5) (10192854 :: downCost.drop 2) 2 55536561 8878216 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 2) 2 55536561 8878216
    (by decide) (by decide) down5Chunk239 down5Chunk240

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 64414777 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 1) 3 64414777 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 1) 3 64414777 0
    (by decide) (by decide) down5Chunk212 down5Chunk241

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 250017334 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 250017334 97004149 3 5 30085745 32589372 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := SparseExchangePoints.answer
