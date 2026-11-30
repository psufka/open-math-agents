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
private theorem qBound : ∀ q ∈ queries, q ≤ 249949096+97072387 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 26540019 then (if q < 21336705 then (if q < 19342803 then (if q < 18241115 then (if q < 17786820 then (if q < 17490970 then (if q < 17413681 then (if q < 17376390 then (if q < 17375812 then (q == 17354099) else (q == 17375812)) else (if q < 17385002 then (q == 17376390) else (if q < 17397198 then (q == 17385002) else (q == 17397198)))) else (if q < 17444100 then (if q < 17436563 then (q == 17413681) else (q == 17436563)) else (if q < 17462801 then (q == 17444100) else (if q < 17465742 then (q == 17462801) else (q == 17465742))))) else (if q < 17641243 then (if q < 17555100 then (if q < 17493580 then (q == 17490970) else (q == 17493580)) else (if q < 17573042 then (q == 17555100) else (if q < 17636541 then (q == 17573042) else (q == 17636541)))) else (if q < 17708953 then (if q < 17706343 then (q == 17641243) else (q == 17706343)) else (if q < 17709531 then (q == 17708953) else (if q < 17786242 then (q == 17709531) else (q == 17786242)))))) else (if q < 17966079 then (if q < 17836971 then (if q < 17796273 then (if q < 17795374 then (q == 17786820) else (q == 17795374)) else (if q < 17798883 then (q == 17796273) else (if q < 17811341 then (q == 17798883) else (q == 17811341)))) else (if q < 17904076 then (if q < 17838473 then (q == 17836971) else (q == 17838473)) else (if q < 17916272 then (q == 17904076) else (if q < 17956151 then (q == 17916272) else (q == 17956151))))) else (if q < 18052514 then (if q < 18020894 then (if q < 17971774 then (q == 17966079) else (q == 17971774)) else (if q < 18027915 then (q == 18020894) else (if q < 18051673 then (q == 18027915) else (q == 18051673)))) else (if q < 18160317 then (if q < 18144733 then (q == 18052514) else (q == 18144733)) else (if q < 18161216 then (q == 18160317) else (if q < 18221771 then (q == 18161216) else (q == 18221771))))))) else (if q < 18823729 then (if q < 18474365 then (if q < 18388778 then (if q < 18272500 then (if q < 18269598 then (q == 18241115) else (q == 18269598)) else (if q < 18277135 then (q == 18272500) else (if q < 18339027 then (q == 18277135) else (q == 18339027)))) else (if q < 18439696 then (if q < 18391680 then (q == 18388778) else (q == 18391680)) else (if q < 18455845 then (q == 18439696) else (if q < 18456488 then (q == 18455845) else (q == 18456488))))) else (if q < 18685198 then (if q < 18567488 then (if q < 18558876 then (q == 18474365) else (q == 18558876)) else (if q < 18570747 then (q == 18567488) else (if q < 18586008 then (q == 18570747) else (q == 18586008)))) else (if q < 18721919 then (if q < 18719309 then (q == 18685198) else (q == 18719309)) else (if q < 18799208 then (q == 18721919) else (if q < 18802016 then (q == 18799208) else (q == 18802016)))))) else (if q < 19086562 then (if q < 18928660 then (if q < 18907209 then (if q < 18892017 then (q == 18823729) else (q == 18892017)) else (if q < 18909819 then (q == 18907209) else (if q < 18910718 then (q == 18909819) else (q == 18910718)))) else (if q < 18977860 then (if q < 18969306 then (q == 18928660) else (q == 18969306)) else (if q < 19020035 then (q == 18977860) else (if q < 19020959 then (q == 19020035) else (q == 19020959))))) else (if q < 19240350 then (if q < 19175607 then (if q < 19154260 then (q == 19086562) else (q == 19154260)) else (if q < 19203380 then (q == 19175607) else (if q < 19234159 then (q == 19203380) else (q == 19234159)))) else (if q < 19284888 then (if q < 19243291 then (q == 19240350) else (if q < 19252896 then (q == 19243291) else (q == 19252896))) else (if q < 19292425 then (q == 19284888) else (if q < 19321090 then (q == 19292425) else (q == 19321090)))))))) else (if q < 20333478 then (if q < 19879183 then (if q < 19571264 then (if q < 19452084 then (if q < 19364189 then (if q < 19351993 then (q == 19342803) else (q == 19351993)) else (if q < 19404068 then (q == 19364189) else (if q < 19432733 then (q == 19404068) else (q == 19432733)))) else (if q < 19468811 then (if q < 19459621 then (q == 19452084) else (q == 19459621)) else (if q < 19486753 then (q == 19468811) else (if q < 19549551 then (q == 19486753) else (q == 19549551))))) else (if q < 19685523 then (if q < 19608234 then (if q < 19603532 then (q == 19571264) else (q == 19603532)) else (if q < 19656851 then (q == 19608234) else (if q < 19657354 then (q == 19656851) else (q == 19657354)))) else (if q < 19753233 then (if q < 19725052 then (q == 19685523) else (q == 19725052)) else (if q < 19768494 then (q == 19753233) else (if q < 19803962 then (q == 19768494) else (q == 19803962)))))) else (if q < 20018664 then (if q < 19922499 then (if q < 19904405 then (if q < 19901795 then (q == 19879183) else (q == 19901795)) else (if q < 19919597 then (q == 19904405) else (if q < 19922282 then (q == 19919597) else (q == 19922282)))) else (if q < 19981694 then (if q < 19923142 then (q == 19922499) else (q == 19923142)) else (if q < 19987885 then (q == 19981694) else (if q < 19990826 then (q == 19987885) else (q == 19990826))))) else (if q < 20111724 then (if q < 20039960 then (if q < 20032423 then (q == 20018664) else (q == 20032423)) else (if q < 20089695 then (q == 20039960) else (if q < 20092305 then (q == 20089695) else (q == 20092305)))) else (if q < 20236589 then (if q < 20161625 then (q == 20111724) else (q == 20161625)) else (if q < 20244126 then (q == 20236589) else (if q < 20252738 then (q == 20244126) else (q == 20252738))))))) else (if q < 20868009 then (if q < 20669239 then (if q < 20422836 then (if q < 20355769 then (if q < 20355126 then (q == 20333478) else (q == 20355126)) else (if q < 20373967 then (q == 20355769) else (if q < 20376577 then (q == 20373967) else (q == 20376577)))) else (if q < 20472587 then (if q < 20425777 then (q == 20422836) else (q == 20425777)) else (if q < 20534479 then (q == 20472587) else (if q < 20651297 then (q == 20534479) else (q == 20651297))))) else (if q < 20766199 then (if q < 20670034 then (if q < 20669817 then (q == 20669239) else (q == 20669817)) else (if q < 20672644 then (q == 20670034) else (if q < 20700813 then (q == 20672644) else (q == 20700813)))) else (if q < 20790720 then (if q < 20769007 then (q == 20766199) else (q == 20769007)) else (if q < 20839840 then (q == 20790720) else (if q < 20841329 then (q == 20839840) else (q == 20841329)))))) else (if q < 21102661 then (if q < 20934670 then (if q < 20907538 then (if q < 20891571 then (q == 20868009) else (q == 20891571)) else (if q < 20918738 then (q == 20907538) else (if q < 20926275 then (q == 20918738) else (q == 20926275)))) else (if q < 21000273 then (if q < 20934887 then (q == 20934670) else (q == 20934887)) else (if q < 21061669 then (q == 21000273) else (if q < 21102083 then (q == 21061669) else (q == 21102083))))) else (if q < 21173312 then (if q < 21105271 then (if q < 21104768 then (q == 21102661) else (q == 21104768)) else (if q < 21124112 then (q == 21105271) else (if q < 21170371 then (q == 21124112) else (q == 21170371)))) else (if q < 21256514 then (if q < 21201150 then (q == 21173312) else (if q < 21251879 then (q == 21201150) else (q == 21251879))) else (if q < 21259416 then (q == 21256514) else (if q < 21327100 then (q == 21259416) else (q == 21327100))))))))) else (if q < 23630676 then (if q < 22349093 then (if q < 21781395 then (if q < 21487877 then (if q < 21426612 then (if q < 21367514 then (if q < 21344111 then (q == 21336705) else (q == 21344111)) else (if q < 21371059 then (q == 21367514) else (if q < 21419075 then (q == 21371059) else (q == 21419075)))) else (if q < 21435802 then (if q < 21435224 then (q == 21426612) else (q == 21435224)) else (if q < 21448348 then (q == 21435802) else (if q < 21453744 then (q == 21448348) else (q == 21453744))))) else (if q < 21682205 then (if q < 21537612 then (if q < 21516542 then (q == 21487877) else (q == 21516542)) else (if q < 21538255 then (q == 21537612) else (if q < 21655073 then (q == 21538255) else (q == 21655073)))) else (if q < 21692043 then (if q < 21682422 then (q == 21682205) else (q == 21682422)) else (if q < 21769332 then (q == 21692043) else (if q < 21778785 then (q == 21769332) else (q == 21778785)))))) else (if q < 22115049 then (if q < 21999414 then (if q < 21886588 then (if q < 21852303 then (q == 21781395) else (q == 21852303)) else (if q < 21938663 then (q == 21886588) else (if q < 21948685 then (q == 21938663) else (q == 21948685)))) else (if q < 22006951 then (if q < 22003406 then (q == 21999414) else (q == 22003406)) else (if q < 22074057 then (q == 22006951) else (if q < 22074635 then (q == 22074057) else (q == 22074635))))) else (if q < 22269194 then (if q < 22117951 then (if q < 22117156 then (q == 22115049) else (q == 22117156)) else (if q < 22135893 then (q == 22117951) else (if q < 22182759 then (q == 22135893) else (q == 22182759)))) else (if q < 22285147 then (if q < 22271804 then (q == 22269194) else (q == 22271804)) else (if q < 22287757 then (q == 22285147) else (if q < 22339488 then (q == 22287757) else (q == 22339488))))))) else (if q < 22951818 then (if q < 22636230 then (if q < 22509586 then (if q < 22439000 then (if q < 22374192 then (q == 22349093) else (q == 22374192)) else (if q < 22439578 then (q == 22439000) else (if q < 22448190 then (q == 22439578) else (q == 22448190)))) else (if q < 22550000 then (if q < 22528930 then (q == 22509586) else (q == 22528930)) else (if q < 22568520 then (q == 22550000) else (if q < 22618288 then (q == 22568520) else (q == 22618288))))) else (if q < 22858562 then (if q < 22704431 then (if q < 22701821 then (q == 22636230) else (q == 22701821)) else (if q < 22781720 then (q == 22704431) else (if q < 22784622 then (q == 22781720) else (q == 22784622)))) else (if q < 22874529 then (if q < 22864691 then (q == 22858562) else (q == 22864691)) else (if q < 22901661 then (q == 22874529) else (if q < 22901878 then (q == 22901661) else (q == 22901878)))))) else (if q < 23297535 then (if q < 23087023 then (if q < 23018696 then (if q < 23002547 then (q == 22951818) else (q == 23002547)) else (if q < 23019339 then (q == 23018696) else (if q < 23069074 then (q == 23019339) else (q == 23069074)))) else (if q < 23130339 then (if q < 23121727 then (q == 23087023) else (q == 23121727)) else (if q < 23185892 then (q == 23130339) else (if q < 23257121 then (q == 23185892) else (q == 23257121))))) else (if q < 23454868 then (if q < 23386580 then (if q < 23334505 then (q == 23297535) else (q == 23334505)) else (if q < 23451323 then (q == 23386580) else (if q < 23451966 then (q == 23451323) else (q == 23451966)))) else (if q < 23540711 then (if q < 23521974 then (q == 23454868) else (if q < 23532157 then (q == 23521974) else (q == 23532157))) else (if q < 23583810 then (q == 23540711) else (if q < 23622064 then (q == 23583810) else (q == 23622064)))))))) else (if q < 25097330 then (if q < 24219702 then (if q < 23964206 then (if q < 23766231 then (if q < 23649413 then (if q < 23649196 then (q == 23630676) else (q == 23649196)) else (if q < 23717111 then (q == 23649413) else (if q < 23751006 then (q == 23717111) else (q == 23751006)))) else (if q < 23884307 then (if q < 23797010 then (q == 23766231) else (q == 23797010)) else (if q < 23886917 then (q == 23884307) else (if q < 23905654 then (q == 23886917) else (q == 23905654))))) else (if q < 24041048 then (if q < 23973338 then (if q < 23970397 then (q == 23964206) else (q == 23970397)) else (if q < 24014935 then (q == 23973338) else (if q < 24022472 then (q == 24014935) else (q == 24022472)))) else (if q < 24084147 then (if q < 24082040 then (q == 24041048) else (q == 24082040)) else (if q < 24134115 then (q == 24084147) else (if q < 24198858 then (q == 24134115) else (q == 24198858)))))) else (if q < 24633809 then (if q < 24463747 then (if q < 24306479 then (if q < 24269509 then (q == 24219702) else (q == 24269509)) else (if q < 24316084 then (q == 24306479) else (if q < 24331345 then (q == 24316084) else (q == 24331345)))) else (if q < 24467256 then (if q < 24464646 then (q == 24463747) else (q == 24464646)) else (if q < 24516991 then (q == 24467256) else (if q < 24544545 then (q == 24516991) else (q == 24544545))))) else (if q < 24748711 then (if q < 24652329 then (if q < 24634452 then (q == 24633809) else (q == 24634452)) else (if q < 24652546 then (q == 24652329) else (if q < 24655156 then (q == 24652546) else (q == 24655156)))) else (if q < 24985687 then (if q < 24831682 then (q == 24748711) else (if q < 24982785 then (q == 24831682) else (q == 24982785))) else (if q < 24988628 then (q == 24985687) else (if q < 25054014 then (q == 24988628) else (q == 25054014))))))) else (if q < 25736163 then (if q < 25418314 then (if q < 25232090 then (if q < 25155824 then (if q < 25152883 then (q == 25097330) else (q == 25152883)) else (if q < 25213249 then (q == 25155824) else (if q < 25214148 then (q == 25213249) else (q == 25214148)))) else (if q < 25353571 then (if q < 25264526 then (q == 25232090) else (q == 25264526)) else (if q < 25381344 then (q == 25353571) else (if q < 25402691 then (q == 25381344) else (q == 25402691))))) else (if q < 25646233 then (if q < 25470389 then (if q < 25430860 then (q == 25418314) else (q == 25430860)) else (if q < 25488965 then (q == 25470389) else (if q < 25624520 then (q == 25488965) else (q == 25624520)))) else (if q < 25664934 then (if q < 25664717 then (q == 25646233) else (q == 25664717)) else (if q < 25667619 then (q == 25664934) else (if q < 25733222 then (q == 25667619) else (q == 25733222)))))) else (if q < 26057147 then (if q < 25931197 then (if q < 25834815 then (if q < 25764001 then (q == 25736163) else (q == 25764001)) else (if q < 25906962 then (q == 25834815) else (if q < 25911664 then (q == 25906962) else (q == 25911664)))) else (if q < 25981926 then (if q < 25960784 then (q == 25931197) else (q == 25960784)) else (if q < 25989463 then (q == 25981926) else (if q < 25998075 then (q == 25989463) else (q == 25998075))))) else (if q < 26217924 then (if q < 26101106 then (if q < 26100463 then (q == 26057147) else (q == 26100463)) else (if q < 26165271 then (q == 26101106) else (if q < 26165849 then (q == 26165271) else (q == 26165849)))) else (if q < 26415154 then (if q < 26236500 then (q == 26217924) else (if q < 26395735 then (q == 26236500) else (q == 26395735))) else (if q < 26430702 then (q == 26415154) else (if q < 26511536 then (q == 26430702) else (q == 26511536)))))))))) else (if q < 34685500 then (if q < 30209084 then (if q < 28190018 then (if q < 27239633 then (if q < 27001851 then (if q < 26680007 then (if q < 26600800 then (if q < 26547556 then (q == 26540019) else (q == 26547556)) else (if q < 26636908 then (q == 26600800) else (if q < 26659199 then (q == 26636908) else (q == 26659199)))) else (if q < 26847203 then (if q < 26745610 then (q == 26680007) else (q == 26745610)) else (if q < 26847998 then (q == 26847203) else (if q < 26850608 then (q == 26847998) else (q == 26850608))))) else (if q < 27143270 then (if q < 27072437 then (if q < 27069535 then (q == 27001851) else (q == 27069535)) else (if q < 27094150 then (q == 27072437) else (if q < 27112851 then (q == 27094150) else (q == 27112851)))) else (if q < 27180240 then (if q < 27178237 then (q == 27143270) else (q == 27178237)) else (if q < 27181139 then (q == 27180240) else (if q < 27199081 then (q == 27181139) else (q == 27199081)))))) else (if q < 27722505 then (if q < 27514669 then (if q < 27408701 then (if q < 27348335 then (q == 27239633) else (q == 27348335)) else (if q < 27427542 then (q == 27408701) else (if q < 27437380 then (q == 27427542) else (q == 27437380)))) else (if q < 27613188 then (if q < 27559944 then (q == 27514669) else (q == 27559944)) else (if q < 27631708 then (q == 27613188) else (if q < 27631925 then (q == 27631708) else (q == 27631925))))) else (if q < 27860386 then (if q < 27748743 then (if q < 27730042 then (q == 27722505) else (q == 27730042)) else (if q < 27819972 then (q == 27748743) else (if q < 27841685 then (q == 27819972) else (q == 27841685)))) else (if q < 27995473 then (if q < 27927775 then (q == 27860386) else (q == 27927775)) else (if q < 28084825 then (q == 27995473) else (if q < 28184915 then (q == 28084825) else (q == 28184915))))))) else (if q < 29079842 then (if q < 28591187 then (if q < 28360723 then (if q < 28193527 then (if q < 28192628 then (q == 28190018) else (q == 28192628)) else (if q < 28252021 then (q == 28193527) else (if q < 28313857 then (q == 28252021) else (q == 28313857)))) else (if q < 28447158 then (if q < 28362726 then (q == 28360723) else (q == 28362726)) else (if q < 28449768 then (q == 28447158) else (if q < 28527057 then (q == 28449768) else (q == 28527057))))) else (if q < 28814194 then (if q < 28646998 then (if q < 28603899 then (q == 28591187) else (q == 28603899)) else (if q < 28742430 then (q == 28646998) else (if q < 28743008 then (q == 28742430) else (q == 28743008)))) else (if q < 28940163 then (if q < 28832360 then (q == 28814194) else (q == 28832360)) else (if q < 29007861 then (q == 28940163) else (if q < 29036526 then (q == 29007861) else (q == 29036526)))))) else (if q < 29637935 then (if q < 29372504 then (if q < 29177959 then (if q < 29110261 then (q == 29079842) else (q == 29110261)) else (if q < 29196660 then (q == 29177959) else (if q < 29197303 then (q == 29196660) else (q == 29197303)))) else (if q < 29375692 then (if q < 29375114 then (q == 29372504) else (q == 29375114)) else (if q < 29394533 then (q == 29375692) else (if q < 29526935 then (q == 29394533) else (q == 29526935))))) else (if q < 29925494 then (if q < 29718675 then (if q < 29715734 then (q == 29637935) else (q == 29715734)) else (if q < 29755396 then (q == 29718675) else (if q < 29827377 then (q == 29755396) else (q == 29827377)))) else (if q < 30051816 then (if q < 29943296 then (q == 29925494) else (if q < 29944195 then (q == 29943296) else (q == 29944195))) else (if q < 30122649 then (q == 30051816) else (if q < 30190347 then (q == 30122649) else (q == 30190347)))))))) else (if q < 32285356 then (if q < 31163651 then (if q < 30709421 then (if q < 30388080 then (if q < 30273827 then (if q < 30219012 then (q == 30209084) else (q == 30219012)) else (if q < 30276437 then (q == 30273827) else (if q < 30385470 then (q == 30276437) else (q == 30385470)))) else (if q < 30494048 then (if q < 30397666 then (q == 30388080) else (q == 30397666)) else (if q < 30558178 then (q == 30494048) else (if q < 30641711 then (q == 30558178) else (q == 30641711))))) else (if q < 30958586 then (if q < 30799351 then (if q < 30728122 then (q == 30709421) else (q == 30728122)) else (if q < 30820421 then (q == 30799351) else (if q < 30937882 then (q == 30820421) else (q == 30937882)))) else (if q < 31023972 then (if q < 30974852 then (q == 30958586) else (q == 30974852)) else (if q < 31052141 then (q == 31023972) else (if q < 31125782 then (q == 31052141) else (q == 31125782)))))) else (if q < 31721744 then (if q < 31458923 then (if q < 31391213 then (if q < 31286215 then (q == 31163651) else (q == 31286215)) else (if q < 31410054 then (q == 31391213) else (if q < 31456313 then (q == 31410054) else (q == 31456313)))) else (if q < 31570566 then (if q < 31567956 then (q == 31458923) else (q == 31567956)) else (if q < 31657001 then (q == 31570566) else (if q < 31706121 then (q == 31657001) else (q == 31706121))))) else (if q < 31911186 then (if q < 31802484 then (if q < 31722387 then (q == 31721744) else (q == 31722387)) else (if q < 31824197 then (q == 31802484) else (if q < 31910287 then (q == 31824197) else (q == 31910287)))) else (if q < 32176039 then (if q < 32138748 then (q == 31911186) else (if q < 32157338 then (q == 32138748) else (q == 32157338))) else (if q < 32206458 then (q == 32176039) else (if q < 32234627 then (q == 32206458) else (q == 32234627))))))) else (if q < 33358204 then (if q < 32904230 then (if q < 32471889 then (if q < 32404536 then (if q < 32292893 then (q == 32285356) else (q == 32292893)) else (if q < 32468701 then (q == 32404536) else (if q < 32469279 then (q == 32468701) else (q == 32469279)))) else (if q < 32725520 then (if q < 32573699 then (q == 32471889) else (q == 32573699)) else (if q < 32734132 then (q == 32725520) else (if q < 32814872 then (q == 32734132) else (q == 32814872))))) else (if q < 33092773 then (if q < 32922675 then (if q < 32904873 then (q == 32904230) else (q == 32904873)) else (if q < 32923574 then (q == 32922675) else (if q < 32925577 then (q == 32923574) else (q == 32925577)))) else (if q < 33253206 then (if q < 33154038 then (q == 33092773) else (q == 33154038)) else (if q < 33305281 then (q == 33253206) else (if q < 33321234 then (q == 33305281) else (q == 33321234)))))) else (if q < 33935138 then (if q < 33673112 then (if q < 33481667 then (if q < 33377045 then (q == 33358204) else (q == 33377045)) else (if q < 33651765 then (q == 33481667) else (if q < 33654375 then (q == 33651765) else (q == 33654375)))) else (if q < 33740810 then (if q < 33737908 then (q == 33673112) else (q == 33737908)) else (if q < 33908006 then (q == 33740810) else (if q < 33916618 then (q == 33908006) else (q == 33916618))))) else (if q < 34367982 then (if q < 33937965 then (if q < 33935355 then (q == 33935138) else (q == 33935355)) else (if q < 34105161 then (q == 33937965) else (if q < 34105739 then (q == 34105161) else (q == 34105739)))) else (if q < 34488345 then (if q < 34370592 then (q == 34367982) else (if q < 34435692 then (q == 34370592) else (q == 34435692))) else (if q < 34540690 then (q == 34488345) else (if q < 34664153 then (q == 34540690) else (q == 34664153))))))))) else (if q < 42008329 then (if q < 37467724 then (if q < 36019164 then (if q < 35288225 then (if q < 35006484 then (if q < 34753198 then (if q < 34701123 then (q == 34685500) else (q == 34701123)) else (if q < 34781863 then (q == 34753198) else (if q < 34920394 then (q == 34781863) else (q == 34920394)))) else (if q < 35118127 then (if q < 35117624 then (q == 35006484) else (q == 35117624)) else (if q < 35121029 then (q == 35118127) else (if q < 35272272 then (q == 35121029) else (q == 35272272))))) else (if q < 35550468 then (if q < 35383272 then (if q < 35339956 then (q == 35288225) else (q == 35339956)) else (if q < 35448658 then (q == 35383272) else (if q < 35500733 then (q == 35448658) else (q == 35500733)))) else (if q < 35688633 then (if q < 35553078 then (q == 35550468) else (q == 35553078)) else (if q < 35704899 then (q == 35688633) else (if q < 35883609 then (q == 35704899) else (q == 35883609)))))) else (if q < 36631144 then (if q < 36300613 then (if q < 36130807 then (if q < 36021774 then (q == 36019164) else (q == 36021774)) else (if q < 36133417 then (q == 36130807) else (if q < 36188970 then (q == 36133417) else (q == 36188970)))) else (if q < 36451791 then (if q < 36387048 then (q == 36300613) else (q == 36387048)) else (if q < 36454401 then (q == 36451791) else (if q < 36522442 then (q == 36454401) else (q == 36522442))))) else (if q < 37031552 then (if q < 36769309 then (if q < 36720189 then (q == 36631144) else (q == 36720189)) else (if q < 36797478 then (q == 36769309) else (if q < 36887385 then (q == 36797478) else (q == 36887385)))) else (if q < 37201936 then (if q < 37136550 then (q == 37031552) else (q == 37136550)) else (if q < 37464179 then (q == 37201936) else (if q < 37467081 then (q == 37464179) else (q == 37467081))))))) else (if q < 39661634 then (if q < 38479469 then (if q < 38213717 then (if q < 37636887 then (if q < 37634277 then (q == 37467724) else (q == 37634277)) else (if q < 37655624 then (q == 37636887) else (if q < 37884085 then (q == 37655624) else (q == 37884085)))) else (if q < 38217226 then (if q < 38214616 then (q == 38213717) else (q == 38214616)) else (if q < 38384422 then (q == 38217226) else (if q < 38470857 then (q == 38384422) else (q == 38470857))))) else (if q < 39226105 then (if q < 38668012 then (if q < 38646665 then (q == 38479469) else (q == 38646665)) else (if q < 38998543 then (q == 38668012) else (if q < 39103541 then (q == 38998543) else (q == 39103541)))) else (if q < 39396203 then (if q < 39227004 then (q == 39226105) else (q == 39227004)) else (if q < 39431170 then (q == 39396203) else (if q < 39483245 then (q == 39431170) else (q == 39483245)))))) else (if q < 40751821 then (if q < 40408591 then (if q < 39851076 then (if q < 39680475 then (q == 39661634) else (q == 39680475)) else (if q < 40113319 then (q == 39851076) else (if q < 40115929 then (q == 40113319) else (q == 40115929)))) else (if q < 40446460 then (if q < 40409169 then (q == 40408591) else (q == 40409169)) else (if q < 40613656 then (q == 40446460) else (if q < 40674022 then (q == 40613656) else (q == 40674022))))) else (if q < 41193995 then (if q < 40863464 then (if q < 40844120 then (q == 40751821) else (q == 40844120)) else (if q < 41085293 then (q == 40863464) else (if q < 41193096 then (q == 41085293) else (q == 41193096)))) else (if q < 41450236 then (if q < 41309914 then (q == 41193995) else (if q < 41421557 then (q == 41309914) else (q == 41421557))) else (if q < 41591655 then (q == 41450236) else (if q < 41856508 then (q == 41591655) else (q == 41856508)))))))) else (if q < 47055251 then (if q < 44571034 then (if q < 43209516 then (if q < 42604043 then (if q < 42199738 then (if q < 42197128 then (q == 42008329) else (q == 42197128)) else (if q < 42375582 then (q == 42199738) else (if q < 42492400 then (q == 42375582) else (q == 42492400)))) else (if q < 42757831 then (if q < 42641013 then (q == 42604043) else (q == 42641013)) else (if q < 42947273 then (q == 42757831) else (if q < 43190815 then (q == 42947273) else (q == 43190815))))) else (if q < 43940317 then (if q < 43388548 then (if q < 43276905 then (q == 43209516) else (q == 43276905)) else (if q < 43505366 then (q == 43388548) else (if q < 43823499 then (q == 43505366) else (q == 43823499)))) else (if q < 44289293 then (if q < 43959054 then (q == 43940317) else (q == 43959054)) else (if q < 44391681 then (q == 44289293) else (if q < 44459391 then (q == 44391681) else (q == 44459391)))))) else (if q < 45734600 then (if q < 45404069 then (if q < 44724822 then (if q < 44687852 then (q == 44571034) else (q == 44687852)) else (if q < 44971442 then (q == 44724822) else (if q < 45176507 then (q == 44971442) else (q == 45176507)))) else (if q < 45471779 then (if q < 45406971 then (q == 45404069) else (q == 45406971)) else (if q < 45472357 then (q == 45471779) else (if q < 45574167 then (q == 45472357) else (q == 45574167))))) else (if q < 46484745 then (if q < 45907308 then (if q < 45737210 then (q == 45734600) else (q == 45737210)) else (if q < 46154506 then (q == 45907308) else (if q < 46419359 then (q == 46154506) else (q == 46419359)))) else (if q < 46917086 then (if q < 46586555 then (q == 46484745) else (if q < 46654843 then (q == 46586555) else (q == 46654843))) else (if q < 46919696 then (q == 46917086) else (if q < 46938433 then (q == 46919696) else (q == 46938433))))))) else (if q < 51217694 then (if q < 49022242 then (if q < 47753666 then (if q < 47371060 then (if q < 47166894 then (q == 47055251) else (q == 47166894)) else (if q < 47487878 then (q == 47371060) else (if q < 47667231 then (q == 47487878) else (q == 47667231)))) else (if q < 48503168 then (if q < 48386350 then (q == 47753666) else (q == 48386350)) else (if q < 48553546 then (q == 48503168) else (if q < 48670364 then (q == 48553546) else (q == 48670364))))) else (if q < 50137018 then (if q < 49250703 then (if q < 49133885 then (q == 49022242) else (q == 49133885)) else (if q < 49454869 then (q == 49250703) else (if q < 50034630 then (q == 49454869) else (q == 50034630)))) else (if q < 50470159 then (if q < 50467257 then (q == 50137018) else (q == 50467257)) else (if q < 50637355 then (q == 50470159) else (if q < 51149406 then (q == 50637355) else (q == 51149406)))))) else (if q < 55758299 then (if q < 53116397 then (if q < 51482547 then (if q < 51479937 then (q == 51217694) else (q == 51479937)) else (if q < 51649743 then (q == 51482547) else (if q < 52230082 then (q == 51649743) else (q == 52230082)))) else (if q < 53674490 then (if q < 53233215 then (q == 53116397) else (q == 53233215)) else (if q < 54856976 then (q == 53674490) else (if q < 55200206 then (q == 54856976) else (q == 55200206))))) else (if q < 58737678 then (if q < 56770687 then (if q < 56212594 then (q == 55758299) else (q == 56212594)) else (if q < 56940785 then (q == 56770687) else (if q < 57953173 then (q == 56940785) else (q == 57953173)))) else (if q < 61503636 then (if q < 59419827 then (q == 58737678) else (if q < 59920164 then (q == 59419827) else (q == 59920164))) else (if q < 62516024 then (q == 61503636) else (if q < 64483015 then (q == 62516024) else (q == 64483015)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 249949096 17295624 hit5) (upCost.drop 0) 5 79776763 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 16) 2 64483015 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 16) 1 44951062 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 15) 2 64483015 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 64483015 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 64483015 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 15) 1 45250581 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 14) 2 64483015 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 64483015 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 64483015 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 14) 1 45742034 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 13) 2 64483015 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 2 64483015 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 2 64483015 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 13) 1 46287370 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 12) 2 64483015 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 13) 2 64483015 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 13) 2 64483015 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 12) 1 46481776 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 11) 2 64483015 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 12) 2 64483015 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 12) 2 64483015 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 11) 1 47555027 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 10) 2 64483015 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 11) 2 64483015 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 11) 2 64483015 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 10) 1 47790963 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 9) 2 64483015 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 10) 2 64483015 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 10) 2 64483015 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 9) 1 48285340 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 8) 2 64483015 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 9) 2 64483015 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 9) 2 64483015 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 8) 1 48544093 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 7) 2 64483015 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 8) 2 64483015 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 8) 2 64483015 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 7) 1 50268594 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 6) 2 64483015 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 7) 2 64483015 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 7) 2 64483015 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 6) 1 52313819 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 5) 2 64483015 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 6) 2 64483015 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 6) 2 64483015 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 5) 1 53073254 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 4) 2 64483015 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 5) 2 64483015 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 5) 2 64483015 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 4) 1 53468340 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 3) 2 64483015 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 4) 2 64483015 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 4) 2 64483015 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 3) 1 54290161 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 2) 2 64483015 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 3) 2 64483015 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 3) 2 64483015 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 2) 1 55604799 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 1) 2 64483015 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 2) 2 64483015 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 2) 2 64483015 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 1) 1 56065607 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 2 64483015 0 = false := by
  change scan (hit5) (8417408 :: downCost.drop 1) 2 64483015 0 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 1) 2 64483015 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 249949096 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 249949096 97072387 2 5 17295624 32589372 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := SparseExchangePoints.answer
