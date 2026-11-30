import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def queries : List ℕ := [322421973,323544330,326724050,326833484,326864294,327126751,329594216,329747681]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 248595793+81151888 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 30715622 then (if q < 25210369 then (if q < 23119915 then (if q < 22133217 then (if q < 21695699 then (if q < 21468059 then (if q < 21366637 then (if q < 21330425 then (if q < 21257859 then (q == 21232472) else (if q < 21327815 then (q == 21257859) else (q == 21327815))) else (if q < 21350865 then (if q < 21344332 then (q == 21330425) else (q == 21344332)) else (if q < 21358594 then (q == 21350865) else (q == 21358594)))) else (if q < 21437249 then (if q < 21383715 then (q == 21366637) else (if q < 21399985 then (q == 21383715) else (q == 21399985))) else (if q < 21453034 then (if q < 21439859 then (q == 21437249) else (q == 21439859)) else (if q < 21468028 then (q == 21453034) else (q == 21468028))))) else (if q < 21576519 then (if q < 21494715 then (if q < 21470669 then (q == 21468059) else (if q < 21484098 then (q == 21470669) else (q == 21484098))) else (if q < 21520102 then (if q < 21498838 then (q == 21494715) else (q == 21498838)) else (if q < 21555862 then (q == 21520102) else (q == 21555862)))) else (if q < 21612176 then (if q < 21584056 then (q == 21576519) else (if q < 21592668 then (q == 21584056) else (q == 21592668))) else (if q < 21685953 then (if q < 21637563 then (q == 21612176) else (q == 21637563)) else (if q < 21693490 then (q == 21685953) else (q == 21693490)))))) else (if q < 21835943 then (if q < 21732912 then (if q < 21709327 then (if q < 21702102 then (q == 21695699) else (if q < 21709275 then (q == 21702102) else (q == 21709275))) else (if q < 21724300 then (if q < 21716763 then (q == 21709327) else (q == 21716763)) else (if q < 21730516 then (q == 21724300) else (q == 21730516)))) else (if q < 21761295 then (if q < 21733126 then (q == 21732912) else (if q < 21758395 then (q == 21733126) else (q == 21758395))) else (if q < 21805133 then (if q < 21786564 then (q == 21761295) else (q == 21786564)) else (if q < 21809406 then (q == 21805133) else (q == 21809406))))) else (if q < 22073092 then (if q < 21986757 then (if q < 21919627 then (q == 21835943) else (if q < 21979220 then (q == 21919627) else (q == 21979220))) else (if q < 22020638 then (if q < 21995369 then (q == 21986757) else (q == 21995369)) else (if q < 22028840 then (q == 22020638) else (q == 22028840)))) else (if q < 22106129 then (if q < 22091867 then (q == 22073092) else (if q < 22098400 then (q == 22091867) else (q == 22098400))) else (if q < 22116782 then (if q < 22114172 then (q == 22106129) else (q == 22114172)) else (if q < 22130607 then (q == 22116782) else (q == 22130607))))))) else (if q < 22596444 then (if q < 22366610 then (if q < 22244860 then (if q < 22213145 then (if q < 22138274 then (q == 22133217) else (if q < 22169084 then (q == 22138274) else (q == 22169084))) else (if q < 22216740 then (if q < 22215563 then (q == 22213145) else (q == 22215563)) else (if q < 22242250 then (q == 22216740) else (q == 22242250)))) else (if q < 22270247 then (if q < 22246373 then (q == 22244860) else (if q < 22267637 then (q == 22246373) else (q == 22267637))) else (if q < 22340203 then (if q < 22326174 then (q == 22270247) else (q == 22326174)) else (if q < 22356984 then (q == 22340203) else (q == 22356984))))) else (if q < 22466689 then (if q < 22445201 then (if q < 22370413 then (q == 22366610) else (if q < 22431541 then (q == 22370413) else (q == 22431541))) else (if q < 22456167 then (if q < 22449637 then (q == 22445201) else (q == 22449637)) else (if q < 22456810 then (q == 22456167) else (q == 22456810)))) else (if q < 22523878 then (if q < 22480447 then (q == 22466689) else (if q < 22508830 then (q == 22480447) else (q == 22508830))) else (if q < 22575391 then (if q < 22554635 then (q == 22523878) else (q == 22554635)) else (if q < 22585445 then (q == 22575391) else (q == 22585445)))))) else (if q < 22903108 then (if q < 22780843 then (if q < 22705878 then (if q < 22619441 then (q == 22596444) else (if q < 22703554 then (q == 22619441) else (q == 22703554))) else (if q < 22742904 then (if q < 22736688 then (q == 22705878) else (q == 22736688)) else (if q < 22775732 then (q == 22742904) else (q == 22775732)))) else (if q < 22847902 then (if q < 22793674 then (q == 22780843) else (if q < 22831632 then (q == 22793674) else (q == 22831632))) else (if q < 22880752 then (if q < 22857019 then (q == 22847902) else (q == 22857019)) else (if q < 22885166 then (q == 22880752) else (q == 22885166))))) else (if q < 22964275 then (if q < 22932015 then (if q < 22908921 then (q == 22903108) else (if q < 22915976 then (q == 22908921) else (q == 22915976))) else (if q < 22934308 then (if q < 22933918 then (q == 22932015) else (q == 22933918)) else (if q < 22960680 then (q == 22934308) else (q == 22960680)))) else (if q < 23073709 then (if q < 22999145 then (q == 22964275) else (if q < 23031973 then (q == 22999145) else (q == 23031973))) else (if q < 23104519 then (if q < 23085480 then (q == 23073709) else (q == 23085480)) else (if q < 23114145 then (q == 23104519) else (q == 23114145)))))))) else (if q < 24218093 then (if q < 23631829 then (if q < 23366762 then (if q < 23206312 then (if q < 23172217 then (if q < 23141407 then (q == 23119915) else (if q < 23142995 then (q == 23141407) else (q == 23142995))) else (if q < 23196375 then (if q < 23178433 then (q == 23172217) else (q == 23178433)) else (if q < 23203702 then (q == 23196375) else (q == 23203702)))) else (if q < 23229128 then (if q < 23214224 then (q == 23206312) else (if q < 23226518 then (q == 23214224) else (q == 23226518))) else (if q < 23335952 then (if q < 23273380 then (q == 23229128) else (q == 23273380)) else (if q < 23338562 then (q == 23335952) else (q == 23338562))))) else (if q < 23559659 then (if q < 23434674 then (if q < 23366976 then (q == 23366762) else (if q < 23369372 then (q == 23366976) else (q == 23369372))) else (if q < 23451089 then (if q < 23450446 then (q == 23434674) else (q == 23450446)) else (if q < 23468555 then (q == 23451089) else (q == 23468555)))) else (if q < 23579167 then (if q < 23562089 then (q == 23559659) else (if q < 23578524 then (q == 23562089) else (q == 23578524))) else (if q < 23604554 then (if q < 23603911 then (q == 23579167) else (q == 23603911)) else (if q < 23629219 then (q == 23604554) else (q == 23629219)))))) else (if q < 23976663 then (if q < 23867450 then (if q < 23715554 then (if q < 23669093 then (q == 23631829) else (if q < 23699903 then (q == 23669093) else (q == 23699903))) else (if q < 23788120 then (if q < 23779508 then (q == 23715554) else (q == 23779508)) else (if q < 23818330 then (q == 23788120) else (q == 23818330)))) else (if q < 23919752 then (if q < 23888942 then (q == 23867450) else (if q < 23897554 then (q == 23888942) else (q == 23897554))) else (if q < 23962360 then (if q < 23928364 then (q == 23919752) else (q == 23928364)) else (if q < 23971795 then (q == 23962360) else (q == 23971795))))) else (if q < 24182209 then (if q < 24044361 then (if q < 23987629 then (q == 23976663) else (if q < 24020915 then (q == 23987629) else (q == 24020915))) else (if q < 24116907 then (if q < 24086097 then (q == 24044361) else (q == 24086097)) else (if q < 24153795 then (q == 24116907) else (q == 24153795)))) else (if q < 24197981 then (if q < 24184605 then (q == 24182209) else (if q < 24190821 then (q == 24184605) else (q == 24190821))) else (if q < 24200591 then (if q < 24198492 then (q == 24197981) else (q == 24198492)) else (if q < 24216090 then (q == 24200591) else (q == 24216090))))))) else (if q < 24607687 then (if q < 24412192 then (if q < 24338736 then (if q < 24307194 then (if q < 24228760 then (q == 24218093) else (if q < 24241591 then (q == 24228760) else (q == 24241591))) else (if q < 24326059 then (if q < 24307926 then (q == 24307194) else (q == 24307926)) else (if q < 24328669 then (q == 24326059) else (q == 24328669)))) else (if q < 24354056 then (if q < 24351025 then (q == 24338736) else (if q < 24351446 then (q == 24351025) else (q == 24351446))) else (if q < 24381835 then (if q < 24379364 then (q == 24354056) else (q == 24379364)) else (if q < 24382225 then (q == 24381835) else (q == 24382225))))) else (if q < 24521626 then (if q < 24447062 then (if q < 24416628 then (q == 24412192) else (if q < 24446685 then (q == 24416628) else (q == 24446685))) else (if q < 24454222 then (if q < 24447438 then (q == 24447062) else (q == 24447438)) else (if q < 24462834 then (q == 24454222) else (q == 24462834)))) else (if q < 24565865 then (if q < 24552436 then (q == 24521626) else (if q < 24563435 then (q == 24552436) else (q == 24563435))) else (if q < 24600150 then (if q < 24590912 then (q == 24565865) else (q == 24590912)) else (if q < 24601193 then (q == 24600150) else (q == 24601193)))))) else (if q < 24901330 then (if q < 24709895 then (if q < 24669561 then (if q < 24616299 then (q == 24607687) else (if q < 24644292 then (q == 24616299) else (q == 24644292))) else (if q < 24674435 then (if q < 24672869 then (q == 24669561) else (q == 24672869)) else (if q < 24703679 then (q == 24674435) else (q == 24703679)))) else (if q < 24791896 then (if q < 24719330 then (q == 24709895) else (if q < 24783869 then (q == 24719330) else (q == 24783869))) else (if q < 24814893 then (if q < 24814679 then (q == 24791896) else (q == 24814679)) else (if q < 24899006 then (q == 24814893) else (q == 24899006))))) else (if q < 25077136 then (if q < 24966136 then (if q < 24932140 then (q == 24901330) else (if q < 24965628 then (q == 24932140) else (q == 24965628))) else (if q < 24989126 then (if q < 24976295 then (q == 24966136) else (q == 24976295)) else (if q < 25052471 then (q == 24989126) else (q == 25052471)))) else (if q < 25109986 then (if q < 25086906 then (q == 25077136) else (if q < 25098560 then (q == 25086906) else (q == 25098560))) else (if q < 25129760 then (if q < 25129370 then (q == 25109986) else (q == 25129370)) else (if q < 25194597 then (q == 25129760) else (q == 25194597))))))))) else (if q < 27535902 then (if q < 26183081 then (if q < 25715638 then (if q < 25435546 then (if q < 25340450 then (if q < 25310327 then (if q < 25230481 then (q == 25210369) else (if q < 25240371 then (q == 25230481) else (q == 25240371))) else (if q < 25315367 then (if q < 25312937 then (q == 25310327) else (q == 25312937)) else (if q < 25338447 then (q == 25315367) else (q == 25338447)))) else (if q < 25419761 then (if q < 25363834 then (q == 25340450) else (if q < 25391827 then (q == 25363834) else (q == 25391827))) else (if q < 25422371 then (if q < 25421970 then (q == 25419761) else (q == 25421970)) else (if q < 25424580 then (q == 25422371) else (q == 25424580))))) else (if q < 25562214 then (if q < 25466610 then (if q < 25450571 then (q == 25435546) else (if q < 25453181 then (q == 25450571) else (q == 25453181))) else (if q < 25531404 then (if q < 25468832 then (q == 25466610) else (q == 25468832)) else (if q < 25534014 then (q == 25531404) else (q == 25534014)))) else (if q < 25645898 then (if q < 25564824 then (q == 25562214) else (if q < 25620075 then (q == 25564824) else (q == 25620075))) else (if q < 25663840 then (if q < 25646409 then (q == 25645898) else (q == 25646409)) else (if q < 25713028 then (q == 25663840) else (q == 25713028)))))) else (if q < 25987906 then (if q < 25824671 then (if q < 25786653 then (if q < 25755111 then (q == 25715638) else (if q < 25755843 then (q == 25755111) else (q == 25755843))) else (if q < 25799363 then (if q < 25791918 then (q == 25786653) else (q == 25791918)) else (if q < 25817305 then (q == 25799363) else (q == 25817305)))) else (if q < 25864545 then (if q < 25827281 then (q == 25824671) else (if q < 25834441 then (q == 25827281) else (q == 25834441))) else (if q < 25902139 then (if q < 25895355 then (q == 25864545) else (q == 25895355)) else (if q < 25978016 then (q == 25902139) else (q == 25978016))))) else (if q < 26088641 then (if q < 26055604 then (if q < 26011352 then (q == 25987906) else (if q < 26049110 then (q == 26011352) else (q == 26049110))) else (if q < 26074379 then (if q < 26060472 then (q == 26055604) else (q == 26060472)) else (if q < 26087985 then (q == 26074379) else (q == 26087985)))) else (if q < 26120786 then (if q < 26096684 then (q == 26088641) else (if q < 26099294 then (q == 26096684) else (q == 26099294))) else (if q < 26157812 then (if q < 26151596 then (q == 26120786) else (q == 26151596)) else (if q < 26169906 then (q == 26157812) else (q == 26169906))))))) else (if q < 26811751 then (if q < 26463173 then (if q < 26352838 then (if q < 26228885 then (if q < 26198075 then (q == 26183081) else (if q < 26200716 then (q == 26198075) else (q == 26200716))) else (if q < 26252759 then (if q < 26250149 then (q == 26228885) else (q == 26250149)) else (if q < 26322715 then (q == 26252759) else (q == 26322715)))) else (if q < 26414053 then (if q < 26393944 then (q == 26352838) else (if q < 26413545 then (q == 26393944) else (q == 26413545))) else (if q < 26432149 then (if q < 26429825 then (q == 26414053) else (q == 26429825)) else (if q < 26462959 then (q == 26432149) else (q == 26462959))))) else (if q < 26649674 then (if q < 26534188 then (if q < 26491342 then (q == 26463173) else (if q < 26503378 then (q == 26491342) else (q == 26503378))) else (if q < 26564788 then (if q < 26557903 then (q == 26534188) else (q == 26557903)) else (if q < 26583290 then (q == 26564788) else (q == 26583290)))) else (if q < 26758244 then (if q < 26658286 then (q == 26649674) else (if q < 26725416 then (q == 26658286) else (q == 26725416))) else (if q < 26796645 then (if q < 26758887 then (q == 26758244) else (q == 26758887)) else (if q < 26803139 then (q == 26796645) else (q == 26803139)))))) else (if q < 27177360 then (if q < 27000294 then (if q < 26868321 then (if q < 26846829 then (q == 26811751) else (if q < 26867678 then (q == 26846829) else (q == 26867678))) else (if q < 26899131 then (if q < 26898488 then (q == 26868321) else (q == 26898488)) else (if q < 26914527 then (q == 26899131) else (q == 26914527)))) else (if q < 27100373 then (if q < 27067992 then (q == 27000294) else (if q < 27068658 then (q == 27067992) else (q == 27068658))) else (if q < 27160945 then (if q < 27111757 then (q == 27100373) else (q == 27111757)) else (if q < 27161588 then (q == 27160945) else (q == 27161588))))) else (if q < 27314290 then (if q < 27222123 then (if q < 27196736 then (q == 27177360) else (if q < 27197472 then (q == 27196736) else (q == 27197472))) else (if q < 27282358 then (if q < 27265222 then (q == 27222123) else (q == 27265222)) else (if q < 27305438 then (q == 27282358) else (q == 27305438)))) else (if q < 27433601 then (if q < 27330825 then (q == 27314290) else (if q < 27425933 then (q == 27330825) else (q == 27425933))) else (if q < 27505779 then (if q < 27435823 then (q == 27433601) else (q == 27435823)) else (if q < 27508389 then (q == 27505779) else (q == 27508389)))))))) else (if q < 29067364 then (if q < 28333958 then (if q < 27908480 then (if q < 27662062 then (if q < 27615213 then (if q < 27544601 then (q == 27535902) else (if q < 27587066 then (q == 27544601) else (q == 27587066))) else (if q < 27646023 then (if q < 27617823 then (q == 27615213) else (q == 27617823)) else (if q < 27648633 then (q == 27646023) else (q == 27648633)))) else (if q < 27770632 then (if q < 27687145 then (q == 27662062) else (if q < 27698066 then (q == 27687145) else (q == 27698066))) else (if q < 27859292 then (if q < 27815527 then (q == 27770632) else (q == 27815527)) else (if q < 27880066 then (q == 27859292) else (q == 27880066))))) else (if q < 28173333 then (if q < 27945007 then (if q < 27910876 then (q == 27908480) else (if q < 27911090 then (q == 27910876) else (q == 27911090))) else (if q < 28012757 then (if q < 28012705 then (q == 27945007) else (q == 28012705)) else (if q < 28061825 then (q == 28012757) else (q == 28061825)))) else (if q < 28289706 then (if q < 28180493 then (q == 28173333) else (if q < 28183103 then (q == 28180493) else (q == 28183103))) else (if q < 28294746 then (if q < 28292136 then (q == 28289706) else (q == 28292136)) else (if q < 28319829 then (q == 28294746) else (q == 28319829)))))) else (if q < 28658411 then (if q < 28516575 then (if q < 28429950 then (if q < 28336568 then (q == 28333958) else (if q < 28399140 then (q == 28336568) else (q == 28399140))) else (if q < 28445601 then (if q < 28436647 then (q == 28429950) else (q == 28436647)) else (if q < 28448211 then (q == 28445601) else (q == 28448211)))) else (if q < 28548290 then (if q < 28518167 then (q == 28516575) else (if q < 28520170 then (q == 28518167) else (q == 28520170))) else (if q < 28627601 then (if q < 28625277 then (q == 28548290) else (q == 28625277)) else (if q < 28629604 then (q == 28627601) else (q == 28629604))))) else (if q < 28920868 then (if q < 28692407 then (if q < 28660414 then (q == 28658411) else (if q < 28670040 then (q == 28660414) else (q == 28670040))) else (if q < 28778742 then (if q < 28760240 then (q == 28692407) else (q == 28760240)) else (if q < 28881518 then (q == 28778742) else (q == 28881518)))) else (if q < 28948140 then (if q < 28922871 then (q == 28920868) else (if q < 28930638 then (q == 28922871) else (q == 28930638))) else (if q < 28971638 then (if q < 28958807 then (q == 28948140) else (q == 28958807)) else (if q < 29034983 then (q == 28971638) else (q == 29034983))))))) else (if q < 29877867 then (if q < 29392924 then (if q < 29192881 then (if q < 29111882 then (if q < 29081072 then (q == 29067364) else (if q < 29084103 then (q == 29081072) else (q == 29084103))) else (if q < 29135062 then (if q < 29112272 then (q == 29111882) else (q == 29112272)) else (if q < 29184182 then (q == 29135062) else (q == 29184182)))) else (if q < 29281281 then (if q < 29264110 then (q == 29192881) else (if q < 29267705 then (q == 29264110) else (q == 29267705))) else (if q < 29374339 then (if q < 29346346 then (q == 29281281) else (q == 29346346)) else (if q < 29377139 then (q == 29374339) else (q == 29377139))))) else (if q < 29641992 then (if q < 29509742 then (if q < 29407949 then (q == 29392924) else (if q < 29417575 then (q == 29407949) else (q == 29417575))) else (if q < 29628410 then (if q < 29532558 then (q == 29509742) else (q == 29532558)) else (if q < 29629053 then (q == 29628410) else (q == 29629053)))) else (if q < 29737623 then (if q < 29670406 then (q == 29641992) else (if q < 29672802 then (q == 29670406) else (q == 29672802))) else (if q < 29782518 then (if q < 29781875 then (q == 29737623) else (q == 29781875)) else (if q < 29847057 then (q == 29782518) else (q == 29847057)))))) else (if q < 30396057 then (if q < 30280093 then (if q < 29960528 then (if q < 29882597 then (q == 29877867) else (if q < 29935259 then (q == 29882597) else (q == 29935259))) else (if q < 30070497 then (if q < 30028816 then (q == 29960528) else (q == 30028816)) else (if q < 30140324 then (q == 30070497) else (q == 30140324)))) else (if q < 30375945 then (if q < 30291059 then (q == 30280093) else (if q < 30293669 then (q == 30291059) else (q == 30293669))) else (if q < 30378555 then (if q < 30376456 then (q == 30375945) else (q == 30376456)) else (if q < 30389527 then (q == 30378555) else (q == 30389527))))) else (if q < 30529410 then (if q < 30485158 then (if q < 30403638 then (q == 30396057) else (if q < 30420337 then (q == 30403638) else (q == 30420337))) else (if q < 30515281 then (if q < 30485890 then (q == 30485158) else (q == 30485890)) else (if q < 30516700 then (q == 30515281) else (q == 30516700)))) else (if q < 30625402 then (if q < 30532020 then (q == 30529410) else (if q < 30594592 then (q == 30532020) else (q == 30594592))) else (if q < 30640798 then (if q < 30632099 then (q == 30625402) else (q == 30632099)) else (if q < 30682794 then (q == 30640798) else (q == 30682794)))))))))) else (if q < 37786947 then (if q < 34330893 then (if q < 32473336 then (if q < 31616367 then (if q < 31159872 then (if q < 30976299 then (if q < 30825056 then (if q < 30779157 then (q == 30715622) else (if q < 30794263 then (q == 30779157) else (q == 30794263))) else (if q < 30866865 then (if q < 30855866 then (q == 30825056) else (q == 30855866)) else (if q < 30887859 then (q == 30866865) else (q == 30887859)))) else (if q < 31082885 then (if q < 31007109 then (q == 30976299) else (if q < 31041204 then (q == 31007109) else (q == 31041204))) else (if q < 31143592 then (if q < 31118323 then (q == 31082885) else (q == 31118323)) else (if q < 31151173 then (q == 31143592) else (q == 31151173))))) else (if q < 31416026 then (if q < 31388333 then (if q < 31269566 then (q == 31159872) else (if q < 31313337 then (q == 31269566) else (q == 31313337))) else (if q < 31408445 then (if q < 31390336 then (q == 31388333) else (q == 31390336)) else (if q < 31413416 then (q == 31408445) else (q == 31413416)))) else (if q < 31518414 then (if q < 31476733 then (q == 31416026) else (if q < 31499549 then (q == 31476733) else (q == 31499549))) else (if q < 31543801 then (if q < 31541798 then (q == 31518414) else (q == 31541798)) else (if q < 31608983 then (q == 31543801) else (q == 31608983)))))) else (if q < 32130711 then (if q < 31841804 then (if q < 31728010 then (if q < 31639793 then (q == 31616367) else (if q < 31725801 then (q == 31639793) else (q == 31725801))) else (if q < 31756611 then (if q < 31738976 then (q == 31728010) else (q == 31738976)) else (if q < 31837444 then (q == 31756611) else (q == 31837444)))) else (if q < 31927519 then (if q < 31868254 then (q == 31841804) else (if q < 31902250 then (q == 31868254) else (q == 31902250))) else (if q < 32019068 then (if q < 31995269 then (q == 31927519) else (q == 31995269)) else (if q < 32044337 then (q == 32019068) else (q == 32044337))))) else (if q < 32314782 then (if q < 32163561 then (if q < 32137871 then (q == 32130711) else (if q < 32155980 then (q == 32137871) else (q == 32155980))) else (if q < 32265949 then (if q < 32247084 then (q == 32163561) else (q == 32247084)) else (if q < 32291336 then (q == 32265949) else (q == 32291336)))) else (if q < 32387328 then (if q < 32356518 then (q == 32314782) else (if q < 32363902 then (q == 32356518) else (q == 32363902))) else (if q < 32424216 then (if q < 32402724 then (q == 32387328) else (q == 32402724)) else (if q < 32455026 then (q == 32424216) else (q == 32455026))))))) else (if q < 33400087 then (if q < 33049876 then (if q < 32607789 then (if q < 32504146 then (if q < 32486511 then (q == 32473336) else (if q < 32489121 then (q == 32486511) else (q == 32489121))) else (if q < 32556189 then (if q < 32530802 then (q == 32504146) else (q == 32530802)) else (if q < 32599090 then (q == 32556189) else (q == 32599090)))) else (if q < 32742752 then (if q < 32649785 then (q == 32607789) else (if q < 32717483 then (q == 32649785) else (q == 32717483))) else (if q < 32766603 then (if q < 32761254 then (q == 32742752) else (q == 32761254)) else (if q < 32861333 then (q == 32766603) else (q == 32861333))))) else (if q < 33250217 then (if q < 33166694 then (if q < 33062317 then (q == 33049876) else (if q < 33150259 then (q == 33062317) else (q == 33150259))) else (if q < 33202561 then (if q < 33171751 then (q == 33166694) else (q == 33171751)) else (if q < 33246622 then (q == 33202561) else (q == 33246622)))) else (if q < 33355324 then (if q < 33278337 then (q == 33250217) else (if q < 33303724 then (q == 33278337) else (q == 33303724))) else (if q < 33375436 then (if q < 33359651 then (q == 33355324) else (q == 33359651)) else (if q < 33390461 then (q == 33375436) else (q == 33390461)))))) else (if q < 33804435 then (if q < 33611478 then (if q < 33508789 then (if q < 33465018 then (q == 33400087) else (if q < 33492254 then (q == 33465018) else (q == 33492254))) else (if q < 33585788 then (if q < 33583358 then (q == 33508789) else (q == 33583358)) else (if q < 33608868 then (q == 33585788) else (q == 33608868)))) else (if q < 33695001 then (if q < 33652918 then (q == 33611478) else (if q < 33692792 then (q == 33652918) else (q == 33692792))) else (if q < 33737031 then (if q < 33723602 then (q == 33695001) else (q == 33723602)) else (if q < 33739253 then (q == 33737031) else (q == 33739253))))) else (if q < 33986059 then (if q < 33865109 then (if q < 33811819 then (q == 33804435) else (if q < 33835245 then (q == 33811819) else (q == 33835245))) else (if q < 33921253 then (if q < 33890496 then (q == 33865109) else (q == 33890496)) else (if q < 33952063 then (q == 33921253) else (q == 33952063)))) else (if q < 34122971 then (if q < 34011328 then (q == 33986059) else (if q < 34097702 then (q == 34011328) else (q == 34097702))) else (if q < 34239789 then (if q < 34214520 then (q == 34122971) else (q == 34214520)) else (if q < 34262605 then (q == 34239789) else (q == 34262605)))))))) else (if q < 36120383 then (if q < 35117250 then (if q < 34665306 then (if q < 34497793 then (if q < 34402849 then (if q < 34369715 then (q == 34330893) else (if q < 34372039 then (q == 34369715) else (q == 34372039))) else (if q < 34471137 then (if q < 34440327 then (q == 34402849) else (q == 34440327)) else (if q < 34486533 then (q == 34471137) else (q == 34486533)))) else (if q < 34595746 then (if q < 34523180 then (q == 34497793) else (if q < 34593136 then (q == 34523180) else (q == 34593136))) else (if q < 34614611 then (if q < 34598176 then (q == 34595746) else (q == 34598176)) else (if q < 34639998 then (q == 34614611) else (q == 34639998))))) else (if q < 34751641 then (if q < 34705180 then (if q < 34698134 then (q == 34665306) else (if q < 34702570 then (q == 34698134) else (q == 34702570))) else (if q < 34733594 then (if q < 34733380 then (q == 34705180) else (q == 34733380)) else (if q < 34735990 then (q == 34733594) else (q == 34735990)))) else (if q < 34995837 then (if q < 34807568 then (q == 34751641) else (if q < 34838378 then (q == 34807568) else (q == 34838378))) else (if q < 35023716 then (if q < 34998447 then (q == 34995837) else (q == 34998447)) else (if q < 35100835 then (q == 35023716) else (q == 35100835)))))) else (if q < 35555103 then (if q < 35343281 then (if q < 35234068 then (if q < 35133685 then (q == 35117250) else (if q < 35184948 then (q == 35133685) else (q == 35184948))) else (if q < 35270715 then (if q < 35245328 then (q == 35234068) else (q == 35245328)) else (if q < 35338413 then (q == 35270715) else (q == 35338413)))) else (if q < 35445669 then (if q < 35362146 then (q == 35343281) else (if q < 35387533 then (q == 35362146) else (q == 35387533))) else (if q < 35459245 then (if q < 35452715 then (q == 35445669) else (q == 35452715)) else (if q < 35483525 then (q == 35459245) else (q == 35483525))))) else (if q < 35850766 then (if q < 35745982 then (if q < 35585913 then (q == 35555103) else (if q < 35710522 then (q == 35585913) else (q == 35710522))) else (if q < 35819956 then (if q < 35778810 then (q == 35745982) else (q == 35778810)) else (if q < 35848370 then (q == 35819956) else (q == 35848370)))) else (if q < 35932483 then (if q < 35888244 then (q == 35850766) else (if q < 35919054 then (q == 35888244) else (q == 35919054))) else (if q < 36085948 then (if q < 36041053 then (q == 35932483) else (q == 36041053)) else (if q < 36113223 then (q == 36085948) else (q == 36113223))))))) else (if q < 36791198 then (if q < 36458057 then (if q < 36273848 then (if q < 36181297 then (if q < 36146073 then (q == 36120383) else (if q < 36150487 then (q == 36146073) else (q == 36150487))) else (if q < 36206780 then (if q < 36181511 then (q == 36181297) else (q == 36181511)) else (if q < 36229596 then (q == 36206780) else (q == 36229596)))) else (if q < 36369840 then (if q < 36339030 then (q == 36273848) else (if q < 36346414 then (q == 36339030) else (q == 36346414))) else (if q < 36453524 then (if q < 36443754 then (q == 36369840) else (q == 36443754)) else (if q < 36455848 then (q == 36453524) else (q == 36455848))))) else (if q < 36598301 then (if q < 36486658 then (if q < 36469023 then (q == 36458057) else (if q < 36471633 then (q == 36469023) else (q == 36471633))) else (if q < 36567491 then (if q < 36565167 then (q == 36486658) else (q == 36565167)) else (if q < 36581602 then (q == 36567491) else (q == 36581602)))) else (if q < 36681985 then (if q < 36606989 then (q == 36598301) else (if q < 36632297 then (q == 36606989) else (q == 36632297))) else (if q < 36749115 then (if q < 36718632 then (q == 36681985) else (q == 36718632)) else (if q < 36788588 then (q == 36749115) else (q == 36788588)))))) else (if q < 37219168 then (if q < 37044829 then (if q < 36898022 then (if q < 36835450 then (q == 36791198) else (if q < 36860758 then (q == 36835450) else (q == 36860758))) else (if q < 36928832 then (if q < 36900632 then (q == 36898022) else (q == 36900632)) else (if q < 36931442 then (q == 36928832) else (q == 36931442)))) else (if q < 37185073 then (if q < 37132771 then (q == 37044829) else (if q < 37154263 then (q == 37132771) else (q == 37154263))) else (if q < 37193899 then (if q < 37191289 then (q == 37185073) else (q == 37191289)) else (if q < 37201059 then (q == 37193899) else (q == 37201059))))) else (if q < 37568300 then (if q < 37354524 then (if q < 37286236 then (q == 37219168) else (if q < 37329137 then (q == 37286236) else (q == 37329137))) else (if q < 37463302 then (if q < 37447530 then (q == 37354524) else (q == 37447530)) else (if q < 37465912 then (q == 37463302) else (q == 37465912)))) else (if q < 37616767 then (if q < 37591380 then (q == 37568300) else (if q < 37593990 then (q == 37591380) else (q == 37593990))) else (if q < 37677513 then (if q < 37619377 then (q == 37616767) else (q == 37619377)) else (if q < 37721765 then (q == 37677513) else (q == 37721765))))))))) else (if q < 44391411 then (if q < 40547679 then (if q < 38911219 then (if q < 38425048 then (if q < 38213447 then (if q < 37903765 then (if q < 37794331 then (q == 37786947) else (if q < 37817757 then (q == 37794331) else (q == 37817757))) else (if q < 38080214 then (if q < 37934575 then (q == 37903765) else (q == 37934575)) else (if q < 38197032 then (q == 38080214) else (q == 38197032)))) else (if q < 38315835 then (if q < 38230949 then (q == 38213447) else (if q < 38313405 then (q == 38230949) else (q == 38313405))) else (if q < 38366912 then (if q < 38341525 then (q == 38315835) else (q == 38341525)) else (if q < 38422839 then (q == 38366912) else (q == 38422839))))) else (if q < 38648976 then (if q < 38534482 then (if q < 38453649 then (q == 38425048) else (if q < 38469300 then (q == 38453649) else (q == 38469300))) else (if q < 38565292 then (if q < 38541866 then (q == 38534482) else (q == 38541866)) else (if q < 38580688 then (q == 38565292) else (q == 38580688)))) else (if q < 38716106 then (if q < 38651300 then (q == 38648976) else (if q < 38682110 then (q == 38651300) else (q == 38682110))) else (if q < 38802441 then (if q < 38734153 then (q == 38716106) else (q == 38734153)) else (if q < 38827749 then (q == 38802441) else (q == 38827749)))))) else (if q < 39661364 then (if q < 39328223 then (if q < 39099762 then (if q < 38944567 then (q == 38911219) else (if q < 39064684 then (q == 38944567) else (q == 39064684))) else (if q < 39253227 then (if q < 39216580 then (q == 39099762) else (q == 39216580)) else (if q < 39325793 then (q == 39253227) else (q == 39325793)))) else (if q < 39435227 then (if q < 39353306 then (q == 39328223) else (if q < 39370045 then (q == 39353306) else (q == 39370045))) else (if q < 39481688 then (if q < 39466037 then (q == 39435227) else (q == 39466037)) else (if q < 39658754 then (q == 39481688) else (q == 39658754))))) else (if q < 39901566 then (if q < 39761322 then (if q < 39678866 then (q == 39661364) else (if q < 39728494 then (q == 39678866) else (q == 39728494))) else (if q < 39814829 then (if q < 39812219 then (q == 39761322) else (q == 39812219)) else (if q < 39870756 then (q == 39814829) else (q == 39870756)))) else (if q < 40164023 then (if q < 39914995 then (q == 39901566) else (if q < 40068460 then (q == 39914995) else (q == 40068460))) else (if q < 40426401 then (if q < 40314758 then (q == 40164023) else (q == 40314758)) else (if q < 40508857 then (q == 40426401) else (q == 40508857))))))) else (if q < 41762675 then (if q < 41173801 then (if q < 40801223 then (if q < 40664497 then (if q < 40618291 then (q == 40547679) else (if q < 40649101 then (q == 40618291) else (q == 40649101))) else (if q < 40771100 then (if q < 40701144 then (q == 40664497) else (q == 40701144)) else (if q < 40773710 then (q == 40771100) else (q == 40773710)))) else (if q < 40883144 then (if q < 40817962 then (q == 40801223) else (if q < 40880534 then (q == 40817962) else (q == 40880534))) else (if q < 40911558 then (if q < 40911344 then (q == 40883144) else (q == 40911344)) else (if q < 40913954 then (q == 40911558) else (q == 40913954))))) else (if q < 41437115 then (if q < 41295214 then (if q < 41176411 then (q == 41173801) else (if q < 41183571 then (q == 41176411) else (q == 41183571))) else (if q < 41337036 then (if q < 41327146 then (q == 41295214) else (q == 41327146)) else (if q < 41412032 then (q == 41337036) else (q == 41412032)))) else (if q < 41548758 then (if q < 41448679 then (q == 41437115) else (if q < 41521245 then (q == 41448679) else (q == 41521245))) else (if q < 41630679 then (if q < 41565497 then (q == 41548758) else (q == 41565497)) else (if q < 41661489 then (q == 41630679) else (q == 41661489)))))) else (if q < 43294137 then (if q < 42631488 then (if q < 42349424 then (if q < 41923946 then (q == 41762675) else (if q < 42195959 then (q == 41923946) else (q == 42195959))) else (if q < 42510210 then (if q < 42449503 then (q == 42349424) else (q == 42449503)) else (if q < 42533026 then (q == 42510210) else (q == 42533026)))) else (if q < 42775063 then (if q < 42642460 then (q == 42631488) else (if q < 42673270 then (q == 42642460) else (q == 42673270))) else (if q < 42885032 then (if q < 42784953 then (q == 42775063) else (q == 42784953)) else (if q < 42935727 then (q == 42885032) else (q == 42935727))))) else (if q < 43794731 then (if q < 43532488 then (if q < 43379023 then (q == 43294137) else (if q < 43522598 then (q == 43379023) else (q == 43522598))) else (if q < 43641266 then (if q < 43632567 then (q == 43532488) else (q == 43632567)) else (if q < 43643876 then (q == 43641266) else (q == 43643876)))) else (if q < 43980943 then (if q < 43797341 then (q == 43794731) else (if q < 43897420 then (q == 43797341) else (q == 43897420))) else (if q < 44121187 then (if q < 44090377 then (q == 43980943) else (q == 44090377)) else (if q < 44383644 then (q == 44121187) else (q == 44383644)))))))) else (if q < 48710990 then (if q < 46611946 then (if q < 45403192 then (if q < 44728478 then (if q < 44544876 then (if q < 44408913 then (q == 44391411) else (if q < 44416494 then (q == 44408913) else (q == 44416494))) else (if q < 44644955 then (if q < 44616835 then (q == 44544876) else (q == 44616835)) else (if q < 44726269 then (q == 44644955) else (q == 44726269)))) else (if q < 44837912 then (if q < 44742054 then (q == 44728478) else (if q < 44757079 then (q == 44742054) else (q == 44757079))) else (if q < 45019536 then (if q < 44868722 then (q == 44837912) else (q == 44868722)) else (if q < 45131179 then (q == 45019536) else (q == 45131179))))) else (if q < 45864411 then (if q < 45556657 then (if q < 45489589 then (q == 45403192) else (if q < 45531270 then (q == 45489589) else (q == 45531270))) else (if q < 45738657 then (if q < 45629223 then (q == 45556657) else (q == 45629223)) else (if q < 45769467 then (q == 45738657) else (q == 45769467)))) else (if q < 46174186 then (if q < 46031924 then (q == 45864411) else (if q < 46064752 then (q == 46031924) else (q == 46064752))) else (if q < 46467453 then (if q < 46204996 then (q == 46174186) else (q == 46204996)) else (if q < 46492722 then (q == 46467453) else (q == 46492722)))))) else (if q < 47598644 then (if q < 47186574 then (if q < 46921721 then (if q < 46812287 then (q == 46611946) else (if q < 46851109 then (q == 46812287) else (q == 46851109))) else (if q < 47004574 then (if q < 46952531 then (q == 46921721) else (q == 46952531)) else (if q < 47077140 then (q == 47004574) else (q == 47077140)))) else (if q < 47479841 then (if q < 47214988 then (q == 47186574) else (if q < 47217384 then (q == 47214988) else (q == 47217384))) else (if q < 47505110 then (if q < 47487001 then (q == 47479841) else (q == 47487001)) else (if q < 47596214 then (q == 47505110) else (q == 47596214))))) else (if q < 47934109 then (if q < 47705648 then (if q < 47615079 then (q == 47598644) else (if q < 47640466 then (q == 47615079) else (q == 47640466))) else (if q < 47752109 then (if q < 47736458 then (q == 47705648) else (q == 47736458)) else (if q < 47824675 then (q == 47752109) else (q == 47824675)))) else (if q < 48227376 then (if q < 47964919 then (q == 47934109) else (if q < 47998915 then (q == 47964919) else (q == 47998915))) else (if q < 48627467 then (if q < 48499389 then (q == 48227376) else (q == 48499389)) else (if q < 48652854 then (q == 48627467) else (q == 48652854))))))) else (if q < 51581156 then (if q < 49901100 then (if q < 49153565 then (if q < 48934918 then (if q < 48820424 then (q == 48710990) else (if q < 48851234 then (q == 48820424) else (q == 48851234))) else (if q < 49088383 then (if q < 49044131 then (q == 48934918) else (q == 49044131)) else (if q < 49113691 then (q == 49088383) else (q == 49113691)))) else (if q < 49472101 then (if q < 49184375 then (q == 49153565) else (if q < 49446832 then (q == 49184375) else (q == 49446832))) else (if q < 49791666 then (if q < 49682453 then (q == 49472101) else (q == 49682453)) else (if q < 49835918 then (q == 49791666) else (q == 49835918))))) else (if q < 50619845 then (if q < 50100771 then (if q < 49931910 then (q == 49901100) else (if q < 49947306 then (q == 49931910) else (q == 49947306))) else (if q < 50466380 then (if q < 50194367 then (q == 50100771) else (q == 50194367)) else (if q < 50594458 then (q == 50466380) else (q == 50594458)))) else (if q < 50848306 then (if q < 50694841 then (q == 50619845) else (if q < 50794799 then (q == 50694841) else (q == 50794799))) else (if q < 50935043 then (if q < 50904233 then (q == 50848306) else (q == 50904233)) else (if q < 51197500 then (q == 50935043) else (q == 51197500)))))) else (if q < 53914422 then (if q < 52209888 then (if q < 51914297 then (if q < 51734621 then (q == 51581156) else (if q < 51807187 then (q == 51734621) else (q == 51807187))) else (if q < 51947431 then (if q < 51916621 then (q == 51914297) else (q == 51916621)) else (if q < 52067762 then (q == 51947431) else (q == 52067762)))) else (if q < 53664965 then (if q < 52661832 then (q == 52209888) else (if q < 52815297 then (q == 52661832) else (q == 52815297))) else (if q < 53818430 then (if q < 53774178 then (q == 53664965) else (q == 53774178)) else (if q < 53883612 then (q == 53818430) else (q == 53883612))))) else (if q < 56897888 then (if q < 54830818 then (if q < 54176879 then (q == 53914422) else (if q < 54677353 then (q == 54176879) else (q == 54677353))) else (if q < 56644344 then (if q < 55775531 then (q == 54830818) else (q == 55775531)) else (if q < 56797809 then (q == 56644344) else (q == 56797809)))) else (if q < 60217852 then (if q < 60077608 then (q == 56897888) else (if q < 60187042 then (q == 60077608) else (q == 60187042))) else (if q < 62947774 then (if q < 60480309 then (q == 60217852) else (q == 60480309)) else (if q < 63101239 then (q == 62947774) else (q == 63101239)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 248595793 21207529 hit4) (upCost.drop 0) 4 59944359 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 14) 2 63101239 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 14) 1 43569286 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 13) 2 63101239 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 63101239 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 63101239 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 13) 1 43868805 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 12) 2 63101239 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 63101239 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 63101239 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 12) 1 44360258 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 11) 2 63101239 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 63101239 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 63101239 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 11) 1 44905594 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 10) 2 63101239 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 63101239 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 63101239 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 10) 1 45100000 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 9) 2 63101239 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 63101239 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 63101239 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 9) 1 46173251 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 8) 2 63101239 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 63101239 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 63101239 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 8) 1 46409187 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 7) 2 63101239 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 63101239 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 63101239 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 7) 1 46903564 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 6) 2 63101239 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 63101239 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 63101239 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 6) 1 47162317 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 5) 2 63101239 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 63101239 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 63101239 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 5) 1 48886818 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 4) 2 63101239 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 2 63101239 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 2 63101239 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 4) 1 50932043 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 3) 2 63101239 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 4) 2 63101239 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 4) 2 63101239 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 3) 1 51691478 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 2) 2 63101239 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 3) 2 63101239 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 3) 2 63101239 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 2) 1 52086564 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 1) 2 63101239 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 2) 2 63101239 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 2) 2 63101239 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 1) 1 52908385 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 2 63101239 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 1) 2 63101239 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 1) 2 63101239 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 248595793 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 248595793 81151888 2 4 21207529 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([10192854,11014675] : List ℕ).toFinset downCost.toFinset 2 11014675 21207529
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := SparseExchangePoints.answer
