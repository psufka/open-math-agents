import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def queries : List ℕ := [322421973,323544330,326724050,326833484,326864294,327126751,329594216,329747681]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 241599926+88147755 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 39450893 then (if q < 33792512 then (if q < 31810760 then (if q < 31112774 then (if q < 30557956 then (if q < 30224995 then (if q < 30174300 then (if q < 30137274 then (if q < 30110012 then (q == 30100386) else (if q < 30115782 then (q == 30110012) else (q == 30115782))) else (if q < 30138862 then (q == 30137274) else (if q < 30168084 then (q == 30138862) else (q == 30168084)))) else (if q < 30202179 then (if q < 30192242 then (q == 30174300) else (if q < 30199569 then (q == 30192242) else (q == 30199569))) else (if q < 30210091 then (q == 30202179) else (if q < 30222385 then (q == 30210091) else (q == 30222385))))) else (if q < 30365239 then (if q < 30334429 then (if q < 30269247 then (q == 30224995) else (if q < 30331819 then (q == 30269247) else (q == 30331819))) else (if q < 30362629 then (q == 30334429) else (if q < 30362843 then (q == 30362629) else (q == 30362843)))) else (if q < 30446956 then (if q < 30430541 then (q == 30365239) else (if q < 30446313 then (q == 30430541) else (q == 30446313))) else (if q < 30464422 then (q == 30446956) else (if q < 30555526 then (q == 30464422) else (q == 30555526)))))) else (if q < 30814197 then (if q < 30627696 then (if q < 30599778 then (if q < 30574391 then (q == 30557956) else (if q < 30575034 then (q == 30574391) else (q == 30575034))) else (if q < 30600421 then (q == 30599778) else (if q < 30625086 then (q == 30600421) else (q == 30625086)))) else (if q < 30711421 then (if q < 30664960 then (q == 30627696) else (if q < 30695770 then (q == 30664960) else (q == 30695770))) else (if q < 30775375 then (q == 30711421) else (if q < 30783987 then (q == 30775375) else (q == 30783987))))) else (if q < 30958227 then (if q < 30893421 then (if q < 30863317 then (q == 30814197) else (if q < 30884809 then (q == 30863317) else (q == 30884809))) else (if q < 30915619 then (q == 30893421) else (if q < 30924231 then (q == 30915619) else (q == 30924231)))) else (if q < 30983496 then (if q < 30967662 then (q == 30958227) else (if q < 30972530 then (q == 30967662) else (q == 30972530))) else (if q < 31040228 then (if q < 31016782 then (q == 30983496) else (q == 31016782)) else (if q < 31081964 then (q == 31040228) else (q == 31081964))))))) else (if q < 31412495 then (if q < 31303061 then (if q < 31194359 then (if q < 31180472 then (if q < 31149662 then (q == 31112774) else (if q < 31178076 then (q == 31149662) else (q == 31178076))) else (if q < 31186688 then (q == 31180472) else (if q < 31193848 then (q == 31186688) else (q == 31193848)))) else (if q < 31213960 then (if q < 31196458 then (q == 31194359) else (if q < 31211957 then (q == 31196458) else (q == 31211957))) else (if q < 31224627 then (q == 31213960) else (if q < 31237458 then (q == 31224627) else (q == 31237458))))) else (if q < 31347313 then (if q < 31324536 then (if q < 31303793 then (q == 31303061) else (if q < 31321926 then (q == 31303793) else (q == 31321926))) else (if q < 31334603 then (q == 31324536) else (if q < 31346892 then (q == 31334603) else (q == 31346892)))) else (if q < 31377702 then (if q < 31349923 then (q == 31347313) else (if q < 31375231 then (q == 31349923) else (q == 31375231))) else (if q < 31378092 then (q == 31377702) else (if q < 31408059 then (q == 31378092) else (q == 31408059)))))) else (if q < 31597060 then (if q < 31517493 then (if q < 31443305 then (if q < 31442552 then (q == 31412495) else (if q < 31442929 then (q == 31442552) else (q == 31442929))) else (if q < 31450089 then (q == 31443305) else (if q < 31458701 then (q == 31450089) else (q == 31458701)))) else (if q < 31561732 then (if q < 31548303 then (q == 31517493) else (if q < 31559302 then (q == 31548303) else (q == 31559302))) else (if q < 31586779 then (q == 31561732) else (if q < 31596017 then (q == 31586779) else (q == 31596017))))) else (if q < 31670302 then (if q < 31640159 then (if q < 31603554 then (q == 31597060) else (if q < 31612166 then (q == 31603554) else (q == 31612166))) else (if q < 31665428 then (q == 31640159) else (if q < 31668736 then (q == 31665428) else (q == 31668736)))) else (if q < 31715197 then (if q < 31699546 then (q == 31670302) else (if q < 31705762 then (q == 31699546) else (q == 31705762))) else (if q < 31787763 then (if q < 31779736 then (q == 31715197) else (q == 31779736)) else (if q < 31810546 then (q == 31787763) else (q == 31810546)))))))) else (if q < 32795230 then (if q < 32359701 then (if q < 32105853 then (if q < 31972162 then (if q < 31928007 then (if q < 31894873 then (q == 31810760) else (if q < 31897197 then (q == 31894873) else (q == 31897197))) else (if q < 31961495 then (q == 31928007) else (if q < 31962003 then (q == 31961495) else (q == 31962003)))) else (if q < 32073003 then (if q < 31984993 then (q == 31972162) else (if q < 32048338 then (q == 31984993) else (q == 32048338))) else (if q < 32082773 then (q == 32073003) else (if q < 32094427 then (q == 32082773) else (q == 32094427))))) else (if q < 32236238 then (if q < 32190464 then (if q < 32125237 then (q == 32105853) else (if q < 32125627 then (q == 32125237) else (q == 32125627))) else (if q < 32206236 then (q == 32190464) else (if q < 32226348 then (q == 32206236) else (q == 32226348)))) else (if q < 32311234 then (if q < 32306194 then (q == 32236238) else (if q < 32308804 then (q == 32306194) else (q == 32308804))) else (if q < 32334314 then (q == 32311234) else (if q < 32336317 then (q == 32334314) else (q == 32336317)))))) else (if q < 32529881 then (if q < 32431413 then (if q < 32417837 then (if q < 32387694 then (q == 32359701) else (if q < 32415628 then (q == 32387694) else (q == 32415628))) else (if q < 32418238 then (q == 32417837) else (if q < 32420447 then (q == 32418238) else (q == 32420447)))) else (if q < 32462477 then (if q < 32446438 then (q == 32431413) else (if q < 32449048 then (q == 32446438) else (q == 32449048))) else (if q < 32464699 then (q == 32462477) else (if q < 32527271 then (q == 32464699) else (q == 32527271))))) else (if q < 32659707 then (if q < 32615942 then (if q < 32558081 then (q == 32529881) else (if q < 32560691 then (q == 32558081) else (q == 32560691))) else (if q < 32641765 then (q == 32615942) else (if q < 32642276 then (q == 32641765) else (q == 32642276)))) else (if q < 32750978 then (if q < 32708895 then (q == 32659707) else (if q < 32711505 then (q == 32708895) else (q == 32711505))) else (if q < 32782520 then (if q < 32751710 then (q == 32750978) else (q == 32751710)) else (if q < 32787785 then (q == 32782520) else (q == 32787785))))))) else (if q < 33193942 then (if q < 33051471 then (if q < 32891222 then (if q < 32823148 then (if q < 32813172 then (q == 32795230) else (if q < 32820538 then (q == 32813172) else (q == 32820538))) else (if q < 32830308 then (q == 32823148) else (if q < 32860412 then (q == 32830308) else (q == 32860412)))) else (if q < 32983773 then (if q < 32898006 then (q == 32891222) else (if q < 32973883 then (q == 32898006) else (q == 32973883))) else (if q < 33007219 then (q == 32983773) else (if q < 33044977 then (q == 33007219) else (q == 33044977))))) else (if q < 33095161 then (if q < 33083852 then (if q < 33056339 then (q == 33051471) else (if q < 33070246 then (q == 33056339) else (q == 33070246))) else (if q < 33084508 then (q == 33083852) else (if q < 33092551 then (q == 33084508) else (q == 33092551)))) else (if q < 33153679 then (if q < 33116653 then (q == 33095161) else (if q < 33147463 then (q == 33116653) else (q == 33147463))) else (if q < 33165773 then (q == 33153679) else (if q < 33178948 then (q == 33165773) else (q == 33178948)))))) else (if q < 33458826 then (if q < 33348705 then (if q < 33246016 then (if q < 33196583 then (q == 33193942) else (if q < 33224752 then (q == 33196583) else (q == 33224752))) else (if q < 33248626 then (q == 33246016) else (if q < 33318582 then (q == 33248626) else (q == 33318582)))) else (if q < 33409920 then (if q < 33389811 then (q == 33348705) else (if q < 33409412 then (q == 33389811) else (q == 33409412))) else (if q < 33425692 then (q == 33409920) else (if q < 33428016 then (q == 33425692) else (q == 33428016))))) else (if q < 33560655 then (if q < 33499245 then (if q < 33459040 then (q == 33458826) else (if q < 33487209 then (q == 33459040) else (q == 33487209))) else (if q < 33530055 then (q == 33499245) else (if q < 33553770 then (q == 33530055) else (q == 33553770)))) else (if q < 33654153 then (if q < 33579157 then (q == 33560655) else (if q < 33645541 then (q == 33579157) else (q == 33645541))) else (if q < 33754111 then (if q < 33721283 then (q == 33654153) else (q == 33721283)) else (if q < 33754754 then (q == 33754111) else (q == 33754754))))))))) else (if q < 36370206 then (if q < 35008624 then (if q < 34326692 then (if q < 34096240 then (if q < 33894355 then (if q < 33842696 then (if q < 33799006 then (q == 33792512) else (if q < 33807618 then (q == 33799006) else (q == 33807618))) else (if q < 33863545 then (q == 33842696) else (if q < 33864188 then (q == 33863545) else (q == 33864188)))) else (if q < 33996161 then (if q < 33894998 then (q == 33894355) else (if q < 33910394 then (q == 33894998) else (q == 33910394))) else (if q < 34063859 then (q == 33996161) else (if q < 34064525 then (q == 34063859) else (q == 34064525))))) else (if q < 34193339 then (if q < 34157455 then (if q < 34107624 then (q == 34096240) else (if q < 34156812 then (q == 34107624) else (q == 34156812))) else (if q < 34173227 then (q == 34157455) else (if q < 34192603 then (q == 34173227) else (q == 34192603)))) else (if q < 34278225 then (if q < 34217990 then (q == 34193339) else (if q < 34261089 then (q == 34217990) else (q == 34261089))) else (if q < 34301305 then (q == 34278225) else (if q < 34310157 then (q == 34301305) else (q == 34310157)))))) else (if q < 34644500 then (if q < 34531769 then (if q < 34431690 then (if q < 34421800 then (q == 34326692) else (if q < 34429468 then (q == 34421800) else (q == 34429468))) else (if q < 34501646 then (q == 34431690) else (if q < 34504256 then (q == 34501646) else (q == 34504256)))) else (if q < 34611080 then (if q < 34540468 then (q == 34531769) else (if q < 34582933 then (q == 34540468) else (q == 34582933))) else (if q < 34613690 then (q == 34611080) else (if q < 34641890 then (q == 34613690) else (q == 34641890))))) else (if q < 34855159 then (if q < 34693933 then (if q < 34657929 then (q == 34644500) else (if q < 34683012 then (q == 34657929) else (q == 34683012))) else (if q < 34766499 then (q == 34693933) else (if q < 34811394 then (q == 34766499) else (q == 34811394)))) else (if q < 34906743 then (if q < 34875933 then (q == 34855159) else (if q < 34904347 then (q == 34875933) else (q == 34904347))) else (if q < 34940874 then (if q < 34906957 then (q == 34906743) else (q == 34906957)) else (if q < 35008572 then (q == 34940874) else (q == 35008572))))))) else (if q < 35656281 then (if q < 35425817 then (if q < 35288003 then (if q < 35176360 then (if q < 35057692 then (q == 35008624) else (if q < 35169200 then (q == 35057692) else (q == 35169200))) else (if q < 35178970 then (q == 35176360) else (if q < 35285573 then (q == 35178970) else (q == 35285573)))) else (if q < 35329825 then (if q < 35290613 then (q == 35288003) else (if q < 35315696 then (q == 35290613) else (q == 35315696))) else (if q < 35332435 then (q == 35329825) else (if q < 35395007 then (q == 35332435) else (q == 35395007))))) else (if q < 35516037 then (if q < 35444078 then (if q < 35432514 then (q == 35425817) else (if q < 35441468 then (q == 35432514) else (q == 35441468))) else (if q < 35512442 then (q == 35444078) else (if q < 35514034 then (q == 35512442) else (q == 35514034)))) else (if q < 35623468 then (if q < 35544157 then (q == 35516037) else (if q < 35621144 then (q == 35544157) else (q == 35621144))) else (if q < 35625471 then (q == 35623468) else (if q < 35654278 then (q == 35625471) else (q == 35654278)))))) else (if q < 36030850 then (if q < 35916735 then (if q < 35756107 then (if q < 35665907 then (q == 35656281) else (if q < 35688274 then (q == 35665907) else (q == 35688274))) else (if q < 35774609 then (q == 35756107) else (if q < 35877385 then (q == 35774609) else (q == 35877385)))) else (if q < 35944007 then (if q < 35918738 then (q == 35916735) else (if q < 35926505 then (q == 35918738) else (q == 35926505))) else (if q < 35954674 then (q == 35944007) else (if q < 35967505 then (q == 35954674) else (q == 35967505))))) else (if q < 36130929 then (if q < 36079970 then (if q < 36063231 then (q == 36030850) else (if q < 36076939 then (q == 36063231) else (q == 36076939))) else (if q < 36107749 then (q == 36079970) else (if q < 36108139 then (q == 36107749) else (q == 36108139)))) else (if q < 36259977 then (if q < 36180049 then (q == 36130929) else (if q < 36188748 then (q == 36180049) else (q == 36188748))) else (if q < 36277148 then (if q < 36263572 then (q == 36259977) else (q == 36263572)) else (if q < 36342213 then (q == 36277148) else (q == 36342213)))))))) else (if q < 37862732 then (if q < 37286926 then (if q < 36733490 then (if q < 36528425 then (if q < 36403816 then (if q < 36373006 then (q == 36370206) else (if q < 36388791 then (q == 36373006) else (q == 36388791))) else (if q < 36413442 then (q == 36403816) else (if q < 36505609 then (q == 36413442) else (q == 36505609)))) else (if q < 36637859 then (if q < 36624277 then (q == 36528425) else (if q < 36624920 then (q == 36624277) else (q == 36624920))) else (if q < 36666273 then (q == 36637859) else (if q < 36668669 then (q == 36666273) else (q == 36668669))))) else (if q < 36931126 then (if q < 36842924 then (if q < 36777742 then (q == 36733490) else (if q < 36778385 then (q == 36777742) else (q == 36778385))) else (if q < 36873734 then (q == 36842924) else (if q < 36878464 then (q == 36873734) else (q == 36878464)))) else (if q < 37066364 then (if q < 36956395 then (q == 36931126) else (if q < 37024683 then (q == 36956395) else (q == 37024683))) else (if q < 37136191 then (q == 37066364) else (if q < 37275960 then (q == 37136191) else (q == 37275960)))))) else (if q < 37512567 then (if q < 37391924 then (if q < 37372323 then (if q < 37289536 then (q == 37286926) else (if q < 37371812 then (q == 37289536) else (q == 37371812))) else (if q < 37374422 then (q == 37372323) else (if q < 37385394 then (q == 37374422) else (q == 37385394)))) else (if q < 37481025 then (if q < 37399505 then (q == 37391924) else (if q < 37416204 then (q == 37399505) else (q == 37416204))) else (if q < 37481757 then (q == 37481025) else (if q < 37511148 then (q == 37481757) else (q == 37511148))))) else (if q < 37636665 then (if q < 37590459 then (if q < 37525277 then (q == 37512567) else (if q < 37527887 then (q == 37525277) else (q == 37527887))) else (if q < 37621269 then (q == 37590459) else (if q < 37627966 then (q == 37621269) else (q == 37627966)))) else (if q < 37775024 then (if q < 37678661 then (q == 37636665) else (if q < 37711489 then (q == 37678661) else (q == 37711489))) else (if q < 37820923 then (if q < 37790130 then (q == 37775024) else (q == 37790130)) else (if q < 37851733 then (q == 37820923) else (q == 37851733))))))) else (if q < 38721668 then (if q < 38384200 then (if q < 38114190 then (if q < 38002976 then (if q < 37883726 then (q == 37862732) else (if q < 37972166 then (q == 37883726) else (q == 37972166))) else (if q < 38037071 then (q == 38002976) else (if q < 38078752 then (q == 38037071) else (q == 38078752)))) else (if q < 38155739 then (if q < 38139459 then (q == 38114190) else (if q < 38147040 then (q == 38139459) else (q == 38147040))) else (if q < 38265433 then (q == 38155739) else (if q < 38309204 then (q == 38265433) else (q == 38309204))))) else (if q < 38495416 then (if q < 38409283 then (if q < 38386203 then (q == 38384200) else (if q < 38404312 then (q == 38386203) else (q == 38404312))) else (if q < 38411893 then (q == 38409283) else (if q < 38472600 then (q == 38411893) else (q == 38472600)))) else (if q < 38539668 then (if q < 38514281 then (q == 38495416) else (if q < 38537665 then (q == 38514281) else (q == 38537665))) else (if q < 38612234 then (if q < 38604850 then (q == 38539668) else (q == 38604850)) else (if q < 38635660 then (q == 38612234) else (q == 38635660)))))) else (if q < 39126578 then (if q < 38864121 then (if q < 38752478 then (if q < 38723877 then (q == 38721668) else (if q < 38734843 then (q == 38723877) else (q == 38734843))) else (if q < 38833311 then (q == 38752478) else (if q < 38837671 then (q == 38833311) else (q == 38837671)))) else (if q < 38991136 then (if q < 38898117 then (q == 38864121) else (if q < 38923386 then (q == 38898117) else (q == 38923386))) else (if q < 39014935 then (q == 38991136) else (if q < 39040204 then (q == 39014935) else (q == 39040204))))) else (if q < 39287203 then (if q < 39159428 then (if q < 39133738 then (q == 39126578) else (if q < 39151847 then (q == 39133738) else (q == 39151847))) else (if q < 39242951 then (q == 39159428) else (if q < 39261816 then (q == 39242951) else (q == 39261816)))) else (if q < 39359769 then (if q < 39310649 then (q == 39287203) else (if q < 39352385 then (q == 39310649) else (q == 39352385))) else (if q < 39398591 then (if q < 39383195 then (q == 39359769) else (q == 39383195)) else (if q < 39420083 then (q == 39398591) else (q == 39420083)))))))))) else (if q < 45823616 then (if q < 42479392 then (if q < 40947930 then (if q < 40299591 then (if q < 39757121 then (if q < 39552056 then (if q < 39484988 then (if q < 39469203 then (q == 39450893) else (if q < 39482378 then (q == 39469203) else (q == 39482378))) else (if q < 39500013 then (q == 39484988) else (if q < 39526669 then (q == 39500013) else (q == 39526669)))) else (if q < 39645652 then (if q < 39594957 then (q == 39552056) else (if q < 39603656 then (q == 39594957) else (q == 39603656))) else (if q < 39713350 then (q == 39645652) else (if q < 39738619 then (q == 39713350) else (q == 39738619))))) else (if q < 40162561 then (if q < 40045743 then (if q < 39762470 then (q == 39757121) else (if q < 39857200 then (q == 39762470) else (q == 39857200))) else (if q < 40058184 then (q == 40045743) else (if q < 40146126 then (q == 40058184) else (q == 40146126)))) else (if q < 40242489 then (if q < 40167618 then (q == 40162561) else (if q < 40198428 then (q == 40167618) else (q == 40198428))) else (if q < 40246084 then (q == 40242489) else (if q < 40274204 then (q == 40246084) else (q == 40274204)))))) else (if q < 40607345 then (if q < 40460885 then (if q < 40371303 then (if q < 40351191 then (q == 40299591) else (if q < 40355518 then (q == 40351191) else (q == 40355518))) else (if q < 40386328 then (q == 40371303) else (if q < 40395954 then (q == 40386328) else (q == 40395954)))) else (if q < 40579225 then (if q < 40488121 then (q == 40460885) else (if q < 40504656 then (q == 40488121) else (q == 40504656))) else (if q < 40581655 then (q == 40579225) else (if q < 40604735 then (q == 40581655) else (q == 40604735))))) else (if q < 40735120 then (if q < 40690868 then (if q < 40648785 then (q == 40607345) else (if q < 40688659 then (q == 40648785) else (q == 40688659))) else (if q < 40719469 then (q == 40690868) else (if q < 40732898 then (q == 40719469) else (q == 40732898)))) else (if q < 40831112 then (if q < 40800302 then (q == 40735120) else (if q < 40807686 then (q == 40800302) else (q == 40807686))) else (if q < 40886363 then (if q < 40860976 then (q == 40831112) else (q == 40860976)) else (if q < 40917120 then (q == 40886363) else (q == 40917120))))))) else (if q < 41698437 then (if q < 41436194 then (if q < 41235656 then (if q < 41093569 then (if q < 40981926 then (q == 40947930) else (if q < 41007195 then (q == 40981926) else (q == 41007195))) else (if q < 41118838 then (q == 41093569) else (if q < 41210387 then (q == 41118838) else (q == 41210387)))) else (if q < 41365582 then (if q < 41258472 then (q == 41235656) else (if q < 41326760 then (q == 41258472) else (q == 41326760))) else (if q < 41367906 then (q == 41365582) else (if q < 41398716 then (q == 41367906) else (q == 41398716))))) else (if q < 41591613 then (if q < 41493660 then (if q < 41467004 then (q == 41436194) else (if q < 41482400 then (q == 41467004) else (q == 41482400))) else (if q < 41519047 then (q == 41493660) else (if q < 41589003 then (q == 41519047) else (q == 41589003)))) else (if q < 41635865 then (if q < 41594043 then (q == 41591613) else (if q < 41610478 then (q == 41594043) else (q == 41610478))) else (if q < 41661173 then (q == 41635865) else (if q < 41694001 then (q == 41661173) else (q == 41694001)))))) else (if q < 42113117 then (if q < 41803435 then (if q < 41729461 then (if q < 41701047 then (q == 41698437) else (if q < 41729247 then (q == 41701047) else (q == 41729247))) else (if q < 41731857 then (q == 41729461) else (if q < 41747508 then (q == 41731857) else (q == 41747508)))) else (if q < 41994314 then (if q < 41834245 then (q == 41803435) else (if q < 41991704 then (q == 41834245) else (q == 41991704))) else (if q < 42019583 then (q == 41994314) else (if q < 42096702 then (q == 42019583) else (q == 42096702))))) else (if q < 42334280 then (if q < 42229935 then (if q < 42129552 then (q == 42113117) else (if q < 42180815 then (q == 42129552) else (q == 42180815))) else (if q < 42241195 then (q == 42229935) else (if q < 42266582 then (q == 42241195) else (q == 42266582)))) else (if q < 42383400 then (if q < 42339148 then (q == 42334280) else (if q < 42358013 then (q == 42339148) else (q == 42358013))) else (if q < 42448582 then (if q < 42441536 then (q == 42383400) else (q == 42441536)) else (if q < 42455112 then (q == 42448582) else (q == 42455112)))))))) else (if q < 43927309 then (if q < 43342281 then (if q < 43036920 then (if q < 42815823 then (if q < 42706389 then (if q < 42550970 then (q == 42479392) else (if q < 42581780 then (q == 42550970) else (q == 42581780))) else (if q < 42741849 then (q == 42706389) else (if q < 42774677 then (q == 42741849) else (q == 42774677)))) else (if q < 42884111 then (if q < 42844237 then (q == 42815823) else (if q < 42846633 then (q == 42844237) else (q == 42846633))) else (if q < 42914921 then (q == 42884111) else (if q < 42928350 then (q == 42914921) else (q == 42928350))))) else (if q < 43177164 then (if q < 43116250 then (if q < 43081815 then (q == 43036920) else (if q < 43109090 then (q == 43081815) else (q == 43109090))) else (if q < 43141940 then (q == 43116250) else (if q < 43146354 then (q == 43141940) else (q == 43146354)))) else (if q < 43225463 then (if q < 43177378 then (q == 43177164) else (if q < 43202647 then (q == 43177378) else (q == 43202647))) else (if q < 43269715 then (q == 43225463) else (if q < 43334897 then (q == 43269715) else (q == 43334897)))))) else (if q < 43594168 then (if q < 43464890 then (if q < 43449391 then (if q < 43365707 then (q == 43342281) else (if q < 43439621 then (q == 43365707) else (q == 43439621))) else (if q < 43451715 then (q == 43449391) else (if q < 43453924 then (q == 43451715) else (q == 43453924)))) else (if q < 43561034 then (if q < 43467500 then (q == 43464890) else (if q < 43482525 then (q == 43467500) else (q == 43482525))) else (if q < 43563358 then (q == 43561034) else (if q < 43577469 then (q == 43563358) else (q == 43577469))))) else (if q < 43784455 then (if q < 43677852 then (if q < 43602856 then (q == 43594168) else (if q < 43628164 then (q == 43602856) else (q == 43628164))) else (if q < 43714499 then (q == 43677852) else (if q < 43744982 then (q == 43714499) else (q == 43744982)))) else (if q < 43856625 then (if q < 43787065 then (q == 43784455) else (if q < 43831317 then (q == 43787065) else (q == 43831317))) else (if q < 43896499 then (if q < 43893889 then (q == 43856625) else (q == 43893889)) else (if q < 43924699 then (q == 43896499) else (q == 43924699))))))) else (if q < 44813624 then (if q < 44443397 then (if q < 44189766 then (if q < 44150130 then (if q < 44040696 then (q == 43927309) else (if q < 44128638 then (q == 44040696) else (q == 44128638))) else (if q < 44180940 then (q == 44150130) else (if q < 44187156 then (q == 44180940) else (q == 44187156)))) else (if q < 44282103 then (if q < 44196926 then (q == 44189766) else (if q < 44215035 then (q == 44196926) else (q == 44215035))) else (if q < 44325004 then (q == 44282103) else (if q < 44350391 then (q == 44325004) else (q == 44350391))))) else (if q < 44612634 then (if q < 44564167 then (if q < 44459169 then (q == 44443397) else (if q < 44461779 then (q == 44459169) else (q == 44461779))) else (if q < 44587247 then (q == 44564167) else (if q < 44589857 then (q == 44587247) else (q == 44589857)))) else (if q < 44717632 then (if q < 44615244 then (q == 44612634) else (if q < 44673380 then (q == 44615244) else (q == 44673380))) else (if q < 44782814 then (q == 44717632) else (if q < 44790198 then (q == 44782814) else (q == 44790198)))))) else (if q < 45420915 then (if q < 45226816 then (if q < 45076081 then (if q < 44899632 then (q == 44813624) else (if q < 44930442 then (q == 44899632) else (q == 44930442))) else (if q < 45192899 then (q == 45076081) else (if q < 45209314 then (q == 45192899) else (q == 45209314)))) else (if q < 45337392 then (if q < 45309272 then (q == 45226816) else (if q < 45311702 then (q == 45309272) else (q == 45311702))) else (if q < 45362779 then (q == 45337392) else (if q < 45418706 then (q == 45362779) else (q == 45418706))))) else (if q < 45576555 then (if q < 45530349 then (if q < 45449516 then (q == 45420915) else (if q < 45465167 then (q == 45449516) else (q == 45465167))) else (if q < 45537733 then (q == 45530349) else (if q < 45561159 then (q == 45537733) else (q == 45561159)))) else (if q < 45677977 then (if q < 45644843 then (q == 45576555) else (if q < 45647167 then (q == 45644843) else (q == 45647167))) else (if q < 45730020 then (if q < 45711973 then (q == 45677977) else (q == 45711973)) else (if q < 45798308 then (q == 45730020) else (q == 45798308))))))))) else (if q < 52127046 then (if q < 48407899 then (if q < 47064327 then (if q < 46461904 then (if q < 46249094 then (if q < 46060551 then (if q < 45907086 then (q == 45823616) else (if q < 45940434 then (q == 45907086) else (q == 45940434))) else (if q < 46095629 then (q == 46060551) else (if q < 46212447 then (q == 46095629) else (q == 46212447)))) else (if q < 46349173 then (if q < 46321660 then (q == 46249094) else (if q < 46324090 then (q == 46321660) else (q == 46324090))) else (if q < 46365912 then (q == 46349173) else (if q < 46431094 then (q == 46365912) else (q == 46431094))))) else (if q < 46757189 then (if q < 46657231 then (if q < 46477555 then (q == 46461904) else (if q < 46654621 then (q == 46477555) else (q == 46654621))) else (if q < 46674733 then (q == 46657231) else (if q < 46724361 then (q == 46674733) else (q == 46724361)))) else (if q < 46866623 then (if q < 46808086 then (q == 46757189) else (if q < 46810696 then (q == 46808086) else (q == 46810696))) else (if q < 46897433 then (q == 46866623) else (if q < 46910862 then (q == 46897433) else (q == 46910862)))))) else (if q < 47797090 then (if q < 47614158 then (if q < 47422268 then (if q < 47159890 then (q == 47064327) else (if q < 47310625 then (q == 47159890) else (q == 47310625))) else (if q < 47504724 then (q == 47422268) else (if q < 47543546 then (q == 47504724) else (q == 47543546)))) else (if q < 47697011 then (if q < 47644968 then (q == 47614158) else (if q < 47660364 then (q == 47644968) else (q == 47660364))) else (if q < 47766967 then (q == 47697011) else (if q < 47769577 then (q == 47766967) else (q == 47769577))))) else (if q < 47909821 then (if q < 47879011 then (if q < 47813829 then (q == 47797090) else (if q < 47876401 then (q == 47813829) else (q == 47876401))) else (if q < 47907211 then (q == 47879011) else (if q < 47907425 then (q == 47907211) else (q == 47907425)))) else (if q < 48179438 then (if q < 48169668 then (q == 47909821) else (if q < 48172278 then (q == 48169668) else (q == 48172278))) else (if q < 48323013 then (if q < 48291081 then (q == 48179438) else (q == 48291081)) else (if q < 48332903 then (q == 48323013) else (q == 48332903))))))) else (if q < 50518465 then (if q < 49445370 then (if q < 48626546 then (if q < 48517112 then (if q < 48432982 then (q == 48407899) else (if q < 48444546 then (q == 48432982) else (q == 48444546))) else (if q < 48544625 then (q == 48517112) else (if q < 48561364 then (q == 48544625) else (q == 48561364)))) else (if q < 48919813 then (if q < 48657356 then (q == 48626546) else (if q < 48758542 then (q == 48657356) else (q == 48758542))) else (if q < 49191826 then (q == 48919813) else (if q < 49345291 then (q == 49191826) else (q == 49345291))))) else (if q < 49770930 then (if q < 49627355 then (if q < 49506077 then (q == 49445370) else (if q < 49528893 then (q == 49506077) else (q == 49528893))) else (if q < 49638327 then (q == 49627355) else (if q < 49669137 then (q == 49638327) else (q == 49669137)))) else (if q < 49931594 then (if q < 49780820 then (q == 49770930) else (if q < 49880899 then (q == 49780820) else (q == 49880899))) else (if q < 50290004 then (q == 49931594) else (if q < 50374890 then (q == 50290004) else (q == 50374890)))))) else (if q < 51387278 then (if q < 50793208 then (if q < 50637133 then (if q < 50528355 then (q == 50518465) else (if q < 50628434 then (q == 50528355) else (q == 50628434))) else (if q < 50639743 then (q == 50637133) else (if q < 50790598 then (q == 50639743) else (q == 50790598)))) else (if q < 51086244 then (if q < 50893287 then (q == 50793208) else (if q < 50976810 then (q == 50893287) else (q == 50976810))) else (if q < 51117054 then (q == 51086244) else (if q < 51379511 then (q == 51117054) else (q == 51379511))))) else (if q < 51722136 then (if q < 51540743 then (if q < 51404780 then (q == 51387278) else (if q < 51412361 then (q == 51404780) else (q == 51412361))) else (if q < 51612702 then (q == 51540743) else (if q < 51640822 then (q == 51612702) else (q == 51640822)))) else (if q < 51752946 then (if q < 51724345 then (q == 51722136) else (if q < 51737921 then (q == 51724345) else (q == 51737921))) else (if q < 51864589 then (if q < 51833779 then (q == 51752946) else (q == 51833779)) else (if q < 52015403 then (q == 51864589) else (q == 52015403)))))))) else (if q < 56109558 then (if q < 54213251 then (if q < 53200863 then (if q < 52734524 then (if q < 52527137 then (if q < 52399059 then (q == 52127046) else (if q < 52485456 then (q == 52399059) else (q == 52485456))) else (if q < 52552524 then (q == 52527137) else (if q < 52625090 then (q == 52552524) else (q == 52625090)))) else (if q < 53027791 then (if q < 52765334 then (q == 52734524) else (if q < 52860278 then (q == 52765334) else (q == 52860278))) else (if q < 53060619 then (q == 53027791) else (if q < 53170053 then (q == 53060619) else (q == 53170053))))) else (if q < 53917588 then (if q < 53607813 then (if q < 53463320 then (q == 53200863) else (if q < 53488589 then (q == 53463320) else (q == 53488589))) else (if q < 53808154 then (q == 53607813) else (if q < 53846976 then (q == 53808154) else (q == 53846976)))) else (if q < 54073007 then (if q < 53948398 then (q == 53917588) else (if q < 54000441 then (q == 53948398) else (q == 54000441))) else (if q < 54182441 then (q == 54073007) else (if q < 54210855 then (q == 54182441) else (q == 54210855)))))) else (if q < 54929976 then (if q < 54610946 then (if q < 54500977 then (if q < 54475708 then (q == 54213251) else (if q < 54482868 then (q == 54475708) else (q == 54482868))) else (if q < 54592081 then (q == 54500977) else (if q < 54594511 then (q == 54592081) else (q == 54594511)))) else (if q < 54732325 then (if q < 54636333 then (q == 54610946) else (if q < 54701515 then (q == 54636333) else (q == 54701515))) else (if q < 54747976 then (q == 54732325) else (if q < 54820542 then (q == 54747976) else (q == 54820542))))) else (if q < 55648721 then (if q < 55223243 then (if q < 54960786 then (q == 54929976) else (if q < 54994782 then (q == 54960786) else (q == 54994782))) else (if q < 55495256 then (q == 55223243) else (if q < 55623334 then (q == 55495256) else (q == 55623334)))) else (if q < 55847101 then (if q < 55706857 then (q == 55648721) else (if q < 55816291 then (q == 55706857) else (q == 55816291))) else (if q < 56039998 then (if q < 55930785 then (q == 55847101) else (q == 55930785)) else (if q < 56084250 then (q == 56039998) else (q == 56084250))))))) else (if q < 58910164 then (if q < 57190234 then (if q < 56787533 then (if q < 56442699 then (if q < 56149432 then (q == 56109558) else (if q < 56180242 then (q == 56149432) else (q == 56180242))) else (if q < 56467968 then (q == 56442699) else (if q < 56678320 then (q == 56467968) else (q == 56678320)))) else (if q < 56927777 then (if q < 56831785 then (q == 56787533) else (if q < 56896967 then (q == 56831785) else (q == 56896967))) else (if q < 56943173 then (q == 56927777) else (if q < 57096638 then (q == 56943173) else (q == 57096638))))) else (if q < 57844173 then (if q < 57615712 then (if q < 57462247 then (q == 57190234) else (if q < 57590325 then (q == 57462247) else (q == 57590325))) else (if q < 57690708 then (q == 57615712) else (if q < 57790666 then (q == 57690708) else (q == 57790666)))) else (if q < 58193367 then (if q < 57900100 then (q == 57844173) else (if q < 57930910 then (q == 57900100) else (q == 57930910))) else (if q < 58730488 then (if q < 58577023 then (q == 58193367) else (q == 58577023)) else (if q < 58803054 then (q == 58730488) else (q == 58803054)))))) else (if q < 61172746 then (if q < 59811164 then (if q < 59063629 then (if q < 58912488 then (q == 58910164) else (if q < 58943298 then (q == 58912488) else (q == 58943298))) else (if q < 59205755 then (q == 59063629) else (if q < 59657699 then (q == 59205755) else (q == 59657699)))) else (if q < 60814297 then (if q < 60660832 then (q == 59811164) else (if q < 60770045 then (q == 60660832) else (q == 60770045))) else (if q < 60879479 then (q == 60814297) else (if q < 60910289 then (q == 60879479) else (q == 60910289))))) else (if q < 63893755 then (if q < 62771398 then (if q < 61673220 then (q == 61172746) else (if q < 61826685 then (q == 61673220) else (q == 61826685))) else (if q < 63640211 then (q == 62771398) else (if q < 63793676 then (q == 63640211) else (q == 63793676)))) else (if q < 67213719 then (if q < 67073475 then (q == 63893755) else (if q < 67182909 then (q == 67073475) else (q == 67182909))) else (if q < 69943641 then (if q < 67476176 then (q == 67213719) else (q == 67476176)) else (if q < 70097106 then (q == 69943641) else (q == 70097106)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 241599926 30085745 hit4) (upCost.drop 0) 4 58062010 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 34) 3 70097106 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 34) 2 47707817 22389289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 33) 3 70097106 0 = false := by
  change scan (hit4) (22389289 :: downCost.drop 34) 3 70097106 0 = false
  exact scan_reassemble (hit4) 22389289 (downCost.drop 34) 3 70097106 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 33) 2 47729736 22367370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 32) 3 70097106 0 = false := by
  change scan (hit4) (22367370 :: downCost.drop 33) 3 70097106 0 = false
  exact scan_reassemble (hit4) 22367370 (downCost.drop 33) 3 70097106 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 32) 2 47742180 22354926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 31) 3 70097106 0 = false := by
  change scan (hit4) (22354926 :: downCost.drop 32) 3 70097106 0 = false
  exact scan_reassemble (hit4) 22354926 (downCost.drop 32) 3 70097106 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 31) 2 47786146 22310960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 30) 3 70097106 0 = false := by
  change scan (hit4) (22310960 :: downCost.drop 31) 3 70097106 0 = false
  exact scan_reassemble (hit4) 22310960 (downCost.drop 31) 3 70097106 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 30) 2 47821597 22275509 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 29) 3 70097106 0 = false := by
  change scan (hit4) (22275509 :: downCost.drop 30) 3 70097106 0 = false
  exact scan_reassemble (hit4) 22275509 (downCost.drop 30) 3 70097106 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 29) 2 47885280 22211826 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 28) 3 70097106 0 = false := by
  change scan (hit4) (22211826 :: downCost.drop 29) 3 70097106 0 = false
  exact scan_reassemble (hit4) 22211826 (downCost.drop 29) 3 70097106 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 28) 2 47992726 22104380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 27) 3 70097106 0 = false := by
  change scan (hit4) (22104380 :: downCost.drop 28) 3 70097106 0 = false
  exact scan_reassemble (hit4) 22104380 (downCost.drop 28) 3 70097106 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 27) 2 48057439 22039667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 26) 3 70097106 0 = false := by
  change scan (hit4) (22039667 :: downCost.drop 27) 3 70097106 0 = false
  exact scan_reassemble (hit4) 22039667 (downCost.drop 27) 3 70097106 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 26) 2 48092816 22004290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 25) 3 70097106 0 = false := by
  change scan (hit4) (22004290 :: downCost.drop 26) 3 70097106 0 = false
  exact scan_reassemble (hit4) 22004290 (downCost.drop 26) 3 70097106 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 25) 2 48170019 21927087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 24) 3 70097106 0 = false := by
  change scan (hit4) (21927087 :: downCost.drop 25) 3 70097106 0 = false
  exact scan_reassemble (hit4) 21927087 (downCost.drop 25) 3 70097106 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 24) 2 48212013 21885093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 23) 3 70097106 0 = false := by
  change scan (hit4) (21885093 :: downCost.drop 24) 3 70097106 0 = false
  exact scan_reassemble (hit4) 21885093 (downCost.drop 24) 3 70097106 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 23) 2 48303218 21793888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 22) 3 70097106 0 = false := by
  change scan (hit4) (21793888 :: downCost.drop 23) 3 70097106 0 = false
  exact scan_reassemble (hit4) 21793888 (downCost.drop 23) 3 70097106 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 22) 2 48707790 21389316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 21) 3 70097106 0 = false := by
  change scan (hit4) (21389316 :: downCost.drop 22) 3 70097106 0 = false
  exact scan_reassemble (hit4) 21389316 (downCost.drop 22) 3 70097106 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 21) 2 48850937 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 20) 3 70097106 0 = false := by
  change scan (hit4) (21246169 :: downCost.drop 21) 3 70097106 0 = false
  exact scan_reassemble (hit4) 21246169 (downCost.drop 21) 3 70097106 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 20) 2 49091668 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 19) 3 70097106 0 = false := by
  change scan (hit4) (21005438 :: downCost.drop 20) 3 70097106 0 = false
  exact scan_reassemble (hit4) 21005438 (downCost.drop 20) 3 70097106 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 19) 2 49179275 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 18) 3 70097106 0 = false := by
  change scan (hit4) (20917831 :: downCost.drop 19) 3 70097106 0 = false
  exact scan_reassemble (hit4) 20917831 (downCost.drop 19) 3 70097106 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 18) 2 49677539 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 17) 3 70097106 0 = false := by
  change scan (hit4) (20419567 :: downCost.drop 18) 3 70097106 0 = false
  exact scan_reassemble (hit4) 20419567 (downCost.drop 18) 3 70097106 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 17) 2 49790044 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 16) 3 70097106 0 = false := by
  change scan (hit4) (20307062 :: downCost.drop 17) 3 70097106 0 = false
  exact scan_reassemble (hit4) 20307062 (downCost.drop 17) 3 70097106 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 16) 2 50155409 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 15) 3 70097106 0 = false := by
  change scan (hit4) (19941697 :: downCost.drop 16) 3 70097106 0 = false
  exact scan_reassemble (hit4) 19941697 (downCost.drop 16) 3 70097106 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 15) 2 50565153 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 14) 3 70097106 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 3 70097106 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 3 70097106 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 15) 2 50864672 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 15) 1 31332719 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 14) 2 50864672 19232434 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 50864672 19232434 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 50864672 19232434
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 13) 3 70097106 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 3 70097106 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 3 70097106 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 15) 2 51356125 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 15) 1 31824172 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 14) 2 51356125 18740981 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 51356125 18740981 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 51356125 18740981
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 14) 1 32123691 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 13) 2 51356125 18740981 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 51356125 18740981 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 51356125 18740981
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 12) 3 70097106 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 3 70097106 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 3 70097106 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 15) 2 51901461 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 15) 1 32369508 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 14) 2 51901461 18195645 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 51901461 18195645 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 51901461 18195645
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 14) 1 32669027 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 13) 2 51901461 18195645 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 51901461 18195645 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 51901461 18195645
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 13) 1 33160480 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 12) 2 51901461 18195645 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 51901461 18195645 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 51901461 18195645
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 11) 3 70097106 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 3 70097106 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 3 70097106 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 15) 2 52095867 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 15) 1 32563914 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 14) 2 52095867 18001239 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 52095867 18001239 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 52095867 18001239
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 14) 1 32863433 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 13) 2 52095867 18001239 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 52095867 18001239 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 52095867 18001239
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 13) 1 33354886 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 12) 2 52095867 18001239 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 52095867 18001239 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 52095867 18001239
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 12) 1 33900222 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 11) 2 52095867 18001239 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 52095867 18001239 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 52095867 18001239
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 10) 3 70097106 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 3 70097106 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 3 70097106 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 15) 2 53169118 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 15) 1 33637165 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 14) 2 53169118 16927988 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 53169118 16927988 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 53169118 16927988
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 14) 1 33936684 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 13) 2 53169118 16927988 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 53169118 16927988 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 53169118 16927988
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 13) 1 34428137 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 12) 2 53169118 16927988 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 53169118 16927988 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 53169118 16927988
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 12) 1 34973473 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 11) 2 53169118 16927988 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 53169118 16927988 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 53169118 16927988
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 11) 1 35167879 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 10) 2 53169118 16927988 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 53169118 16927988 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 53169118 16927988
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 9) 3 70097106 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 3 70097106 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 3 70097106 0
    (by decide) (by decide) down4Chunk68 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 15) 2 53405054 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 15) 1 33873101 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 14) 2 53405054 16692052 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 53405054 16692052 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 53405054 16692052
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 14) 1 34172620 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 13) 2 53405054 16692052 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 53405054 16692052 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 53405054 16692052
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 13) 1 34664073 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 12) 2 53405054 16692052 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 53405054 16692052 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 53405054 16692052
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 12) 1 35209409 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 11) 2 53405054 16692052 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 53405054 16692052 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 53405054 16692052
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 11) 1 35403815 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 10) 2 53405054 16692052 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 53405054 16692052 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 53405054 16692052
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 10) 1 36477066 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 9) 2 53405054 16692052 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 53405054 16692052 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 53405054 16692052
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 8) 3 70097106 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 3 70097106 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 3 70097106 0
    (by decide) (by decide) down4Chunk80 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 15) 2 53899431 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 15) 1 34367478 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 14) 2 53899431 16197675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 53899431 16197675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 53899431 16197675
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 14) 1 34666997 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 13) 2 53899431 16197675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 53899431 16197675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 53899431 16197675
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 13) 1 35158450 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 12) 2 53899431 16197675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 53899431 16197675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 53899431 16197675
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 12) 1 35703786 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 11) 2 53899431 16197675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 53899431 16197675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 53899431 16197675
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 11) 1 35898192 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 10) 2 53899431 16197675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 53899431 16197675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 53899431 16197675
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 10) 1 36971443 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 9) 2 53899431 16197675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 53899431 16197675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 53899431 16197675
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 9) 1 37207379 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 8) 2 53899431 16197675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 53899431 16197675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 53899431 16197675
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 7) 3 70097106 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 3 70097106 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 3 70097106 0
    (by decide) (by decide) down4Chunk94 down4Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 15) 2 54158184 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 15) 1 34626231 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 14) 2 54158184 15938922 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 54158184 15938922 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 54158184 15938922
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 14) 1 34925750 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 13) 2 54158184 15938922 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 54158184 15938922 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 54158184 15938922
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 13) 1 35417203 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 12) 2 54158184 15938922 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 54158184 15938922 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 54158184 15938922
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 12) 1 35962539 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 11) 2 54158184 15938922 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 54158184 15938922 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 54158184 15938922
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 11) 1 36156945 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 10) 2 54158184 15938922 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 54158184 15938922 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 54158184 15938922
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan (hit4) (downCost.drop 10) 1 37230196 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan (hit4) (downCost.drop 9) 2 54158184 15938922 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 54158184 15938922 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 54158184 15938922
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan (hit4) (downCost.drop 9) 1 37466132 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan (hit4) (downCost.drop 8) 2 54158184 15938922 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 54158184 15938922 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 54158184 15938922
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan (hit4) (downCost.drop 8) 1 37960509 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan (hit4) (downCost.drop 7) 2 54158184 15938922 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 54158184 15938922 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 54158184 15938922
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk128 : scan (hit4) (downCost.drop 6) 3 70097106 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 3 70097106 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 3 70097106 0
    (by decide) (by decide) down4Chunk110 down4Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk129 : scan (hit4) (downCost.drop 15) 2 55882685 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk130 : scan (hit4) (downCost.drop 15) 1 36350732 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk131 : scan (hit4) (downCost.drop 14) 2 55882685 14214421 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 55882685 14214421 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 55882685 14214421
    (by decide) (by decide) down4Chunk129 down4Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk132 : scan (hit4) (downCost.drop 14) 1 36650251 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk133 : scan (hit4) (downCost.drop 13) 2 55882685 14214421 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 55882685 14214421 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 55882685 14214421
    (by decide) (by decide) down4Chunk131 down4Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk134 : scan (hit4) (downCost.drop 13) 1 37141704 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk135 : scan (hit4) (downCost.drop 12) 2 55882685 14214421 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 55882685 14214421 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 55882685 14214421
    (by decide) (by decide) down4Chunk133 down4Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk136 : scan (hit4) (downCost.drop 12) 1 37687040 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk137 : scan (hit4) (downCost.drop 11) 2 55882685 14214421 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 55882685 14214421 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 55882685 14214421
    (by decide) (by decide) down4Chunk135 down4Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk138 : scan (hit4) (downCost.drop 11) 1 37881446 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk139 : scan (hit4) (downCost.drop 10) 2 55882685 14214421 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 55882685 14214421 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 55882685 14214421
    (by decide) (by decide) down4Chunk137 down4Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk140 : scan (hit4) (downCost.drop 10) 1 38954697 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk141 : scan (hit4) (downCost.drop 9) 2 55882685 14214421 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 55882685 14214421 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 55882685 14214421
    (by decide) (by decide) down4Chunk139 down4Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk142 : scan (hit4) (downCost.drop 9) 1 39190633 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk143 : scan (hit4) (downCost.drop 8) 2 55882685 14214421 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 55882685 14214421 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 55882685 14214421
    (by decide) (by decide) down4Chunk141 down4Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk144 : scan (hit4) (downCost.drop 8) 1 39685010 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk145 : scan (hit4) (downCost.drop 7) 2 55882685 14214421 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 55882685 14214421 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 55882685 14214421
    (by decide) (by decide) down4Chunk143 down4Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk146 : scan (hit4) (downCost.drop 7) 1 39943763 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk147 : scan (hit4) (downCost.drop 6) 2 55882685 14214421 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 55882685 14214421 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 55882685 14214421
    (by decide) (by decide) down4Chunk145 down4Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk148 : scan (hit4) (downCost.drop 5) 3 70097106 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 3 70097106 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 3 70097106 0
    (by decide) (by decide) down4Chunk128 down4Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk149 : scan (hit4) (downCost.drop 15) 2 57927910 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk150 : scan (hit4) (downCost.drop 15) 1 38395957 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk151 : scan (hit4) (downCost.drop 14) 2 57927910 12169196 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 57927910 12169196 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 57927910 12169196
    (by decide) (by decide) down4Chunk149 down4Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk152 : scan (hit4) (downCost.drop 14) 1 38695476 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk153 : scan (hit4) (downCost.drop 13) 2 57927910 12169196 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 57927910 12169196 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 57927910 12169196
    (by decide) (by decide) down4Chunk151 down4Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk154 : scan (hit4) (downCost.drop 13) 1 39186929 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk155 : scan (hit4) (downCost.drop 12) 2 57927910 12169196 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 57927910 12169196 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 57927910 12169196
    (by decide) (by decide) down4Chunk153 down4Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk156 : scan (hit4) (downCost.drop 12) 1 39732265 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk157 : scan (hit4) (downCost.drop 11) 2 57927910 12169196 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 57927910 12169196 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 57927910 12169196
    (by decide) (by decide) down4Chunk155 down4Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk158 : scan (hit4) (downCost.drop 11) 1 39926671 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk159 : scan (hit4) (downCost.drop 10) 2 57927910 12169196 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 57927910 12169196 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 57927910 12169196
    (by decide) (by decide) down4Chunk157 down4Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk160 : scan (hit4) (downCost.drop 10) 1 40999922 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk161 : scan (hit4) (downCost.drop 9) 2 57927910 12169196 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 57927910 12169196 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 57927910 12169196
    (by decide) (by decide) down4Chunk159 down4Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk162 : scan (hit4) (downCost.drop 9) 1 41235858 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk163 : scan (hit4) (downCost.drop 8) 2 57927910 12169196 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 57927910 12169196 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 57927910 12169196
    (by decide) (by decide) down4Chunk161 down4Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk164 : scan (hit4) (downCost.drop 8) 1 41730235 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk165 : scan (hit4) (downCost.drop 7) 2 57927910 12169196 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 57927910 12169196 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 57927910 12169196
    (by decide) (by decide) down4Chunk163 down4Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk166 : scan (hit4) (downCost.drop 7) 1 41988988 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk167 : scan (hit4) (downCost.drop 6) 2 57927910 12169196 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 57927910 12169196 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 57927910 12169196
    (by decide) (by decide) down4Chunk165 down4Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk168 : scan (hit4) (downCost.drop 6) 1 43713489 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk169 : scan (hit4) (downCost.drop 5) 2 57927910 12169196 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 57927910 12169196 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 57927910 12169196
    (by decide) (by decide) down4Chunk167 down4Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk170 : scan (hit4) (downCost.drop 4) 3 70097106 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 3 70097106 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 3 70097106 0
    (by decide) (by decide) down4Chunk148 down4Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk171 : scan (hit4) (downCost.drop 15) 2 58687345 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk172 : scan (hit4) (downCost.drop 15) 1 39155392 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk173 : scan (hit4) (downCost.drop 14) 2 58687345 11409761 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 58687345 11409761 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 58687345 11409761
    (by decide) (by decide) down4Chunk171 down4Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk174 : scan (hit4) (downCost.drop 14) 1 39454911 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk175 : scan (hit4) (downCost.drop 13) 2 58687345 11409761 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 58687345 11409761 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 58687345 11409761
    (by decide) (by decide) down4Chunk173 down4Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk176 : scan (hit4) (downCost.drop 13) 1 39946364 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk177 : scan (hit4) (downCost.drop 12) 2 58687345 11409761 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 58687345 11409761 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 58687345 11409761
    (by decide) (by decide) down4Chunk175 down4Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk178 : scan (hit4) (downCost.drop 12) 1 40491700 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk179 : scan (hit4) (downCost.drop 11) 2 58687345 11409761 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 58687345 11409761 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 58687345 11409761
    (by decide) (by decide) down4Chunk177 down4Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk180 : scan (hit4) (downCost.drop 11) 1 40686106 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk181 : scan (hit4) (downCost.drop 10) 2 58687345 11409761 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 58687345 11409761 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 58687345 11409761
    (by decide) (by decide) down4Chunk179 down4Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk182 : scan (hit4) (downCost.drop 10) 1 41759357 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk183 : scan (hit4) (downCost.drop 9) 2 58687345 11409761 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 58687345 11409761 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 58687345 11409761
    (by decide) (by decide) down4Chunk181 down4Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk184 : scan (hit4) (downCost.drop 9) 1 41995293 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk185 : scan (hit4) (downCost.drop 8) 2 58687345 11409761 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 58687345 11409761 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 58687345 11409761
    (by decide) (by decide) down4Chunk183 down4Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk186 : scan (hit4) (downCost.drop 8) 1 42489670 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk187 : scan (hit4) (downCost.drop 7) 2 58687345 11409761 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 58687345 11409761 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 58687345 11409761
    (by decide) (by decide) down4Chunk185 down4Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk188 : scan (hit4) (downCost.drop 7) 1 42748423 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk189 : scan (hit4) (downCost.drop 6) 2 58687345 11409761 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 58687345 11409761 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 58687345 11409761
    (by decide) (by decide) down4Chunk187 down4Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk190 : scan (hit4) (downCost.drop 6) 1 44472924 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk191 : scan (hit4) (downCost.drop 5) 2 58687345 11409761 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 58687345 11409761 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 58687345 11409761
    (by decide) (by decide) down4Chunk189 down4Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk192 : scan (hit4) (downCost.drop 5) 1 46518149 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk193 : scan (hit4) (downCost.drop 4) 2 58687345 11409761 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 2 58687345 11409761 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 2 58687345 11409761
    (by decide) (by decide) down4Chunk191 down4Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk194 : scan (hit4) (downCost.drop 3) 3 70097106 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 3 70097106 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 3 70097106 0
    (by decide) (by decide) down4Chunk170 down4Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk195 : scan (hit4) (downCost.drop 15) 2 59082431 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk196 : scan (hit4) (downCost.drop 15) 1 39550478 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk197 : scan (hit4) (downCost.drop 14) 2 59082431 11014675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 59082431 11014675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 59082431 11014675
    (by decide) (by decide) down4Chunk195 down4Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk198 : scan (hit4) (downCost.drop 14) 1 39849997 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk199 : scan (hit4) (downCost.drop 13) 2 59082431 11014675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 59082431 11014675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 59082431 11014675
    (by decide) (by decide) down4Chunk197 down4Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk200 : scan (hit4) (downCost.drop 13) 1 40341450 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk201 : scan (hit4) (downCost.drop 12) 2 59082431 11014675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 59082431 11014675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 59082431 11014675
    (by decide) (by decide) down4Chunk199 down4Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk202 : scan (hit4) (downCost.drop 12) 1 40886786 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk203 : scan (hit4) (downCost.drop 11) 2 59082431 11014675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 59082431 11014675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 59082431 11014675
    (by decide) (by decide) down4Chunk201 down4Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk204 : scan (hit4) (downCost.drop 11) 1 41081192 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk205 : scan (hit4) (downCost.drop 10) 2 59082431 11014675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 59082431 11014675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 59082431 11014675
    (by decide) (by decide) down4Chunk203 down4Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk206 : scan (hit4) (downCost.drop 10) 1 42154443 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk207 : scan (hit4) (downCost.drop 9) 2 59082431 11014675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 59082431 11014675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 59082431 11014675
    (by decide) (by decide) down4Chunk205 down4Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk208 : scan (hit4) (downCost.drop 9) 1 42390379 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk209 : scan (hit4) (downCost.drop 8) 2 59082431 11014675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 59082431 11014675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 59082431 11014675
    (by decide) (by decide) down4Chunk207 down4Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk210 : scan (hit4) (downCost.drop 8) 1 42884756 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk211 : scan (hit4) (downCost.drop 7) 2 59082431 11014675 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 59082431 11014675 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 59082431 11014675
    (by decide) (by decide) down4Chunk209 down4Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk212 : scan (hit4) (downCost.drop 7) 1 43143509 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk213 : scan (hit4) (downCost.drop 6) 2 59082431 11014675 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 59082431 11014675 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 59082431 11014675
    (by decide) (by decide) down4Chunk211 down4Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk214 : scan (hit4) (downCost.drop 6) 1 44868010 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk215 : scan (hit4) (downCost.drop 5) 2 59082431 11014675 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 59082431 11014675 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 59082431 11014675
    (by decide) (by decide) down4Chunk213 down4Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk216 : scan (hit4) (downCost.drop 5) 1 46913235 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk217 : scan (hit4) (downCost.drop 4) 2 59082431 11014675 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 2 59082431 11014675 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 2 59082431 11014675
    (by decide) (by decide) down4Chunk215 down4Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk218 : scan (hit4) (downCost.drop 4) 1 47672670 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk219 : scan (hit4) (downCost.drop 3) 2 59082431 11014675 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 2 59082431 11014675 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 2 59082431 11014675
    (by decide) (by decide) down4Chunk217 down4Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk220 : scan (hit4) (downCost.drop 2) 3 70097106 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 3) 3 70097106 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 3) 3 70097106 0
    (by decide) (by decide) down4Chunk194 down4Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk221 : scan (hit4) (downCost.drop 15) 2 59904252 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk222 : scan (hit4) (downCost.drop 15) 1 40372299 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk223 : scan (hit4) (downCost.drop 14) 2 59904252 10192854 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 59904252 10192854 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 59904252 10192854
    (by decide) (by decide) down4Chunk221 down4Chunk222

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk224 : scan (hit4) (downCost.drop 14) 1 40671818 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk225 : scan (hit4) (downCost.drop 13) 2 59904252 10192854 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 59904252 10192854 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 59904252 10192854
    (by decide) (by decide) down4Chunk223 down4Chunk224

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk226 : scan (hit4) (downCost.drop 13) 1 41163271 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk227 : scan (hit4) (downCost.drop 12) 2 59904252 10192854 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 59904252 10192854 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 59904252 10192854
    (by decide) (by decide) down4Chunk225 down4Chunk226

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk228 : scan (hit4) (downCost.drop 12) 1 41708607 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk229 : scan (hit4) (downCost.drop 11) 2 59904252 10192854 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 59904252 10192854 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 59904252 10192854
    (by decide) (by decide) down4Chunk227 down4Chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk230 : scan (hit4) (downCost.drop 11) 1 41903013 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk231 : scan (hit4) (downCost.drop 10) 2 59904252 10192854 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 59904252 10192854 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 59904252 10192854
    (by decide) (by decide) down4Chunk229 down4Chunk230

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk232 : scan (hit4) (downCost.drop 10) 1 42976264 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk233 : scan (hit4) (downCost.drop 9) 2 59904252 10192854 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 59904252 10192854 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 59904252 10192854
    (by decide) (by decide) down4Chunk231 down4Chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk234 : scan (hit4) (downCost.drop 9) 1 43212200 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk235 : scan (hit4) (downCost.drop 8) 2 59904252 10192854 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 59904252 10192854 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 59904252 10192854
    (by decide) (by decide) down4Chunk233 down4Chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk236 : scan (hit4) (downCost.drop 8) 1 43706577 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk237 : scan (hit4) (downCost.drop 7) 2 59904252 10192854 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 59904252 10192854 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 59904252 10192854
    (by decide) (by decide) down4Chunk235 down4Chunk236

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk238 : scan (hit4) (downCost.drop 7) 1 43965330 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk239 : scan (hit4) (downCost.drop 6) 2 59904252 10192854 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 59904252 10192854 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 59904252 10192854
    (by decide) (by decide) down4Chunk237 down4Chunk238

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk240 : scan (hit4) (downCost.drop 6) 1 45689831 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk241 : scan (hit4) (downCost.drop 5) 2 59904252 10192854 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 59904252 10192854 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 59904252 10192854
    (by decide) (by decide) down4Chunk239 down4Chunk240

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk242 : scan (hit4) (downCost.drop 5) 1 47735056 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk243 : scan (hit4) (downCost.drop 4) 2 59904252 10192854 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 2 59904252 10192854 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 2 59904252 10192854
    (by decide) (by decide) down4Chunk241 down4Chunk242

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk244 : scan (hit4) (downCost.drop 4) 1 48494491 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk245 : scan (hit4) (downCost.drop 3) 2 59904252 10192854 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 2 59904252 10192854 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 2 59904252 10192854
    (by decide) (by decide) down4Chunk243 down4Chunk244

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk246 : scan (hit4) (downCost.drop 3) 1 48889577 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk247 : scan (hit4) (downCost.drop 2) 2 59904252 10192854 = false := by
  change scan (hit4) (11014675 :: downCost.drop 3) 2 59904252 10192854 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 3) 2 59904252 10192854
    (by decide) (by decide) down4Chunk245 down4Chunk246

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk248 : scan (hit4) (downCost.drop 1) 3 70097106 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 2) 3 70097106 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 2) 3 70097106 0
    (by decide) (by decide) down4Chunk220 down4Chunk247

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk249 : scan (hit4) (downCost.drop 15) 2 61218890 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk250 : scan (hit4) (downCost.drop 15) 1 41686937 28410169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk251 : scan (hit4) (downCost.drop 14) 2 61218890 8878216 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 61218890 8878216 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 61218890 8878216
    (by decide) (by decide) down4Chunk249 down4Chunk250

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk252 : scan (hit4) (downCost.drop 14) 1 41986456 28110650 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk253 : scan (hit4) (downCost.drop 13) 2 61218890 8878216 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 61218890 8878216 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 61218890 8878216
    (by decide) (by decide) down4Chunk251 down4Chunk252

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk254 : scan (hit4) (downCost.drop 13) 1 42477909 27619197 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk255 : scan (hit4) (downCost.drop 12) 2 61218890 8878216 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 61218890 8878216 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 61218890 8878216
    (by decide) (by decide) down4Chunk253 down4Chunk254

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk256 : scan (hit4) (downCost.drop 12) 1 43023245 27073861 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk257 : scan (hit4) (downCost.drop 11) 2 61218890 8878216 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 61218890 8878216 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 61218890 8878216
    (by decide) (by decide) down4Chunk255 down4Chunk256

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk258 : scan (hit4) (downCost.drop 11) 1 43217651 26879455 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk259 : scan (hit4) (downCost.drop 10) 2 61218890 8878216 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 61218890 8878216 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 61218890 8878216
    (by decide) (by decide) down4Chunk257 down4Chunk258

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk260 : scan (hit4) (downCost.drop 10) 1 44290902 25806204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk261 : scan (hit4) (downCost.drop 9) 2 61218890 8878216 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 61218890 8878216 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 61218890 8878216
    (by decide) (by decide) down4Chunk259 down4Chunk260

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk262 : scan (hit4) (downCost.drop 9) 1 44526838 25570268 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk263 : scan (hit4) (downCost.drop 8) 2 61218890 8878216 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 61218890 8878216 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 61218890 8878216
    (by decide) (by decide) down4Chunk261 down4Chunk262

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk264 : scan (hit4) (downCost.drop 8) 1 45021215 25075891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk265 : scan (hit4) (downCost.drop 7) 2 61218890 8878216 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 61218890 8878216 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 61218890 8878216
    (by decide) (by decide) down4Chunk263 down4Chunk264

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk266 : scan (hit4) (downCost.drop 7) 1 45279968 24817138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk267 : scan (hit4) (downCost.drop 6) 2 61218890 8878216 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 61218890 8878216 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 61218890 8878216
    (by decide) (by decide) down4Chunk265 down4Chunk266

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk268 : scan (hit4) (downCost.drop 6) 1 47004469 23092637 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk269 : scan (hit4) (downCost.drop 5) 2 61218890 8878216 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 61218890 8878216 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 61218890 8878216
    (by decide) (by decide) down4Chunk267 down4Chunk268

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk270 : scan (hit4) (downCost.drop 5) 1 49049694 21047412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk271 : scan (hit4) (downCost.drop 4) 2 61218890 8878216 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 2 61218890 8878216 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 2 61218890 8878216
    (by decide) (by decide) down4Chunk269 down4Chunk270

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk272 : scan (hit4) (downCost.drop 4) 1 49809129 20287977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk273 : scan (hit4) (downCost.drop 3) 2 61218890 8878216 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 2 61218890 8878216 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 2 61218890 8878216
    (by decide) (by decide) down4Chunk271 down4Chunk272

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk274 : scan (hit4) (downCost.drop 3) 1 50204215 19892891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk275 : scan (hit4) (downCost.drop 2) 2 61218890 8878216 = false := by
  change scan (hit4) (11014675 :: downCost.drop 3) 2 61218890 8878216 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 3) 2 61218890 8878216
    (by decide) (by decide) down4Chunk273 down4Chunk274

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk276 : scan (hit4) (downCost.drop 2) 1 51026036 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk277 : scan (hit4) (downCost.drop 1) 2 61218890 8878216 = false := by
  change scan (hit4) (10192854 :: downCost.drop 2) 2 61218890 8878216 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 2) 2 61218890 8878216
    (by decide) (by decide) down4Chunk275 down4Chunk276

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 70097106 0 = false := by
  change scan (hit4) (8878216 :: downCost.drop 1) 3 70097106 0 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 1) 3 70097106 0
    (by decide) (by decide) down4Chunk248 down4Chunk277

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 241599926 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 241599926 88147755 3 4 30085745 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([8878216,10192854,11014675] : List ℕ).toFinset downCost.toFinset 3 11014675 30085745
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H4 := SparseExchangePoints.answer
