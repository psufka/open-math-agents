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



private def downCost : List ℕ := [11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 249910431+79837250 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 31835621 then (if q < 26118963 then (if q < 24120908 then (if q < 23248797 then (if q < 22901452 then (if q < 22672991 then (if q < 22582916 then (if q < 22503692 then (if q < 22473482 then (q == 22464870) else (q == 22473482)) else (if q < 22552812 then (q == 22503692) else (if q < 22574304 then (q == 22552812) else (q == 22574304)))) else (if q < 22647722 then (if q < 22605114 then (q == 22582916) else (if q < 22613726 then (q == 22605114) else (q == 22613726))) else (if q < 22657157 then (q == 22647722) else (if q < 22662025 then (q == 22657157) else (q == 22662025))))) else (if q < 22867571 then (if q < 22771459 then (if q < 22706277 then (q == 22672991) else (if q < 22729723 then (q == 22706277) else (q == 22729723))) else (if q < 22802269 then (q == 22771459) else (if q < 22839157 then (q == 22802269) else (q == 22839157)))) else (if q < 22883343 then (if q < 22869967 then (q == 22867571) else (if q < 22876183 then (q == 22869967) else (q == 22876183))) else (if q < 22883854 then (q == 22883343) else (if q < 22885953 then (q == 22883854) else (q == 22885953)))))) else (if q < 23064726 then (if q < 23011421 then (if q < 22926953 then (if q < 22903455 then (q == 22901452) else (if q < 22914122 then (q == 22903455) else (q == 22914122))) else (if q < 22992556 then (q == 22926953) else (if q < 22993288 then (q == 22992556) else (q == 22993288)))) else (if q < 23036387 then (if q < 23014031 then (q == 23011421) else (if q < 23024098 then (q == 23014031) else (q == 23024098))) else (if q < 23036808 then (q == 23036387) else (if q < 23039418 then (q == 23036808) else (q == 23039418))))) else (if q < 23132424 then (if q < 23097554 then (if q < 23067197 then (q == 23064726) else (if q < 23067587 then (q == 23067197) else (q == 23067587))) else (if q < 23101990 then (q == 23097554) else (if q < 23132047 then (q == 23101990) else (q == 23132047)))) else (if q < 23148196 then (if q < 23132800 then (q == 23132424) else (if q < 23139584 then (q == 23132800) else (q == 23139584))) else (if q < 23206988 then (q == 23148196) else (if q < 23237798 then (q == 23206988) else (q == 23237798))))))) else (if q < 23661657 then (if q < 23389041 then (if q < 23293049 then (if q < 23276274 then (if q < 23251227 then (q == 23248797) else (q == 23251227)) else (if q < 23285512 then (q == 23276274) else (if q < 23286555 then (q == 23285512) else (q == 23286555)))) else (if q < 23354923 then (if q < 23301661 then (q == 23293049) else (if q < 23329654 then (q == 23301661) else (q == 23329654))) else (if q < 23358231 then (q == 23354923) else (if q < 23359797 then (q == 23358231) else (q == 23359797))))) else (if q < 23500255 then (if q < 23469231 then (if q < 23395257 then (q == 23389041) else (if q < 23404692 then (q == 23395257) else (q == 23404692))) else (if q < 23477258 then (q == 23469231) else (if q < 23500041 then (q == 23477258) else (q == 23500041)))) else (if q < 23617502 then (if q < 23584368 then (q == 23500255) else (if q < 23586692 then (q == 23584368) else (q == 23586692))) else (if q < 23650990 then (q == 23617502) else (if q < 23651498 then (q == 23650990) else (q == 23651498)))))) else (if q < 23925733 then (if q < 23795348 then (if q < 23762498 then (if q < 23674488 then (q == 23661657) else (if q < 23737833 then (q == 23674488) else (q == 23737833))) else (if q < 23772268 then (q == 23762498) else (if q < 23783922 then (q == 23772268) else (q == 23783922)))) else (if q < 23879959 then (if q < 23814732 then (q == 23795348) else (if q < 23815122 then (q == 23814732) else (q == 23815122))) else (if q < 23895731 then (q == 23879959) else (if q < 23915843 then (q == 23895731) else (q == 23915843))))) else (if q < 24049196 then (if q < 24000729 then (if q < 23995689 then (q == 23925733) else (if q < 23998299 then (q == 23995689) else (q == 23998299))) else (if q < 24023809 then (q == 24000729) else (if q < 24025812 then (q == 24023809) else (q == 24025812)))) else (if q < 24107332 then (if q < 24077189 then (q == 24049196) else (if q < 24105123 then (q == 24077189) else (q == 24105123))) else (if q < 24107733 then (q == 24107332) else (if q < 24109942 then (q == 24107733) else (q == 24109942)))))))) else (if q < 24938121 then (if q < 24519803 then (if q < 24331771 then (if q < 24216766 then (if q < 24138543 then (if q < 24135933 then (q == 24120908) else (q == 24135933)) else (if q < 24151972 then (q == 24138543) else (if q < 24154194 then (q == 24151972) else (q == 24154194)))) else (if q < 24250186 then (if q < 24219376 then (q == 24216766) else (if q < 24247576 then (q == 24219376) else (q == 24247576))) else (if q < 24305437 then (q == 24250186) else (if q < 24331260 then (q == 24305437) else (q == 24331260))))) else (if q < 24472015 then (if q < 24401000 then (if q < 24349202 then (q == 24331771) else (if q < 24398390 then (q == 24349202) else (q == 24398390))) else (if q < 24440473 then (q == 24401000) else (if q < 24441205 then (q == 24440473) else (q == 24441205)))) else (if q < 24502667 then (if q < 24477280 then (q == 24472015) else (if q < 24484725 then (q == 24477280) else (q == 24484725))) else (if q < 24510033 then (q == 24502667) else (if q < 24512643 then (q == 24510033) else (q == 24512643)))))) else (if q < 24774003 then (if q < 24696714 then (if q < 24587501 then (if q < 24549907 then (q == 24519803) else (if q < 24580717 then (q == 24549907) else (q == 24580717))) else (if q < 24663378 then (q == 24587501) else (if q < 24673268 then (q == 24663378) else (q == 24673268)))) else (if q < 24745834 then (if q < 24734472 then (q == 24696714) else (if q < 24740966 then (q == 24734472) else (q == 24740966))) else (if q < 24759741 then (q == 24745834) else (if q < 24773347 then (q == 24759741) else (q == 24773347))))) else (if q < 24855268 then (if q < 24806148 then (if q < 24782046 then (q == 24774003) else (if q < 24784656 then (q == 24782046) else (q == 24784656))) else (if q < 24836958 then (q == 24806148) else (if q < 24843174 then (q == 24836958) else (q == 24843174)))) else (if q < 24886078 then (if q < 24868443 then (q == 24855268) else (if q < 24883437 then (q == 24868443) else (q == 24883437))) else (if q < 24914247 then (q == 24886078) else (if q < 24935511 then (q == 24914247) else (q == 24935511))))))) else (if q < 25497113 then (if q < 25188740 then (if q < 25099415 then (if q < 25038200 then (if q < 25008077 then (q == 24938121) else (q == 25008077)) else (if q < 25079306 then (q == 25038200) else (if q < 25098907 then (q == 25079306) else (q == 25098907)))) else (if q < 25148321 then (if q < 25115187 then (q == 25099415) else (if q < 25117511 then (q == 25115187) else (q == 25117511))) else (if q < 25148535 then (q == 25148321) else (if q < 25176704 then (q == 25148535) else (q == 25176704))))) else (if q < 25343648 then (if q < 25250150 then (if q < 25219550 then (q == 25188740) else (if q < 25243265 then (q == 25219550) else (q == 25243265))) else (if q < 25268652 then (q == 25250150) else (if q < 25335036 then (q == 25268652) else (q == 25335036)))) else (if q < 25444249 then (if q < 25410778 then (q == 25343648) else (if q < 25443606 then (q == 25410778) else (q == 25443606))) else (if q < 25482007 then (q == 25444249) else (if q < 25488501 then (q == 25482007) else (q == 25488501)))))) else (if q < 25846307 then (if q < 25599889 then (if q < 25553683 then (if q < 25532191 then (q == 25497113) else (if q < 25553040 then (q == 25532191) else (q == 25553040))) else (if q < 25583850 then (q == 25553683) else (if q < 25584493 then (q == 25583850) else (q == 25584493)))) else (if q < 25754020 then (if q < 25685656 then (q == 25599889) else (if q < 25753354 then (q == 25685656) else (q == 25753354))) else (if q < 25785735 then (q == 25754020) else (if q < 25797119 then (q == 25785735) else (q == 25797119))))) else (if q < 25950584 then (if q < 25882098 then (if q < 25846950 then (q == 25846307) else (if q < 25862722 then (q == 25846950) else (q == 25862722))) else (if q < 25882834 then (q == 25882098) else (if q < 25907485 then (q == 25882834) else (q == 25907485)))) else (if q < 25999652 then (if q < 25967720 then (q == 25950584) else (if q < 25990800 then (q == 25967720) else (q == 25990800))) else (if q < 26016187 then (q == 25999652) else (if q < 26111295 then (q == 26016187) else (q == 26111295))))))))) else (if q < 28825686 then (if q < 27345776 then (if q < 26698119 then (if q < 26347424 then (if q < 26229963 then (if q < 26191141 then (if q < 26121185 then (q == 26118963) else (q == 26121185)) else (if q < 26193751 then (q == 26191141) else (if q < 26221264 then (q == 26193751) else (q == 26221264)))) else (if q < 26303185 then (if q < 26272428 then (q == 26229963) else (if q < 26300575 then (q == 26272428) else (q == 26300575))) else (if q < 26331385 then (q == 26303185) else (if q < 26333995 then (q == 26331385) else (q == 26333995))))) else (if q < 26565428 then (if q < 26455994 then (if q < 26372507 then (q == 26347424) else (if q < 26383428 then (q == 26372507) else (q == 26383428))) else (if q < 26500889 then (q == 26455994) else (if q < 26544654 then (q == 26500889) else (q == 26544654)))) else (if q < 26596452 then (if q < 26593842 then (q == 26565428) else (if q < 26596238 then (q == 26593842) else (q == 26596238))) else (if q < 26630369 then (q == 26596452) else (if q < 26698067 then (q == 26630369) else (q == 26698067)))))) else (if q < 27115312 then (if q < 26977498 then (if q < 26865855 then (if q < 26747187 then (q == 26698119) else (if q < 26858695 then (q == 26747187) else (q == 26858695))) else (if q < 26868465 then (q == 26865855) else (if q < 26975068 then (q == 26868465) else (q == 26975068)))) else (if q < 27019320 then (if q < 26980108 then (q == 26977498) else (if q < 27005191 then (q == 26980108) else (q == 27005191))) else (if q < 27021930 then (q == 27019320) else (if q < 27084502 then (q == 27021930) else (q == 27084502))))) else (if q < 27205532 then (if q < 27133573 then (if q < 27122009 then (q == 27115312) else (if q < 27130963 then (q == 27122009) else (q == 27130963))) else (if q < 27201937 then (q == 27133573) else (if q < 27203529 then (q == 27201937) else (q == 27203529)))) else (if q < 27312963 then (if q < 27233652 then (q == 27205532) else (if q < 27310639 then (q == 27233652) else (q == 27310639))) else (if q < 27314966 then (q == 27312963) else (if q < 27343773 then (q == 27314966) else (q == 27343773))))))) else (if q < 27966643 then (if q < 27657000 then (if q < 27566880 then (if q < 27377769 then (if q < 27355402 then (q == 27345776) else (q == 27355402)) else (if q < 27445602 then (q == 27377769) else (if q < 27464104 then (q == 27445602) else (q == 27464104)))) else (if q < 27616000 then (if q < 27606230 then (q == 27566880) else (if q < 27608233 then (q == 27606230) else (q == 27608233))) else (if q < 27633502 then (q == 27616000) else (if q < 27644169 then (q == 27633502) else (q == 27644169))))) else (if q < 27797634 then (if q < 27766434 then (if q < 27720345 then (q == 27657000) else (if q < 27752726 then (q == 27720345) else (q == 27752726))) else (if q < 27769465 then (q == 27766434) else (if q < 27797244 then (q == 27769465) else (q == 27797244)))) else (if q < 27878243 then (if q < 27820424 then (q == 27797634) else (if q < 27869544 then (q == 27820424) else (q == 27869544))) else (if q < 27949472 then (q == 27878243) else (if q < 27953067 then (q == 27949472) else (q == 27953067)))))) else (if q < 28355768 then (if q < 28102937 then (if q < 28062501 then (if q < 28031708 then (q == 27966643) else (if q < 28059701 then (q == 28031708) else (q == 28059701))) else (if q < 28078286 then (q == 28062501) else (if q < 28093311 then (q == 28078286) else (q == 28093311)))) else (if q < 28313772 then (if q < 28195104 then (q == 28102937) else (if q < 28217920 then (q == 28195104) else (q == 28217920))) else (if q < 28314415 then (q == 28313772) else (if q < 28327354 then (q == 28314415) else (q == 28327354))))) else (if q < 28563229 then (if q < 28467237 then (if q < 28358164 then (q == 28355768) else (if q < 28422985 then (q == 28358164) else (q == 28422985))) else (if q < 28467880 then (q == 28467237) else (if q < 28532419 then (q == 28467880) else (q == 28532419)))) else (if q < 28645890 then (if q < 28567959 then (q == 28563229) else (if q < 28620621 then (q == 28567959) else (q == 28620621))) else (if q < 28714178 then (q == 28645890) else (if q < 28755859 then (q == 28714178) else (q == 28755859)))))))) else (if q < 30227160 then (if q < 29464519 then (if q < 29170520 then (if q < 29061818 then (if q < 28976421 then (if q < 28965455 then (q == 28825686) else (q == 28965455)) else (if q < 28979031 then (q == 28976421) else (if q < 29061307 then (q == 28979031) else (q == 29061307)))) else (if q < 29081419 then (if q < 29063917 then (q == 29061818) else (if q < 29074889 then (q == 29063917) else (q == 29074889))) else (if q < 29089000 then (q == 29081419) else (if q < 29105699 then (q == 29089000) else (q == 29105699))))) else (if q < 29279954 then (if q < 29202062 then (if q < 29171252 then (q == 29170520) else (if q < 29200643 then (q == 29171252) else (q == 29200643))) else (if q < 29214772 then (q == 29202062) else (if q < 29217382 then (q == 29214772) else (q == 29217382)))) else (if q < 29326160 then (if q < 29310764 then (q == 29279954) else (if q < 29317461 then (q == 29310764) else (q == 29317461))) else (if q < 29368156 then (q == 29326160) else (if q < 29400984 then (q == 29368156) else (q == 29400984)))))) else (if q < 29836535 then (if q < 29661661 then (if q < 29541228 then (if q < 29479625 then (q == 29464519) else (if q < 29510418 then (q == 29479625) else (q == 29510418))) else (if q < 29552227 then (q == 29541228) else (if q < 29573221 then (q == 29552227) else (q == 29573221)))) else (if q < 29768247 then (if q < 29692471 then (q == 29661661) else (if q < 29726566 then (q == 29692471) else (q == 29726566))) else (if q < 29803685 then (q == 29768247) else (if q < 29828954 then (q == 29803685) else (q == 29828954))))) else (if q < 30093807 then (if q < 29998699 then (if q < 29845234 then (q == 29836535) else (if q < 29954928 then (q == 29845234) else (q == 29954928))) else (if q < 30073695 then (q == 29998699) else (if q < 30075698 then (q == 30073695) else (q == 30075698)))) else (if q < 30162095 then (if q < 30098778 then (q == 30093807) else (if q < 30101388 then (q == 30098778) else (q == 30101388))) else (if q < 30184911 then (q == 30162095) else (if q < 30203776 then (q == 30184911) else (q == 30203776))))))) else (if q < 30976698 then (if q < 30553616 then (if q < 30411163 then (if q < 30294345 then (if q < 30229163 then (q == 30227160) else (q == 30229163)) else (if q < 30301729 then (q == 30294345) else (if q < 30325155 then (q == 30301729) else (q == 30325155)))) else (if q < 30441973 then (if q < 30413372 then (q == 30411163) else (if q < 30424338 then (q == 30413372) else (q == 30424338))) else (if q < 30522806 then (q == 30441973) else (if q < 30527166 then (q == 30522806) else (q == 30527166))))) else (if q < 30816073 then (if q < 30680631 then (if q < 30587612 then (q == 30553616) else (if q < 30612881 then (q == 30587612) else (q == 30612881))) else (if q < 30704430 then (q == 30680631) else (if q < 30729699 then (q == 30704430) else (q == 30729699)))) else (if q < 30848923 then (if q < 30823233 then (q == 30816073) else (if q < 30841342 then (q == 30823233) else (q == 30841342))) else (if q < 30932446 then (q == 30848923) else (if q < 30951311 then (q == 30932446) else (q == 30951311)))))) else (if q < 31216164 then (if q < 31109578 then (if q < 31049264 then (if q < 31000144 then (q == 30976698) else (if q < 31041880 then (q == 31000144) else (q == 31041880))) else (if q < 31072690 then (q == 31049264) else (if q < 31088086 then (q == 31072690) else (q == 31088086)))) else (if q < 31171873 then (if q < 31140388 then (q == 31109578) else (if q < 31158698 then (q == 31140388) else (q == 31158698))) else (if q < 31174483 then (q == 31171873) else (if q < 31189508 then (q == 31174483) else (q == 31189508))))) else (if q < 31428114 then (if q < 31293151 then (if q < 31241551 then (q == 31216164) else (if q < 31284452 then (q == 31241551) else (q == 31284452))) else (if q < 31335147 then (q == 31293151) else (if q < 31402845 then (q == 31335147) else (q == 31402845)))) else (if q < 31546695 then (if q < 31446616 then (q == 31428114) else (if q < 31451965 then (q == 31446616) else (q == 31451965))) else (if q < 31735238 then (q == 31546695) else (if q < 31747679 then (q == 31735238) else (q == 31747679)))))))))) else (if q < 38038668 then (if q < 34771310 then (if q < 33183155 then (if q < 32408964 then (if q < 32075823 then (if q < 31935579 then (if q < 31857113 then (if q < 31852056 then (q == 31835621) else (q == 31852056)) else (if q < 31887923 then (q == 31857113) else (if q < 31931984 then (q == 31887923) else (q == 31931984)))) else (if q < 32040686 then (if q < 31963699 then (q == 31935579) else (if q < 31989086 then (q == 31963699) else (q == 31989086))) else (if q < 32045013 then (q == 32040686) else (if q < 32060798 then (q == 32045013) else (q == 32060798))))) else (if q < 32271150 then (if q < 32177616 then (if q < 32085449 then (q == 32075823) else (if q < 32150380 then (q == 32085449) else (q == 32150380))) else (if q < 32194151 then (q == 32177616) else (if q < 32268720 then (q == 32194151) else (q == 32268720)))) else (if q < 32338280 then (if q < 32294230 then (q == 32271150) else (if q < 32296840 then (q == 32294230) else (q == 32296840))) else (if q < 32378154 then (q == 32338280) else (if q < 32380363 then (q == 32378154) else (q == 32380363)))))) else (if q < 32783064 then (if q < 32550471 then (if q < 32489797 then (if q < 32422393 then (q == 32408964) else (if q < 32424615 then (q == 32422393) else (q == 32424615))) else (if q < 32497181 then (q == 32489797) else (if q < 32520607 then (q == 32497181) else (q == 32520607)))) else (if q < 32637425 then (if q < 32575858 then (q == 32550471) else (if q < 32606615 then (q == 32575858) else (q == 32606615))) else (if q < 32671421 then (q == 32637425) else (if q < 32696690 then (q == 32671421) else (q == 32696690))))) else (if q < 33055077 then (if q < 32925151 then (if q < 32808333 then (q == 32783064) else (if q < 32899882 then (q == 32808333) else (q == 32899882))) else (if q < 32947967 then (q == 32925151) else (if q < 33016255 then (q == 32947967) else (q == 33016255)))) else (if q < 33125689 then (if q < 33057401 then (q == 33055077) else (if q < 33088211 then (q == 33057401) else (q == 33088211))) else (if q < 33156499 then (q == 33125689) else (if q < 33171895 then (q == 33156499) else (q == 33171895))))))) else (if q < 33870310 then (if q < 33418742 then (if q < 33299973 then (if q < 33278498 then (if q < 33208542 then (q == 33183155) else (q == 33208542)) else (if q < 33281108 then (q == 33278498) else (if q < 33283538 then (q == 33281108) else (q == 33283538)))) else (if q < 33383496 then (if q < 33325360 then (q == 33299973) else (if q < 33350668 then (q == 33325360) else (q == 33350668))) else (if q < 33387932 then (q == 33383496) else (if q < 33390542 then (q == 33387932) else (q == 33390542))))) else (if q < 33681199 then (if q < 33437003 then (if q < 33418956 then (q == 33418742) else (if q < 33421352 then (q == 33418956) else (q == 33421352))) else (if q < 33492930 then (q == 33437003) else (if q < 33523740 then (q == 33492930) else (q == 33523740)))) else (if q < 33786197 then (if q < 33683809 then (q == 33681199) else (if q < 33709078 then (q == 33683809) else (q == 33709078))) else (if q < 33802612 then (q == 33786197) else (if q < 33819047 then (q == 33802612) else (q == 33819047)))))) else (if q < 34240465 then (if q < 34047508 then (if q < 33956077 then (if q < 33919430 then (q == 33870310) else (if q < 33930690 then (q == 33919430) else (q == 33930690))) else (if q < 34023775 then (q == 33956077) else (if q < 34028643 then (q == 34023775) else (q == 34028643)))) else (if q < 34138077 then (if q < 34072895 then (q == 34047508) else (if q < 34131031 then (q == 34072895) else (q == 34131031))) else (if q < 34144607 then (q == 34138077) else (if q < 34168887 then (q == 34144607) else (q == 34168887))))) else (if q < 34533732 then (if q < 34431344 then (if q < 34271275 then (q == 34240465) else (if q < 34395884 then (q == 34271275) else (q == 34395884))) else (if q < 34464172 then (q == 34431344) else (if q < 34505318 then (q == 34464172) else (q == 34505318)))) else (if q < 34604416 then (if q < 34536128 then (q == 34533732) else (if q < 34573606 then (q == 34536128) else (q == 34573606))) else (if q < 34617845 then (q == 34604416) else (if q < 34726415 then (q == 34617845) else (q == 34726415)))))))) else (if q < 36039886 then (if q < 35283663 then (if q < 35031776 then (if q < 34866659 then (if q < 34805745 then (if q < 34798585 then (q == 34771310) else (q == 34798585)) else (if q < 34831435 then (q == 34805745) else (if q < 34835849 then (q == 34831435) else (q == 34835849)))) else (if q < 34914958 then (if q < 34866873 then (q == 34866659) else (if q < 34892142 then (q == 34866873) else (q == 34892142))) else (if q < 34959210 then (q == 34914958) else (if q < 35024392 then (q == 34959210) else (q == 35024392))))) else (if q < 35154385 then (if q < 35138886 then (if q < 35055202 then (q == 35031776) else (if q < 35129116 then (q == 35055202) else (q == 35129116))) else (if q < 35141210 then (q == 35138886) else (if q < 35143419 then (q == 35141210) else (q == 35143419)))) else (if q < 35250529 then (if q < 35156995 then (q == 35154385) else (if q < 35172020 then (q == 35156995) else (q == 35172020))) else (if q < 35252853 then (q == 35250529) else (if q < 35266964 then (q == 35252853) else (q == 35266964)))))) else (if q < 35614194 then (if q < 35473950 then (if q < 35367347 then (if q < 35292351 then (q == 35283663) else (if q < 35317659 then (q == 35292351) else (q == 35317659))) else (if q < 35403994 then (q == 35367347) else (if q < 35434477 then (q == 35403994) else (q == 35434477)))) else (if q < 35546120 then (if q < 35476560 then (q == 35473950) else (if q < 35520812 then (q == 35476560) else (q == 35520812))) else (if q < 35583384 then (q == 35546120) else (if q < 35585994 then (q == 35583384) else (q == 35585994))))) else (if q < 35876651 then (if q < 35818133 then (if q < 35616804 then (q == 35614194) else (if q < 35730191 then (q == 35616804) else (q == 35730191))) else (if q < 35839625 then (q == 35818133) else (if q < 35870435 then (q == 35839625) else (q == 35870435)))) else (if q < 35904530 then (if q < 35879261 then (q == 35876651) else (if q < 35886421 then (q == 35879261) else (q == 35886421))) else (if q < 35971598 then (q == 35904530) else (if q < 36014499 then (q == 35971598) else (q == 36014499))))))) else (if q < 37052274 then (if q < 36472309 then (if q < 36276742 then (if q < 36148664 then (if q < 36132892 then (q == 36039886) else (q == 36132892)) else (if q < 36151274 then (q == 36148664) else (if q < 36253662 then (q == 36151274) else (q == 36253662)))) else (if q < 36304739 then (if q < 36279352 then (q == 36276742) else (if q < 36302129 then (q == 36279352) else (q == 36302129))) else (if q < 36362875 then (q == 36304739) else (if q < 36407127 then (q == 36362875) else (q == 36407127))))) else (if q < 36882394 then (if q < 36589127 then (if q < 36479693 then (q == 36472309) else (if q < 36503119 then (q == 36479693) else (q == 36503119))) else (if q < 36619937 then (q == 36589127) else (if q < 36765576 then (q == 36619937) else (q == 36765576)))) else (if q < 36998767 then (if q < 36898809 then (q == 36882394) else (if q < 36916311 then (q == 36898809) else (q == 36916311))) else (if q < 37001197 then (q == 36998767) else (if q < 37026887 then (q == 37001197) else (q == 37026887)))))) else (if q < 37401468 then (if q < 37227228 then (if q < 37139011 then (if q < 37108201 then (q == 37052274) else (if q < 37110410 then (q == 37108201) else (q == 37110410))) else (if q < 37154662 then (q == 37139011) else (if q < 37219844 then (q == 37154662) else (q == 37219844)))) else (if q < 37334338 then (if q < 37250654 then (q == 37227228) else (if q < 37266050 then (q == 37250654) else (q == 37266050))) else (if q < 37336662 then (q == 37334338) else (if q < 37367472 then (q == 37336662) else (q == 37367472))))) else (if q < 37750046 then (if q < 37513111 then (if q < 37419515 then (q == 37401468) else (if q < 37487803 then (q == 37419515) else (q == 37487803))) else (if q < 37596581 then (q == 37513111) else (if q < 37629929 then (q == 37596581) else (q == 37629929)))) else (if q < 37938589 then (if q < 37785124 then (q == 37750046) else (if q < 37901942 then (q == 37785124) else (q == 37901942))) else (if q < 38011155 then (q == 37938589) else (if q < 38013585 then (q == 38011155) else (q == 38013585))))))))) else (if q < 44314585 then (if q < 40346851 then (if q < 39349859 then (if q < 38500191 then (if q < 38344116 then (if q < 38120589 then (if q < 38055407 then (q == 38038668) else (q == 38055407)) else (if q < 38151399 then (q == 38120589) else (if q < 38167050 then (q == 38151399) else (q == 38167050)))) else (if q < 38413856 then (if q < 38346726 then (q == 38344116) else (if q < 38364228 then (q == 38346726) else (q == 38364228))) else (if q < 38446684 then (q == 38413856) else (if q < 38497581 then (q == 38446684) else (q == 38497581))))) else (if q < 39000120 then (if q < 38600357 then (if q < 38556118 then (q == 38500191) else (if q < 38586928 then (q == 38556118) else (q == 38586928))) else (if q < 38753822 then (q == 38600357) else (if q < 38849385 then (q == 38753822) else (q == 38849385)))) else (if q < 39233041 then (if q < 39111763 then (q == 39000120) else (if q < 39194219 then (q == 39111763) else (q == 39194219))) else (if q < 39303653 then (q == 39233041) else (if q < 39334463 then (q == 39303653) else (q == 39334463)))))) else (if q < 39861773 then (if q < 39565896 then (if q < 39459072 then (if q < 39386506 then (q == 39349859) else (if q < 39456462 then (q == 39386506) else (q == 39456462))) else (if q < 39486585 then (q == 39459072) else (if q < 39503324 then (q == 39486585) else (q == 39503324)))) else (if q < 39596920 then (if q < 39568506 then (q == 39565896) else (if q < 39596706 then (q == 39568506) else (q == 39596706))) else (if q < 39599316 then (q == 39596920) else (if q < 39859163 then (q == 39599316) else (q == 39859163))))) else (if q < 40122477 then (if q < 40012508 then (if q < 39868933 then (q == 39861773) else (if q < 39980576 then (q == 39868933) else (q == 39980576))) else (if q < 40022398 then (q == 40012508) else (if q < 40097394 then (q == 40022398) else (q == 40097394)))) else (if q < 40234120 then (if q < 40134041 then (q == 40122477) else (if q < 40206607 then (q == 40134041) else (q == 40206607))) else (if q < 40250859 then (q == 40234120) else (if q < 40316041 then (q == 40250859) else (q == 40316041))))))) else (if q < 42482703 then (if q < 41460425 then (if q < 41134865 then (if q < 40609308 then (if q < 40448037 then (q == 40346851) else (q == 40448037)) else (if q < 40881321 then (q == 40609308) else (if q < 41034786 then (q == 40881321) else (q == 41034786)))) else (if q < 41316850 then (if q < 41195572 then (q == 41134865) else (if q < 41218388 then (q == 41195572) else (q == 41218388))) else (if q < 41327822 then (q == 41316850) else (if q < 41358632 then (q == 41327822) else (q == 41358632))))) else (if q < 42207960 then (if q < 41621089 then (if q < 41470315 then (q == 41460425) else (if q < 41570394 then (q == 41470315) else (q == 41570394))) else (if q < 41979499 then (q == 41621089) else (if q < 42064385 then (q == 41979499) else (q == 42064385)))) else (if q < 42326628 then (if q < 42217850 then (q == 42207960) else (if q < 42317929 then (q == 42217850) else (q == 42317929))) else (if q < 42329238 then (q == 42326628) else (if q < 42480093 then (q == 42329238) else (q == 42480093)))))) else (if q < 43411631 then (if q < 43076773 then (if q < 42775739 then (if q < 42582782 then (q == 42482703) else (if q < 42666305 then (q == 42582782) else (q == 42666305))) else (if q < 42806549 then (q == 42775739) else (if q < 43069006 then (q == 42806549) else (q == 43069006)))) else (if q < 43230238 then (if q < 43094275 then (q == 43076773) else (if q < 43101856 then (q == 43094275) else (q == 43101856))) else (if q < 43302197 then (q == 43230238) else (if q < 43330317 then (q == 43302197) else (q == 43330317))))) else (if q < 43704898 then (if q < 43442441 then (if q < 43413840 then (q == 43411631) else (if q < 43427416 then (q == 43413840) else (q == 43427416))) else (if q < 43523274 then (q == 43442441) else (if q < 43554084 then (q == 43523274) else (q == 43554084)))) else (if q < 44174951 then (if q < 43816541 then (q == 43704898) else (if q < 44088554 then (q == 43816541) else (q == 44088554))) else (if q < 44216632 then (q == 44174951) else (if q < 44242019 then (q == 44216632) else (q == 44242019)))))))) else (if q < 48132194 then (if q < 46281576 then (if q < 45497649 then (if q < 44750114 then (if q < 44454829 then (if q < 44424019 then (q == 44314585) else (q == 44424019)) else (if q < 44549773 then (q == 44454829) else (if q < 44717286 then (q == 44549773) else (q == 44717286)))) else (if q < 45152815 then (if q < 44859548 then (q == 44750114) else (if q < 44890358 then (q == 44859548) else (q == 44890358))) else (if q < 45178084 then (q == 45152815) else (if q < 45297308 then (q == 45178084) else (q == 45297308))))) else (if q < 45871936 then (if q < 45637893 then (if q < 45536471 then (q == 45497649) else (if q < 45607083 then (q == 45536471) else (q == 45607083))) else (if q < 45689936 then (q == 45637893) else (if q < 45762502 then (q == 45689936) else (q == 45762502)))) else (if q < 46165203 then (if q < 45900350 then (q == 45871936) else (if q < 45902746 then (q == 45900350) else (q == 45902746))) else (if q < 46172363 then (q == 46165203) else (if q < 46190472 then (q == 46172363) else (q == 46190472)))))) else (if q < 47184751 then (if q < 46437471 then (if q < 46325828 then (if q < 46284006 then (q == 46281576) else (if q < 46300441 then (q == 46284006) else (q == 46300441))) else (if q < 46391010 then (q == 46325828) else (if q < 46421820 then (q == 46391010) else (q == 46421820)))) else (if q < 46650281 then (if q < 46510037 then (q == 46437471) else (if q < 46619471 then (q == 46510037) else (q == 46619471))) else (if q < 46684277 then (q == 46650281) else (if q < 46912738 then (q == 46684277) else (q == 46912738))))) else (if q < 47620280 then (if q < 47396352 then (if q < 47312829 then (q == 47184751) else (if q < 47338216 then (q == 47312829) else (q == 47338216))) else (if q < 47505786 then (q == 47396352) else (if q < 47536596 then (q == 47505786) else (q == 47536596)))) else (if q < 47799053 then (if q < 47729493 then (q == 47620280) else (if q < 47773745 then (q == 47729493) else (q == 47773745))) else (if q < 47838927 then (q == 47799053) else (if q < 47869737 then (q == 47838927) else (q == 47869737))))))) else (if q < 50601983 then (if q < 49279820 then (if q < 48586462 then (if q < 48367815 then (if q < 48157463 then (q == 48132194) else (q == 48157463)) else (if q < 48477028 then (q == 48367815) else (if q < 48521280 then (q == 48477028) else (q == 48521280)))) else (if q < 48786133 then (if q < 48617272 then (q == 48586462) else (if q < 48632668 then (q == 48617272) else (q == 48632668))) else (if q < 48879729 then (q == 48786133) else (if q < 49151742 then (q == 48879729) else (q == 49151742))))) else (if q < 49620405 then (if q < 49480161 then (if q < 49305207 then (q == 49279820) else (if q < 49380203 then (q == 49305207) else (q == 49380203))) else (if q < 49533668 then (q == 49480161) else (if q < 49589595 then (q == 49533668) else (q == 49589595)))) else (if q < 50419983 then (if q < 49882862 then (q == 49620405) else (if q < 50266518 then (q == 49882862) else (q == 50266518))) else (if q < 50492549 then (q == 50419983) else (if q < 50599659 then (q == 50492549) else (q == 50599659)))))) else (if q < 53362715 then (if q < 52350327 then (if q < 50895250 then (if q < 50632793 then (q == 50601983) else (if q < 50753124 then (q == 50632793) else (q == 50753124))) else (if q < 51347194 then (q == 50895250) else (if q < 51500659 then (q == 51347194) else (q == 51500659)))) else (if q < 52568974 then (if q < 52459540 then (q == 52350327) else (if q < 52503792 then (q == 52459540) else (q == 52503792))) else (if q < 52599784 then (q == 52568974) else (if q < 52862241 then (q == 52599784) else (q == 52862241))))) else (if q < 58762970 then (if q < 55329706 then (if q < 53516180 then (q == 53362715) else (if q < 54460893 then (q == 53516180) else (q == 54460893))) else (if q < 55483171 then (q == 55329706) else (if q < 55583250 then (q == 55483171) else (q == 55583250)))) else (if q < 59165671 then (if q < 58872404 then (q == 58762970) else (if q < 58903214 then (q == 58872404) else (q == 58903214))) else (if q < 61633136 then (q == 59165671) else (if q < 61786601 then (q == 61633136) else (q == 61786601)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 249910431 22424436 hit4) (upCost.drop 0) 4 57412814 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 13) 2 61786601 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 13) 1 42254648 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 12) 2 61786601 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 61786601 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 61786601 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 12) 1 42554167 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 11) 2 61786601 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 61786601 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 61786601 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 11) 1 43045620 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 10) 2 61786601 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 61786601 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 61786601 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 10) 1 43590956 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 9) 2 61786601 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 61786601 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 61786601 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 9) 1 43785362 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 8) 2 61786601 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 61786601 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 61786601 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 8) 1 44858613 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 7) 2 61786601 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 61786601 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 61786601 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 7) 1 45094549 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 6) 2 61786601 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 2 61786601 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 2 61786601 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 6) 1 45588926 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 5) 2 61786601 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 6) 2 61786601 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 6) 2 61786601 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 5) 1 45847679 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 4) 2 61786601 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 5) 2 61786601 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 5) 2 61786601 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 4) 1 47572180 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 3) 2 61786601 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 4) 2 61786601 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 4) 2 61786601 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 3) 1 49617405 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 2) 2 61786601 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 3) 2 61786601 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 3) 2 61786601 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 2) 1 50376840 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 1) 2 61786601 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 2) 2 61786601 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 2) 2 61786601 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 1) 1 50771926 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 2 61786601 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 1) 2 61786601 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 1) 2 61786601 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 249910431 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 249910431 79837250 2 4 22424436 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([11014675,11409761] : List ℕ).toFinset downCost.toFinset 2 11409761 22424436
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1.H3 := SparseExchangePoints.answer
