import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 248595793+98425690 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 29957202 then (if q < 24875277 then (if q < 22789105 then (if q < 22054116 then (if q < 21589892 then (if q < 21341188 then (if q < 21275585 then (if q < 21257708 then (if q < 21255098 then (q == 21232486) else (q == 21255098)) else (if q < 21272900 then (q == 21257708) else (q == 21272900))) else (if q < 21276445 then (if q < 21275802 then (q == 21275585) else (q == 21275802)) else (if q < 21334997 then (q == 21276445) else (q == 21334997)))) else (if q < 21393263 then (if q < 21371967 then (if q < 21344129 then (q == 21341188) else (q == 21344129)) else (if q < 21385726 then (q == 21371967) else (q == 21385726))) else (if q < 21445608 then (if q < 21442998 then (q == 21393263) else (q == 21442998)) else (if q < 21465027 then (q == 21445608) else (if q < 21514928 then (q == 21465027) else (q == 21514928)))))) else (if q < 21776139 then (if q < 21708429 then (if q < 21606041 then (if q < 21597429 then (q == 21589892) else (q == 21597429)) else (if q < 21686781 then (q == 21606041) else (q == 21686781))) else (if q < 21727270 then (if q < 21709072 then (q == 21708429) else (q == 21709072)) else (if q < 21729880 then (q == 21727270) else (q == 21729880)))) else (if q < 22004600 then (if q < 21825890 then (if q < 21779080 then (q == 21776139) else (q == 21779080)) else (if q < 21887782 then (q == 21825890) else (q == 21887782))) else (if q < 22023120 then (if q < 22022542 then (q == 22004600) else (q == 22022542)) else (if q < 22023337 then (q == 22023120) else (if q < 22025947 then (q == 22023337) else (q == 22025947))))))) else (if q < 22458071 then (if q < 22260841 then (if q < 22193143 then (if q < 22122310 then (if q < 22119502 then (q == 22054116) else (q == 22119502)) else (if q < 22144023 then (q == 22122310) else (q == 22144023))) else (if q < 22221312 then (if q < 22194632 then (q == 22193143) else (q == 22194632)) else (if q < 22244874 then (q == 22221312) else (q == 22244874)))) else (if q < 22288190 then (if q < 22279578 then (if q < 22272041 then (q == 22260841) else (q == 22272041)) else (if q < 22287973 then (q == 22279578) else (q == 22287973))) else (if q < 22414972 then (if q < 22353576 then (q == 22288190) else (q == 22353576)) else (if q < 22455386 then (q == 22414972) else (if q < 22455964 then (q == 22455386) else (q == 22455964)))))) else (if q < 22612719 then (if q < 22526615 then (if q < 22477415 then (if q < 22458574 then (q == 22458071) else (q == 22458574)) else (if q < 22523674 then (q == 22477415) else (q == 22523674))) else (if q < 22605182 then (if q < 22554453 then (q == 22526615) else (q == 22554453)) else (if q < 22609817 then (q == 22605182) else (q == 22609817)))) else (if q < 22720817 then (if q < 22690008 then (if q < 22680403 then (q == 22612719) else (q == 22680403)) else (if q < 22697414 then (q == 22690008) else (q == 22697414))) else (if q < 22772378 then (if q < 22724362 then (q == 22720817) else (q == 22724362)) else (if q < 22779915 then (q == 22772378) else (if q < 22788527 then (q == 22779915) else (q == 22788527)))))))) else (if q < 23727495 then (if q < 23301988 then (if q < 23035508 then (if q < 22869845 then (if q < 22807047 then (if q < 22801651 then (q == 22789105) else (q == 22801651)) else (if q < 22841180 then (q == 22807047) else (q == 22841180))) else (if q < 22891558 then (if q < 22890915 then (q == 22869845) else (q == 22890915)) else (if q < 23008376 then (q == 22891558) else (q == 23008376)))) else (if q < 23132088 then (if q < 23045346 then (if q < 23035725 then (q == 23035508) else (q == 23035725)) else (if q < 23122635 then (q == 23045346) else (q == 23122635))) else (if q < 23205606 then (if q < 23134698 then (q == 23132088) else (q == 23134698)) else (if q < 23239891 then (q == 23205606) else (if q < 23291966 then (q == 23239891) else (q == 23291966)))))) else (if q < 23471254 then (if q < 23427360 then (if q < 23356709 then (if q < 23352717 then (q == 23301988) else (q == 23352717)) else (if q < 23360254 then (q == 23356709) else (q == 23360254))) else (if q < 23468352 then (if q < 23427938 then (q == 23427360) else (q == 23427938)) else (if q < 23470459 then (q == 23468352) else (q == 23470459)))) else (if q < 23625107 then (if q < 23536062 then (if q < 23489196 then (q == 23471254) else (q == 23489196)) else (if q < 23622497 then (q == 23536062) else (q == 23622497))) else (if q < 23641060 then (if q < 23638450 then (q == 23625107) else (q == 23638450)) else (if q < 23692791 then (q == 23641060) else (if q < 23702396 then (q == 23692791) else (q == 23702396))))))) else (if q < 24254964 then (if q < 23971591 then (if q < 23862889 then (if q < 23792881 then (if q < 23792303 then (q == 23727495) else (q == 23792303)) else (if q < 23801493 then (q == 23792881) else (q == 23801493))) else (if q < 23903303 then (if q < 23882233 then (q == 23862889) else (q == 23882233)) else (if q < 23921823 then (q == 23903303) else (q == 23921823)))) else (if q < 24135023 then (if q < 24055124 then (if q < 23989533 then (q == 23971591) else (q == 23989533)) else (if q < 24057734 then (q == 24055124) else (q == 24057734))) else (if q < 24211865 then (if q < 24137925 then (q == 24135023) else (q == 24137925)) else (if q < 24217994 then (q == 24211865) else (if q < 24227832 then (q == 24217994) else (q == 24227832)))))) else (if q < 24483642 then (if q < 24371999 then (if q < 24305121 then (if q < 24255181 then (q == 24254964) else (q == 24255181)) else (if q < 24355850 then (q == 24305121) else (q == 24355850))) else (if q < 24422377 then (if q < 24372642 then (q == 24371999) else (q == 24372642)) else (if q < 24440326 then (q == 24422377) else (if q < 24475030 then (q == 24440326) else (q == 24475030))))) else (if q < 24687808 then (if q < 24610424 then (if q < 24539195 then (q == 24483642) else (q == 24539195)) else (if q < 24650838 then (q == 24610424) else (q == 24650838))) else (if q < 24804626 then (if q < 24739883 then (q == 24687808) else (q == 24739883)) else (if q < 24805269 then (q == 24804626) else (if q < 24808171 then (q == 24805269) else (q == 24808171))))))))) else (if q < 27260265 then (if q < 25897848 then (if q < 25326641 then (if q < 25070414 then (if q < 24975367 then (if q < 24894014 then (if q < 24885460 then (q == 24875277) else (q == 24885460)) else (if q < 24937113 then (q == 24894014) else (q == 24937113))) else (if q < 25002499 then (if q < 24983979 then (q == 24975367) else (q == 24983979)) else (if q < 25002716 then (q == 25002499) else (q == 25002716)))) else (if q < 25237610 then (if q < 25119534 then (if q < 25104309 then (q == 25070414) else (q == 25104309)) else (if q < 25150313 then (q == 25119534) else (q == 25150313))) else (if q < 25258957 then (if q < 25240220 then (q == 25237610) else (q == 25240220)) else (if q < 25317509 then (q == 25258957) else (if q < 25323700 then (q == 25317509) else (q == 25323700)))))) else (if q < 25573005 then (if q < 25435343 then (if q < 25375775 then (if q < 25368238 then (q == 25326641) else (q == 25368238)) else (if q < 25394351 then (q == 25375775) else (q == 25394351))) else (if q < 25487418 then (if q < 25437450 then (q == 25435343) else (q == 25437450)) else (if q < 25552161 then (q == 25487418) else (q == 25552161)))) else (if q < 25684648 then (if q < 25659782 then (if q < 25622812 then (q == 25573005) else (q == 25622812)) else (if q < 25669387 then (q == 25659782) else (q == 25669387))) else (if q < 25817949 then (if q < 25817050 then (q == 25684648) else (q == 25817050)) else (if q < 25820559 then (q == 25817949) else (if q < 25870294 then (q == 25820559) else (q == 25870294))))))) else (if q < 26585393 then (if q < 26336088 then (if q < 26005849 then (if q < 25987755 then (if q < 25987112 then (q == 25897848) else (q == 25987112)) else (if q < 26005632 then (q == 25987755) else (q == 26005632))) else (if q < 26102014 then (if q < 26008459 then (q == 26005849) else (q == 26008459)) else (if q < 26184985 then (q == 26102014) else (q == 26184985)))) else (if q < 26450633 then (if q < 26341931 then (if q < 26338990 then (q == 26336088) else (q == 26338990)) else (if q < 26407317 then (q == 26341931) else (q == 26407317))) else (if q < 26509127 then (if q < 26506186 then (q == 26450633) else (q == 26506186)) else (if q < 26566552 then (q == 26509127) else (if q < 26567451 then (q == 26566552) else (q == 26567451)))))) else (if q < 26977823 then (if q < 26755994 then (if q < 26706874 then (if q < 26617829 then (q == 26585393) else (q == 26617829)) else (if q < 26734647 then (q == 26706874) else (q == 26734647))) else (if q < 26784163 then (if q < 26771617 then (q == 26755994) else (q == 26771617)) else (if q < 26823692 then (q == 26784163) else (if q < 26842268 then (q == 26823692) else (q == 26842268))))) else (if q < 27020922 then (if q < 27018020 then (if q < 26999536 then (q == 26977823) else (q == 26999536)) else (if q < 27018237 then (q == 27018020) else (q == 27018237))) else (if q < 27089466 then (if q < 27086525 then (q == 27020922) else (q == 27086525)) else (if q < 27117304 then (q == 27089466) else (if q < 27188118 then (q == 27117304) else (q == 27188118)))))))) else (if q < 28531540 then (if q < 27864839 then (if q < 27453766 then (if q < 27335229 then (if q < 27284500 then (if q < 27264967 then (q == 27260265) else (q == 27264967)) else (if q < 27314087 then (q == 27284500) else (q == 27314087))) else (if q < 27351378 then (if q < 27342766 then (q == 27335229) else (q == 27342766)) else (if q < 27410450 then (q == 27351378) else (q == 27410450)))) else (if q < 27571227 then (if q < 27518574 then (if q < 27454409 then (q == 27453766) else (q == 27454409)) else (if q < 27519152 then (q == 27518574) else (q == 27519152))) else (if q < 27749038 then (if q < 27589803 then (q == 27571227) else (q == 27589803)) else (if q < 27768457 then (q == 27749038) else (if q < 27784005 then (q == 27768457) else (q == 27784005)))))) else (if q < 28200506 then (if q < 27990211 then (if q < 27900859 then (if q < 27893322 then (q == 27864839) else (q == 27893322)) else (if q < 27954103 then (q == 27900859) else (q == 27954103))) else (if q < 28033310 then (if q < 28012502 then (q == 27990211) else (q == 28012502)) else (if q < 28098913 then (q == 28033310) else (q == 28098913)))) else (if q < 28422838 then (if q < 28203911 then (if q < 28201301 then (q == 28200506) else (q == 28201301)) else (if q < 28355154 then (q == 28203911) else (q == 28355154))) else (if q < 28447453 then (if q < 28425740 then (q == 28422838) else (q == 28425740)) else (if q < 28466154 then (q == 28447453) else (if q < 28496573 then (q == 28466154) else (q == 28496573))))))) else (if q < 29173275 then (if q < 28790683 then (if q < 28592936 then (if q < 28534442 then (if q < 28533543 then (q == 28531540) else (q == 28533543)) else (if q < 28552384 then (q == 28534442) else (q == 28552384))) else (if q < 28762004 then (if q < 28701638 then (q == 28592936) else (q == 28701638)) else (if q < 28780845 then (q == 28762004) else (q == 28780845)))) else (if q < 28985011 then (if q < 28913247 then (if q < 28867972 then (q == 28790683) else (q == 28867972)) else (if q < 28966491 then (q == 28913247) else (q == 28966491))) else (if q < 29075808 then (if q < 28985228 then (q == 28985011) else (q == 28985228)) else (if q < 29083345 then (q == 29075808) else (if q < 29102046 then (q == 29083345) else (q == 29102046)))))) else (if q < 29546830 then (if q < 29348776 then (if q < 29213689 then (if q < 29194988 then (q == 29173275) else (q == 29194988)) else (if q < 29281078 then (q == 29213689) else (q == 29281078))) else (if q < 29538218 then (if q < 29438128 then (q == 29348776) else (q == 29438128)) else (if q < 29543321 then (q == 29538218) else (if q < 29545931 then (q == 29543321) else (q == 29545931))))) else (if q < 29716029 then (if q < 29667160 then (if q < 29605324 then (q == 29546830) else (q == 29605324)) else (if q < 29714026 then (q == 29667160) else (q == 29714026))) else (if q < 29803071 then (if q < 29800461 then (q == 29716029) else (q == 29800461)) else (if q < 29880360 then (q == 29803071) else (if q < 29944490 then (q == 29880360) else (q == 29944490)))))))))) else (if q < 37653916 then (if q < 33529342 then (if q < 31738773 then (if q < 30747836 then (if q < 30389829 then (if q < 30167497 then (if q < 30095733 then (if q < 30000301 then (q == 29957202) else (q == 30000301)) else (if q < 30096311 then (q == 30095733) else (q == 30096311))) else (if q < 30293466 then (if q < 30185663 then (q == 30167497) else (q == 30185663)) else (if q < 30361164 then (q == 30293466) else (q == 30361164)))) else (if q < 30549963 then (if q < 30463564 then (if q < 30433145 then (q == 30389829) else (q == 30433145)) else (if q < 30531262 then (q == 30463564) else (q == 30531262))) else (if q < 30725807 then (if q < 30550606 then (q == 30549963) else (q == 30550606)) else (if q < 30728417 then (q == 30725807) else (if q < 30728995 then (q == 30728417) else (q == 30728995)))))) else (if q < 31296599 then (if q < 31071978 then (if q < 30991238 then (if q < 30880238 then (q == 30747836) else (q == 30880238)) else (if q < 31069037 then (q == 30991238) else (q == 31069037))) else (if q < 31180680 then (if q < 31108699 then (q == 31071978) else (q == 31108699)) else (if q < 31278797 then (q == 31180680) else (q == 31278797)))) else (if q < 31543650 then (if q < 31405119 then (if q < 31297498 then (q == 31296599) else (q == 31297498)) else (if q < 31475952 then (q == 31405119) else (q == 31475952))) else (if q < 31572315 then (if q < 31562387 then (q == 31543650) else (q == 31562387)) else (if q < 31627130 then (q == 31572315) else (if q < 31629740 then (q == 31627130) else (q == 31629740))))))) else (if q < 32639518 then (if q < 32152654 then (if q < 31911481 then (if q < 31750969 then (if q < 31741383 then (q == 31738773) else (q == 31741383)) else (if q < 31847351 then (q == 31750969) else (q == 31847351))) else (if q < 32062724 then (if q < 31995014 then (q == 31911481) else (q == 31995014)) else (if q < 32081425 then (q == 32062724) else (q == 32081425)))) else (if q < 32328155 then (if q < 32291185 then (if q < 32173724 then (q == 32152654) else (q == 32173724)) else (if q < 32311889 then (q == 32291185) else (q == 32311889))) else (if q < 32405444 then (if q < 32377275 then (q == 32328155) else (q == 32377275)) else (if q < 32479085 then (q == 32405444) else (if q < 32516954 then (q == 32479085) else (q == 32516954)))))) else (if q < 33059424 then (if q < 32812226 then (if q < 32763357 then (if q < 32744516 then (q == 32639518) else (q == 32744516)) else (if q < 32809616 then (q == 32763357) else (q == 32809616))) else (if q < 32923869 then (if q < 32921259 then (q == 32812226) else (q == 32921259)) else (if q < 33010304 then (q == 32923869) else (q == 33010304)))) else (if q < 33177500 then (if q < 33075690 then (if q < 33075047 then (q == 33059424) else (q == 33075047)) else (if q < 33155787 then (q == 33075690) else (q == 33155787))) else (if q < 33264489 then (if q < 33263590 then (q == 33177500) else (q == 33263590)) else (if q < 33492051 then (q == 33264489) else (if q < 33510641 then (q == 33492051) else (q == 33510641)))))))) else (if q < 35288658 then (if q < 34278880 then (if q < 33825192 then (if q < 33646196 then (if q < 33587930 then (if q < 33559761 then (q == 33529342) else (q == 33559761)) else (if q < 33638659 then (q == 33587930) else (q == 33638659))) else (if q < 33822004 then (if q < 33757839 then (q == 33646196) else (q == 33757839)) else (if q < 33822582 then (q == 33822004) else (q == 33822582)))) else (if q < 34168175 then (if q < 34078823 then (if q < 33927002 then (q == 33825192) else (q == 33927002)) else (if q < 34087435 then (q == 34078823) else (q == 34087435))) else (if q < 34258176 then (if q < 34257533 then (q == 34168175) else (q == 34257533)) else (if q < 34275978 then (q == 34258176) else (if q < 34276877 then (q == 34275978) else (q == 34276877)))))) else (if q < 34834970 then (if q < 34658584 then (if q < 34507341 then (if q < 34446076 then (q == 34278880) else (q == 34446076)) else (if q < 34606509 then (q == 34507341) else (q == 34606509))) else (if q < 34711507 then (if q < 34674537 then (q == 34658584) else (q == 34674537)) else (if q < 34730348 then (q == 34711507) else (q == 34730348)))) else (if q < 35091211 then (if q < 35007678 then (if q < 35005068 then (q == 34834970) else (q == 35005068)) else (if q < 35026415 then (q == 35007678) else (q == 35026415))) else (if q < 35261309 then (if q < 35094113 then (q == 35091211) else (q == 35094113)) else (if q < 35269921 then (q == 35261309) else (if q < 35288441 then (q == 35269921) else (q == 35288441))))))) else (if q < 36471430 then (if q < 35893993 then (if q < 35721285 then (if q < 35458464 then (if q < 35291268 then (q == 35288658) else (q == 35291268)) else (if q < 35459042 then (q == 35458464) else (q == 35459042))) else (if q < 35788995 then (if q < 35723895 then (q == 35721285) else (q == 35723895)) else (if q < 35841648 then (q == 35788995) else (q == 35841648)))) else (if q < 36106501 then (if q < 36038803 then (if q < 36017456 then (q == 35893993) else (q == 36017456)) else (if q < 36054426 then (q == 36038803) else (q == 36054426))) else (if q < 36273697 then (if q < 36135166 then (q == 36106501) else (q == 36135166)) else (if q < 36359787 then (q == 36273697) else (if q < 36470927 then (q == 36359787) else (q == 36470927)))))) else (if q < 36906381 then (if q < 36693259 then (if q < 36625575 then (if q < 36474332 then (q == 36471430) else (q == 36474332)) else (if q < 36641528 then (q == 36625575) else (q == 36641528))) else (if q < 36801961 then (if q < 36736575 then (q == 36693259) else (q == 36736575)) else (if q < 36854036 then (q == 36801961) else (if q < 36903771 then (q == 36854036) else (q == 36903771))))) else (if q < 37372467 then (if q < 37058202 then (if q < 37041936 then (q == 36906381) else (q == 37041936)) else (if q < 37236912 then (q == 37058202) else (q == 37236912))) else (if q < 37484110 then (if q < 37375077 then (q == 37372467) else (q == 37375077)) else (if q < 37486720 then (q == 37484110) else (if q < 37542273 then (q == 37486720) else (q == 37542273))))))))) else (if q < 44858669 then (if q < 40836548 then (if q < 38990190 then (if q < 38150781 then (if q < 37875745 then (if q < 37805094 then (if q < 37740351 then (q == 37653916) else (q == 37740351)) else (if q < 37807704 then (q == 37805094) else (q == 37807704))) else (if q < 38073492 then (if q < 37984447 then (q == 37875745) else (q == 37984447)) else (if q < 38122612 then (q == 38073492) else (q == 38122612)))) else (if q < 38555239 then (if q < 38384855 then (if q < 38240688 then (q == 38150781) else (q == 38240688)) else (if q < 38489853 then (q == 38384855) else (q == 38489853))) else (if q < 38820384 then (if q < 38817482 then (q == 38555239) else (q == 38817482)) else (if q < 38821027 then (q == 38820384) else (if q < 38987580 then (q == 38821027) else (q == 38987580)))))) else (if q < 39832772 then (if q < 39567919 then (if q < 39237388 then (if q < 39008927 then (q == 38990190) else (q == 39008927)) else (if q < 39567020 then (q == 39237388) else (q == 39567020))) else (if q < 39737725 then (if q < 39570529 then (q == 39567919) else (q == 39570529)) else (if q < 39824160 then (q == 39737725) else (q == 39824160)))) else (if q < 40456844 then (if q < 40021315 then (if q < 39999968 then (q == 39832772) else (q == 39999968)) else (if q < 40351846 then (q == 40021315) else (q == 40351846))) else (if q < 40580307 then (if q < 40579408 then (q == 40456844) else (q == 40579408)) else (if q < 40749506 then (q == 40580307) else (if q < 40784473 then (q == 40749506) else (q == 40784473))))))) else (if q < 42663217 then (if q < 41799763 then (if q < 41466622 then (if q < 41033778 then (if q < 41014937 then (q == 40836548) else (q == 41014937)) else (if q < 41204379 then (q == 41033778) else (q == 41204379))) else (if q < 41761894 then (if q < 41469232 then (q == 41466622) else (q == 41469232)) else (if q < 41762472 then (q == 41761894) else (q == 41762472)))) else (if q < 42197423 then (if q < 42027325 then (if q < 41966959 then (q == 41799763) else (q == 41966959)) else (if q < 42105124 then (q == 42027325) else (q == 42105124))) else (if q < 42438596 then (if q < 42216767 then (q == 42197423) else (q == 42216767)) else (if q < 42546399 then (q == 42438596) else (if q < 42547298 then (q == 42546399) else (q == 42547298)))))) else (if q < 43845703 then (if q < 43209811 then (if q < 42803539 then (if q < 42774860 then (q == 42663217) else (q == 42774860)) else (if q < 42944958 then (q == 42803539) else (q == 42944958))) else (if q < 43550431 then (if q < 43361632 then (q == 43209811) else (q == 43361632)) else (if q < 43553041 then (q == 43550431) else (if q < 43728885 then (q == 43553041) else (q == 43728885))))) else (if q < 44300576 then (if q < 43994316 then (if q < 43957346 then (q == 43845703) else (q == 43957346)) else (if q < 44111134 then (q == 43994316) else (q == 44111134))) else (if q < 44562819 then (if q < 44544118 then (q == 44300576) else (q == 44544118)) else (if q < 44630208 then (q == 44562819) else (if q < 44741851 then (q == 44630208) else (q == 44741851)))))))) else (if q < 49739653 then (if q < 47087903 then (if q < 46041155 then (if q < 45642596 then (if q < 45293620 then (if q < 45176802 then (q == 44858669) else (q == 45176802)) else (if q < 45312357 then (q == 45293620) else (q == 45312357))) else (if q < 45812694 then (if q < 45744984 then (q == 45642596) else (q == 45744984)) else (if q < 45924337 then (q == 45812694) else (q == 45924337)))) else (if q < 46757372 then (if q < 46324745 then (if q < 46078125 then (q == 46041155) else (q == 46078125)) else (if q < 46529810 then (q == 46324745) else (q == 46529810))) else (if q < 46825082 then (if q < 46760274 then (q == 46757372) else (q == 46760274)) else (if q < 46825660 then (q == 46825082) else (if q < 46927470 then (q == 46825660) else (q == 46927470)))))) else (if q < 48270389 then (if q < 47772662 then (if q < 47260611 then (if q < 47090513 then (q == 47087903) else (q == 47090513)) else (if q < 47507809 then (q == 47260611) else (q == 47507809))) else (if q < 47939858 then (if q < 47838048 then (q == 47772662) else (q == 47838048)) else (if q < 48008146 then (q == 47939858) else (q == 48008146)))) else (if q < 48520197 then (if q < 48291736 then (if q < 48272999 then (q == 48270389) else (q == 48272999)) else (if q < 48408554 then (q == 48291736) else (q == 48408554))) else (if q < 48841181 then (if q < 48724363 then (q == 48520197) else (q == 48724363)) else (if q < 49020534 then (q == 48841181) else (if q < 49106969 then (q == 49020534) else (q == 49106969))))))) else (if q < 53003046 then (if q < 51387933 then (if q < 50375545 then (if q < 49906849 then (if q < 49856471 then (q == 49739653) else (q == 49856471)) else (if q < 50023667 then (q == 49906849) else (q == 50023667))) else (if q < 50604006 then (if q < 50487188 then (q == 50375545) else (q == 50487188)) else (if q < 50808172 then (q == 50604006) else (q == 50808172)))) else (if q < 51990658 then (if q < 51820560 then (if q < 51490321 then (q == 51387933) else (q == 51490321)) else (if q < 51823462 then (q == 51820560) else (q == 51823462))) else (if q < 52570997 then (if q < 52502709 then (q == 51990658) else (q == 52502709)) else (if q < 52833240 then (q == 52570997) else (if q < 52835850 then (q == 52833240) else (q == 52835850)))))) else (if q < 58123990 then (if q < 55027793 then (if q < 54469700 then (if q < 53583385 then (q == 53003046) else (q == 53583385)) else (if q < 54586518 then (q == 54469700) else (q == 54586518))) else (if q < 56553509 then (if q < 56210279 then (q == 55027793) else (q == 56210279)) else (if q < 57111602 then (q == 56553509) else (if q < 57565897 then (q == 57111602) else (q == 57565897))))) else (if q < 60773130 then (if q < 59306476 then (if q < 58294088 then (q == 58123990) else (q == 58294088)) else (if q < 60090981 then (q == 59306476) else (q == 60090981))) else (if q < 62856939 then (if q < 61273467 then (q == 60773130) else (q == 61273467)) else (if q < 63869327 then (q == 62856939) else (if q < 65836318 then (q == 63869327) else (q == 65836318)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 248595793 21207529 hit5) (upCost.drop 0) 5 77218161 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 14) 2 65836318 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 14) 1 46304365 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 13) 2 65836318 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 65836318 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 65836318 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 13) 1 46603884 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 12) 2 65836318 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 65836318 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 65836318 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 12) 1 47095337 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 11) 2 65836318 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 65836318 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 65836318 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 11) 1 47640673 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 10) 2 65836318 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 65836318 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 65836318 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 10) 1 47835079 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 9) 2 65836318 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 65836318 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 65836318 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 9) 1 48908330 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 8) 2 65836318 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 65836318 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 65836318 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 8) 1 49144266 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 7) 2 65836318 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 65836318 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 65836318 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 7) 1 49638643 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 6) 2 65836318 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 65836318 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 65836318 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 6) 1 49897396 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 5) 2 65836318 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 65836318 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 65836318 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 5) 1 51621897 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 4) 2 65836318 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 65836318 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 65836318 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 4) 1 53667122 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 3) 2 65836318 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 2 65836318 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 2 65836318 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 3) 1 54426557 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 2) 2 65836318 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 2 65836318 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 2 65836318 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 2) 1 54821643 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 1) 2 65836318 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 2) 2 65836318 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 2) 2 65836318 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 1) 1 55643464 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 2 65836318 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 1) 2 65836318 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 1) 2 65836318 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 248595793 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 248595793 98425690 2 5 21207529 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([10192854,11014675] : List ℕ).toFinset downCost.toFinset 2 11014675 21207529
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := SparseExchangePoints.answer
