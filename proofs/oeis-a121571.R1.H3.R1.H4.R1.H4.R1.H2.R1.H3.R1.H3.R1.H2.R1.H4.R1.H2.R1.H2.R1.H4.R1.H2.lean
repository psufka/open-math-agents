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
private theorem qBound : ∀ q ∈ queries, q ≤ 244996695+102024788 := by decide +kernel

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
private def hit3 (q : ℕ) : Bool := (if q < 36693371 then (if q < 26040229 then (if q < 21417335 then (if q < 19281873 then (if q < 18245060 then (if q < 17720004 then (if q < 17444968 then (if q < 17369400 then (if q < 17348980 then (q == 17340547) else (if q < 17355236 then (q == 17348980) else (q == 17355236))) else (if q < 17411280 then (if q < 17400154 then (q == 17369400) else (q == 17400154)) else (if q < 17434823 then (q == 17411280) else (q == 17434823)))) else (if q < 17510645 then (if q < 17486244 then (q == 17444968) else (if q < 17504955 then (q == 17486244) else (q == 17504955))) else (if q < 17622288 then (if q < 17611302 then (q == 17510645) else (q == 17611302)) else (if q < 17623622 then (q == 17622288) else (q == 17623622))))) else (if q < 17867667 then (if q < 17781607 then (if q < 17748487 then (q == 17720004) else (if q < 17769808 then (q == 17748487) else (q == 17769808))) else (if q < 17862965 then (if q < 17790187 then (q == 17781607) else (q == 17790187)) else (if q < 17865575 then (q == 17862965) else (q == 17865575)))) else (if q < 18117664 then (if q < 18088082 then (if q < 17947566 then (q == 17867667) else (q == 17947566)) else (if q < 18090984 then (q == 18088082) else (q == 18090984))) else (if q < 18168393 then (if q < 18126900 then (q == 18117664) else (q == 18126900)) else (if q < 18216558 then (q == 18168393) else (q == 18216558)))))) else (if q < 18617309 then (if q < 18496022 then (if q < 18281548 then (if q < 18258180 then (q == 18245060) else (if q < 18278097 then (q == 18258180) else (q == 18278097))) else (if q < 18401936 then (if q < 18358837 then (q == 18281548) else (q == 18358837)) else (if q < 18423668 then (q == 18401936) else (q == 18423668)))) else (if q < 18523611 then (if q < 18517343 then (if q < 18498632 then (q == 18496022) else (q == 18498632)) else (if q < 18523033 then (q == 18517343) else (q == 18523033))) else (if q < 18537722 then (if q < 18534338 then (q == 18523611) else (q == 18534338)) else (if q < 18593766 then (q == 18537722) else (q == 18593766))))) else (if q < 18952872 then (if q < 18796897 then (if q < 18636010 then (q == 18617309) else (if q < 18668730 then (q == 18636010) else (q == 18668730))) else (if q < 18839641 then (if q < 18803153 then (q == 18796897) else (q == 18803153)) else (if q < 18930973 then (q == 18839641) else (q == 18930973)))) else (if q < 19103372 then (if q < 19028440 then (if q < 18964093 then (q == 18952872) else (q == 18964093)) else (if q < 19050153 then (q == 19028440) else (q == 19050153))) else (if q < 19180781 then (if q < 19130052 then (q == 19103372) else (q == 19130052)) else (if q < 19270568 then (q == 19180781) else (q == 19270568))))))) else (if q < 20464359 then (if q < 19818175 then (if q < 19606154 then (if q < 19310882 then (if q < 19307538 then (q == 19281873) else (if q < 19309983 then (q == 19307538) else (q == 19309983))) else (if q < 19511312 then (if q < 19460583 then (q == 19310882) else (q == 19460583)) else (if q < 19535999 then (q == 19511312) else (q == 19535999)))) else (if q < 19716824 then (if q < 19681118 then (if q < 19678508 then (q == 19606154) else (q == 19678508)) else (if q < 19706097 then (q == 19681118) else (q == 19706097))) else (if q < 19767553 then (if q < 19736799 then (q == 19716824) else (q == 19736799)) else (if q < 19806754 then (q == 19767553) else (q == 19806754))))) else (if q < 20022127 then (if q < 19951476 then (if q < 19914557 then (q == 19818175) else (if q < 19943939 then (q == 19914557) else (q == 19943939))) else (if q < 19985639 then (if q < 19965260 then (q == 19951476) else (q == 19965260)) else (if q < 19989687 then (q == 19985639) else (q == 19989687)))) else (if q < 20057518 then (if q < 20040828 then (if q < 20031375 then (q == 20022127) else (q == 20031375)) else (if q < 20055073 then (q == 20040828) else (q == 20055073))) else (if q < 20297163 then (if q < 20294892 then (q == 20057518) else (q == 20294892)) else (if q < 20390659 then (q == 20297163) else (q == 20390659)))))) else (if q < 21072808 then (if q < 20718485 then (if q < 20492469 then (if q < 20484334 then (q == 20464359) else (if q < 20490024 then (q == 20484334) else (q == 20490024))) else (if q < 20515088 then (if q < 20494299 then (q == 20492469) else (q == 20494299)) else (if q < 20603001 then (q == 20515088) else (q == 20603001)))) else (if q < 20963864 then (if q < 20737222 then (if q < 20729790 then (q == 20718485) else (q == 20729790)) else (if q < 20830563 then (q == 20737222) else (q == 20830563))) else (if q < 21042427 then (if q < 21000661 then (q == 20963864) else (q == 21000661)) else (if q < 21070363 then (q == 21042427) else (q == 21070363))))) else (if q < 21222993 then (if q < 21133962 then (if q < 21097043 then (q == 21072808) else (if q < 21126425 then (q == 21097043) else (q == 21126425))) else (if q < 21161094 then (if q < 21147772 then (q == 21133962) else (q == 21147772)) else (if q < 21213861 then (q == 21161094) else (q == 21213861)))) else (if q < 21264590 then (if q < 21240004 then (if q < 21237559 then (q == 21222993) else (q == 21237559)) else (if q < 21241834 then (q == 21240004) else (q == 21241834))) else (if q < 21337748 then (if q < 21331492 then (q == 21264590) else (q == 21331492)) else (if q < 21393792 then (q == 21337748) else (q == 21393792)))))))) else (if q < 23612787 then (if q < 22685476 then (if q < 22164870 then (if q < 21932251 then (if q < 21505435 then (if q < 21477378 then (q == 21417335) else (if q < 21502990 then (q == 21477378) else (q == 21502990))) else (if q < 21705865 then (if q < 21573145 then (q == 21505435) else (q == 21573145)) else (if q < 21912276 then (q == 21705865) else (q == 21912276)))) else (if q < 22013049 then (if q < 21998366 then (if q < 21963005 then (q == 21932251) else (q == 21963005)) else (if q < 22007819 then (q == 21998366) else (q == 22007819))) else (if q < 22141327 then (if q < 22073496 then (q == 22013049) else (q == 22073496)) else (if q < 22146350 then (q == 22141327) else (q == 22146350))))) else (if q < 22405479 then (if q < 22235381 then (if q < 22185139 then (q == 22164870) else (if q < 22224913 then (q == 22185139) else (q == 22224913))) else (if q < 22343580 then (if q < 22260609 then (q == 22235381) else (q == 22260609)) else (if q < 22353038 then (q == 22343580) else (q == 22353038)))) else (if q < 22565912 then (if q < 22490344 then (if q < 22406180 then (q == 22405479) else (q == 22406180)) else (if q < 22520234 then (q == 22490344) else (q == 22520234))) else (if q < 22599821 then (if q < 22576278 then (q == 22565912) else (q == 22576278)) else (if q < 22680515 then (q == 22599821) else (q == 22680515)))))) else (if q < 23153715 then (if q < 22822153 then (if q < 22779409 then (if q < 22687921 then (q == 22685476) else (if q < 22689751 then (q == 22687921) else (q == 22689751))) else (if q < 22797554 then (if q < 22785665 then (q == 22779409) else (q == 22785665)) else (if q < 22821031 then (q == 22797554) else (q == 22821031)))) else (if q < 23008144 then (if q < 22914372 then (if q < 22888351 then (q == 22822153) else (q == 22888351)) else (if q < 22930855 then (q == 22914372) else (q == 22930855))) else (if q < 23085884 then (if q < 23010754 then (q == 23008144) else (q == 23010754)) else (if q < 23100573 then (q == 23085884) else (q == 23100573))))) else (if q < 23417867 then (if q < 23180852 then (if q < 23156617 then (q == 23153715) else (if q < 23180160 then (q == 23156617) else (q == 23180160))) else (if q < 23323813 then (if q < 23231581 then (q == 23180852) else (q == 23231581)) else (if q < 23347356 then (q == 23323813) else (q == 23347356)))) else (if q < 23533200 then (if q < 23493824 then (if q < 23443095 then (q == 23417867) else (q == 23443095)) else (if q < 23526944 then (q == 23493824) else (q == 23526944))) else (if q < 23588666 then (if q < 23569688 then (q == 23533200) else (q == 23569688)) else (if q < 23589244 then (q == 23588666) else (q == 23589244))))))) else (if q < 24771730 then (if q < 24193240 then (if q < 23968151 then (if q < 23692903 then (if q < 23613004 then (q == 23612787) else (if q < 23672830 then (q == 23613004) else (q == 23672830))) else (if q < 23789674 then (if q < 23748398 then (q == 23692903) else (q == 23748398)) else (if q < 23833419 then (q == 23789674) else (q == 23833419)))) else (if q < 24096858 then (if q < 24004639 then (if q < 23980040 then (q == 23968151) else (q == 23980040)) else (if q < 24023434 then (q == 24004639) else (q == 24023434))) else (if q < 24169005 then (if q < 24113341 then (q == 24096858) else (q == 24113341)) else (if q < 24190630 then (q == 24169005) else (q == 24190630))))) else (if q < 24336201 then (if q < 24243969 then (if q < 24202372 then (q == 24193240) else (if q < 24241359 then (q == 24202372) else (q == 24241359))) else (if q < 24279675 then (if q < 24268948 then (q == 24243969) else (q == 24268948)) else (if q < 24319190 then (q == 24279675) else (q == 24319190)))) else (if q < 24584978 then (if q < 24456061 then (if q < 24373171 then (q == 24336201) else (q == 24373171)) else (if q < 24548490 then (q == 24456061) else (q == 24548490))) else (if q < 24715686 then (if q < 24601632 then (q == 24584978) else (q == 24601632)) else (if q < 24752174 then (q == 24715686) else (q == 24752174)))))) else (if q < 25555657 then (if q < 25027210 then (if q < 24881363 then (if q < 24795273 then (q == 24771730) else (if q < 24802062 then (q == 24795273) else (q == 24802062))) else (if q < 25017605 then (if q < 24972160 then (q == 24881363) else (q == 24972160)) else (if q < 25024939 then (q == 25017605) else (q == 25024939)))) else (if q < 25143606 then (if q < 25055320 then (if q < 25052875 then (q == 25027210) else (q == 25052875)) else (if q < 25120706 then (q == 25055320) else (q == 25120706))) else (if q < 25384858 then (if q < 25281336 then (q == 25143606) else (q == 25281336)) else (if q < 25501676 then (q == 25384858) else (q == 25501676))))) else (if q < 25696813 then (if q < 25638547 then (if q < 25563512 then (q == 25555657) else (if q < 25610968 then (q == 25563512) else (q == 25610968))) else (if q < 25688377 then (if q < 25659894 then (q == 25638547) else (q == 25659894)) else (if q < 25689276 then (q == 25688377) else (q == 25689276)))) else (if q < 25802855 then (if q < 25784118 then (if q < 25776712 then (q == 25696813) else (q == 25776712)) else (if q < 25800410 then (q == 25784118) else (q == 25800410))) else (if q < 25893751 then (if q < 25891141 then (q == 25802855) else (q == 25891141)) else (if q < 25984548 then (q == 25893751) else (q == 25984548))))))))) else (if q < 31424136 then (if q < 28521544 then (if q < 27250772 then (if q < 26575900 then (if q < 26303192 then (if q < 26200091 then (if q < 26063849 then (q == 26040229) else (if q < 26135996 then (q == 26063849) else (q == 26135996))) else (if q < 26217987 then (if q < 26207425 then (q == 26200091) else (q == 26207425)) else (if q < 26286181 then (q == 26217987) else (q == 26286181)))) else (if q < 26472856 then (if q < 26358503 then (if q < 26326092 then (q == 26303192) else (q == 26326092)) else (if q < 26435912 then (q == 26358503) else (q == 26435912))) else (if q < 26548424 then (if q < 26475127 then (q == 26472856) else (q == 26475127)) else (if q < 26568623 then (q == 26548424) else (q == 26568623))))) else (if q < 26968330 then (if q < 26787764 then (if q < 26709201 then (q == 26575900) else (if q < 26769053 then (q == 26709201) else (q == 26769053))) else (if q < 26870863 then (if q < 26793454 then (q == 26787764) else (q == 26793454)) else (if q < 26906431 then (q == 26870863) else (q == 26906431)))) else (if q < 27139129 then (if q < 27076237 then (if q < 27073627 then (q == 26968330) else (q == 27073627)) else (if q < 27083085 then (q == 27076237) else (q == 27083085))) else (if q < 27220391 then (if q < 27162672 then (q == 27139129) else (q == 27162672)) else (if q < 27248327 then (q == 27220391) else (q == 27248327)))))) else (if q < 27883829 then (if q < 27540989 then (if q < 27339058 then (if q < 27295959 then (q == 27250772) else (if q < 27298569 then (q == 27295959) else (q == 27298569))) else (if q < 27451202 then (if q < 27400473 then (q == 27339058) else (q == 27400473)) else (if q < 27468667 then (q == 27451202) else (q == 27468667)))) else (if q < 27743703 then (if q < 27655342 then (if q < 27618398 then (q == 27540989) else (q == 27618398)) else (if q < 27730910 then (q == 27655342) else (q == 27730910))) else (if q < 27772186 then (if q < 27751109 then (q == 27743703) else (q == 27751109)) else (if q < 27806420 then (q == 27772186) else (q == 27806420))))) else (if q < 28151517 then (if q < 27910207 then (if q < 27886664 then (q == 27883829) else (if q < 27891366 then (q == 27886664) else (q == 27891366))) else (if q < 27980718 then (if q < 27951539 then (q == 27910207) else (q == 27951539)) else (if q < 28005946 then (q == 27980718) else (q == 28005946)))) else (if q < 28402877 then (if q < 28301796 then (if q < 28235681 then (q == 28151517) else (q == 28235681)) else (if q < 28311249 then (q == 28301796) else (q == 28311249))) else (if q < 28481055 then (if q < 28478445 then (q == 28402877) else (q == 28478445)) else (if q < 28519721 then (q == 28481055) else (q == 28519721))))))) else (if q < 29967638 then (if q < 29073852 then (if q < 28753481 then (if q < 28567490 then (if q < 28531002 then (q == 28521544) else (if q < 28542891 then (q == 28531002) else (q == 28542891))) else (if q < 28676192 then (if q < 28659709 then (q == 28567490) else (q == 28659709)) else (if q < 28743876 then (q == 28676192) else (q == 28743876)))) else (if q < 28903754 then (if q < 28784574 then (if q < 28756091 then (q == 28753481) else (q == 28756091)) else (if q < 28899052 then (q == 28784574) else (q == 28899052))) else (if q < 28988906 then (if q < 28954672 then (q == 28903754) else (q == 28954672)) else (if q < 29066315 then (q == 28988906) else (q == 29066315))))) else (if q < 29358124 then (if q < 29278537 then (if q < 29100984 then (q == 29073852) else (if q < 29234285 then (q == 29100984) else (q == 29234285))) else (if q < 29315025 then (if q < 29314184 then (q == 29278537) else (q == 29314184)) else (if q < 29334581 then (q == 29315025) else (q == 29334581)))) else (if q < 29702207 then (if q < 29532109 then (if q < 29484282 then (q == 29358124) else (q == 29484282)) else (if q < 29535011 then (q == 29532109) else (q == 29535011))) else (if q < 29947709 then (if q < 29926362 then (q == 29702207) else (q == 29926362)) else (if q < 29967060 then (q == 29947709) else (q == 29967060)))))) else (if q < 30714595 then (if q < 30341015 then (if q < 30118508 then (if q < 30064527 then (q == 29967638) else (if q < 30086240 then (q == 30064527) else (q == 30086240))) else (if q < 30201398 then (if q < 30200499 then (q == 30118508) else (q == 30200499)) else (if q < 30283470 then (q == 30201398) else (q == 30283470)))) else (if q < 30505802 then (if q < 30416771 then (if q < 30346969 then (q == 30341015) else (q == 30346969)) else (if q < 30496670 then (q == 30416771) else (q == 30496670))) else (if q < 30626700 then (if q < 30547399 then (q == 30505802) else (q == 30547399)) else (if q < 30676601 then (q == 30626700) else (q == 30676601))))) else (if q < 30948034 then (if q < 30770276 then (if q < 30751565 then (q == 30714595) else (if q < 30762942 then (q == 30751565) else (q == 30762942))) else (if q < 30870745 then (if q < 30866043 then (q == 30770276) else (q == 30866043)) else (if q < 30888943 then (q == 30870745) else (q == 30888943)))) else (if q < 31184793 then (if q < 30987563 then (if q < 30980026 then (q == 30948034) else (q == 30980026)) else (if q < 31150124 then (q == 30987563) else (q == 31150124))) else (if q < 31356305 then (if q < 31281175 then (q == 31184793) else (q == 31281175)) else (if q < 31382985 then (q == 31356305) else (q == 31382985)))))))) else (if q < 34044231 then (if q < 32606622 then (if q < 32130520 then (if q < 31688288 then (if q < 31523501 then (if q < 31433714 then (q == 31424136) else (if q < 31499100 then (q == 31433714) else (q == 31499100))) else (if q < 31636478 then (if q < 31617637 then (q == 31523501) else (q == 31617637)) else (if q < 31639088 then (q == 31636478) else (q == 31639088)))) else (if q < 31963324 then (if q < 31859087 then (if q < 31788932 then (q == 31688288) else (q == 31788932)) else (if q < 31934051 then (q == 31859087) else (q == 31934051))) else (if q < 32053231 then (if q < 32031518 then (q == 31963324) else (q == 32031518)) else (if q < 32103840 then (q == 32053231) else (q == 32103840))))) else (if q < 32293761 then (if q < 32181249 then (if q < 32162512 then (q == 32130520) else (if q < 32170049 then (q == 32162512) else (q == 32170049))) else (if q < 32218193 then (if q < 32197181 then (q == 32181249) else (q == 32197181)) else (if q < 32284308 then (q == 32218193) else (q == 32284308)))) else (if q < 32463661 then (if q < 32367279 then (if q < 32313960 then (q == 32293761) else (q == 32313960)) else (if q < 32395951 then (q == 32367279) else (q == 32395951))) else (if q < 32536467 then (if q < 32514390 then (q == 32463661) else (q == 32514390)) else (if q < 32589611 then (q == 32536467) else (q == 32589611)))))) else (if q < 33296696 then (if q < 32965728 then (if q < 32800123 then (if q < 32630025 then (q == 32606622) else (if q < 32681586 then (q == 32630025) else (q == 32681586))) else (if q < 32947017 then (if q < 32872053 then (q == 32800123) else (q == 32872053)) else (if q < 32954554 then (q == 32947017) else (q == 32954554)))) else (if q < 33043906 then (if q < 33031843 then (if q < 32971418 then (q == 32965728) else (q == 32971418)) else (if q < 33041296 then (q == 33031843) else (q == 33041296))) else (if q < 33084395 then (if q < 33083496 then (q == 33043906) else (q == 33083496)) else (if q < 33216797 then (q == 33084395) else (q == 33216797))))) else (if q < 33629166 then (if q < 33517523 then (if q < 33379667 then (q == 33296696) else (if q < 33466794 then (q == 33379667) else (q == 33466794))) else (if q < 33578437 then (if q < 33551757 then (q == 33517523) else (q == 33551757)) else (if q < 33601999 then (q == 33578437) else (q == 33601999)))) else (if q < 33812511 then (if q < 33718953 then (if q < 33636703 then (q == 33629166) else (q == 33636703)) else (if q < 33772097 then (q == 33718953) else (q == 33772097))) else (if q < 33964332 then (if q < 33831031 then (q == 33812511) else (q == 33831031)) else (if q < 33966942 then (q == 33964332) else (q == 33966942))))))) else (if q < 35278948 then (if q < 34597016 then (if q < 34265058 then (if q < 34129503 then (if q < 34047133 then (q == 34044231) else (if q < 34054539 then (q == 34047133) else (q == 34054539))) else (if q < 34164172 then (if q < 34137040 then (q == 34129503) else (q == 34137040)) else (if q < 34214329 then (q == 34164172) else (q == 34214329)))) else (if q < 34479760 then (if q < 34399283 then (if q < 34265982 then (q == 34265058) else (q == 34265982)) else (if q < 34479182 then (q == 34399283) else (q == 34479182))) else (if q < 34489213 then (if q < 34488314 then (q == 34479760) else (q == 34488314)) else (if q < 34529911 then (q == 34489213) else (q == 34529911))))) else (if q < 35059521 then (if q < 34784485 then (if q < 34649091 then (q == 34597016) else (if q < 34713834 then (q == 34649091) else (q == 34713834))) else (if q < 34979622 then (if q < 34846321 then (q == 34784485) else (q == 34846321)) else (if q < 35013517 then (q == 34979622) else (q == 35013517)))) else (if q < 35226717 then (if q < 35149428 then (if q < 35146818 then (q == 35059521) else (q == 35146818)) else (if q < 35167305 then (q == 35149428) else (q == 35167305))) else (if q < 35263687 then (if q < 35235849 then (q == 35226717) else (q == 35235849)) else (if q < 35277446 then (q == 35263687) else (q == 35277446)))))) else (if q < 36179693 then (if q < 35670800 then (if q < 35412249 then (if q < 35346658 then (q == 35278948) else (if q < 35406648 then (q == 35346658) else (q == 35406648))) else (if q < 35568990 then (if q < 35492148 then (q == 35412249) else (q == 35492148)) else (if q < 35662246 then (q == 35568990) else (q == 35662246)))) else (if q < 35914840 then (if q < 35779502 then (if q < 35712975 then (q == 35670800) else (q == 35712975)) else (if q < 35896320 then (q == 35779502) else (q == 35896320))) else (if q < 36011222 then (if q < 35945836 then (q == 35914840) else (q == 35945836)) else (if q < 36086352 then (q == 36011222) else (q == 36086352))))) else (if q < 36496902 then (if q < 36418335 then (if q < 36251139 then (q == 36179693) else (if q < 36349791 then (q == 36251139) else (q == 36349791))) else (if q < 36446173 then (if q < 36421938 then (q == 36418335) else (q == 36421938)) else (if q < 36461434 then (q == 36446173) else (q == 36461434)))) else (if q < 36616082 then (if q < 36589134 then (if q < 36572123 then (q == 36496902) else (q == 36572123)) else (if q < 36594735 then (q == 36589134) else (q == 36594735))) else (if q < 36680825 then (if q < 36674634 then (q == 36616082) else (q == 36674634)) else (if q < 36683766 then (q == 36680825) else (q == 36683766)))))))))) else (if q < 50693681 then (if q < 43086708 then (if q < 39347336 then (if q < 38037051 then (if q < 37319658 then (if q < 37026512 then (if q < 36751476 then (if q < 36725363 then (q == 36693371) else (if q < 36732900 then (q == 36725363) else (q == 36732900))) else (if q < 36927228 then (if q < 36854565 then (q == 36751476) else (q == 36854565)) else (if q < 36930130 then (q == 36927228) else (q == 36930130)))) else (if q < 37169473 then (if q < 37054995 then (q == 37026512) else (if q < 37097326 then (q == 37054995) else (q == 37097326))) else (if q < 37193708 then (if q < 37174175 then (q == 37169473) else (q == 37174175)) else (if q < 37244437 then (q == 37193708) else (q == 37244437))))) else (if q < 37602100 then (if q < 37362974 then (if q < 37362179 then (q == 37319658) else (if q < 37362757 then (q == 37362179) else (q == 37362757))) else (if q < 37534269 then (if q < 37459139 then (q == 37362974) else (q == 37459139)) else (if q < 37584511 then (q == 37534269) else (q == 37584511)))) else (if q < 37863311 then (if q < 37754609 then (if q < 37693213 then (q == 37602100) else (q == 37693213)) else (if q < 37802530 then (q == 37754609) else (q == 37802530))) else (if q < 37942518 then (if q < 37866252 then (q == 37863311) else (q == 37866252)) else (if q < 38029645 then (q == 37942518) else (q == 38029645)))))) else (if q < 38692354 then (if q < 38334948 then (if q < 38146684 then (if q < 38109714 then (q == 38037051) else (if q < 38141288 then (q == 38109714) else (q == 38141288))) else (if q < 38281804 then (if q < 38237481 then (q == 38146684) else (q == 38237481)) else (if q < 38332046 then (q == 38281804) else (q == 38332046)))) else (if q < 38502144 then (if q < 38375145 then (if q < 38356661 then (q == 38334948) else (q == 38356661)) else (if q < 38375362 then (q == 38375145) else (q == 38375362))) else (if q < 38617390 then (if q < 38545243 then (q == 38502144) else (q == 38545243)) else (if q < 38641625 then (q == 38617390) else (q == 38641625))))) else (if q < 38875699 then (if q < 38767575 then (if q < 38699891 then (q == 38692354) else (if q < 38766997 then (q == 38699891) else (q == 38766997))) else (if q < 38784586 then (if q < 38777180 then (q == 38767575) else (q == 38777180)) else (if q < 38828833 then (q == 38784586) else (q == 38828833)))) else (if q < 39042033 then (if q < 38962134 then (if q < 38894219 then (q == 38875699) else (q == 38894219)) else (if q < 38985016 then (q == 38962134) else (q == 38985016))) else (if q < 39257984 then (if q < 39250447 then (q == 39042033) else (q == 39250447)) else (if q < 39329170 then (q == 39257984) else (q == 39329170))))))) else (if q < 41157586 then (if q < 40299037 then (if q < 39779963 then (if q < 39557631 then (if q < 39514532 then (q == 39347336) else (if q < 39551502 then (q == 39514532) else (q == 39551502))) else (if q < 39709669 then (if q < 39576368 then (q == 39557631) else (q == 39576368)) else (if q < 39712279 then (q == 39709669) else (q == 39712279)))) else (if q < 40076705 then (if q < 39909509 then (if q < 39789568 then (q == 39779963) else (q == 39789568)) else (if q < 39950061 then (q == 39909509) else (q == 39950061))) else (if q < 40233651 then (if q < 40225097 then (q == 40076705) else (q == 40225097)) else (if q < 40270372 then (q == 40233651) else (q == 40270372))))) else (if q < 40900446 then (if q < 40432933 then (if q < 40342136 then (q == 40299037) else (if q < 40342353 then (q == 40342136) else (q == 40342353))) else (if q < 40459171 then (if q < 40440470 then (q == 40432933) else (q == 40440470)) else (if q < 40733988 then (q == 40459171) else (q == 40733988)))) else (if q < 41009024 then (if q < 40962449 then (if q < 40912642 then (q == 40900446) else (q == 40912642)) else (if q < 40981186 then (q == 40962449) else (q == 40981186))) else (if q < 41151985 then (if q < 41024285 then (q == 41009024) else (q == 41024285)) else (if q < 41156687 then (q == 41151985) else (q == 41156687)))))) else (if q < 42314652 then (if q < 41660177 then (if q < 41452858 then (if q < 41237485 then (q == 41157586) else (if q < 41314327 then (q == 41237485) else (q == 41314327))) else (if q < 41524622 then (if q < 41481523 then (q == 41452858) else (q == 41481523)) else (if q < 41567117 then (q == 41524622) else (q == 41567117)))) else (if q < 41904222 then (if q < 41756559 then (if q < 41746954 then (q == 41660177) else (q == 41746954)) else (if q < 41785042 then (q == 41756559) else (q == 41785042))) else (if q < 42082932 then (if q < 41925030 then (q == 41904222) else (q == 41925030)) else (if q < 42237363 then (q == 42082932) else (q == 42237363))))) else (if q < 42672565 then (if q < 42426162 then (if q < 42317460 then (q == 42314652) else (if q < 42339173 then (q == 42317460) else (q == 42339173))) else (if q < 42599902 then (if q < 42429103 then (q == 42426162) else (q == 42429103)) else (if q < 42653724 then (q == 42599902) else (q == 42653724)))) else (if q < 42929440 then (if q < 42800332 then (if q < 42749603 then (q == 42672565) else (q == 42749603)) else (if q < 42919512 then (q == 42800332) else (q == 42919512))) else (if q < 42984255 then (if q < 42967528 then (q == 42929440) else (q == 42967528)) else (if q < 43064995 then (q == 42984255) else (q == 43064995)))))))) else (if q < 46645783 then (if q < 44945055 then (if q < 43980494 then (if q < 43352139 then (if q < 43232959 then (if q < 43108094 then (q == 43086708) else (if q < 43204476 then (q == 43108094) else (q == 43204476))) else (if q < 43329848 then (if q < 43240496 then (q == 43232959) else (q == 43240496)) else (if q < 43347437 then (q == 43329848) else (q == 43347437)))) else (if q < 43547867 then (if q < 43438550 then (if q < 43419849 then (q == 43352139) else (q == 43419849)) else (if q < 43497138 then (q == 43438550) else (q == 43497138))) else (if q < 43836210 then (if q < 43762569 then (q == 43547867) else (q == 43762569)) else (if q < 43892021 then (q == 43836210) else (q == 43892021))))) else (if q < 44415445 then (if q < 44077383 then (if q < 43988031 then (q == 43980494) else (if q < 43996643 then (q == 43988031) else (q == 43996643))) else (if q < 44166741 then (if q < 44120482 then (q == 44077383) else (q == 44120482)) else (if q < 44252884 then (q == 44166741) else (q == 44252884)))) else (if q < 44534625 then (if q < 44450114 then (if q < 44422982 then (q == 44415445) else (q == 44422982)) else (if q < 44512912 then (q == 44450114) else (q == 44512912))) else (if q < 44639556 then (if q < 44620715 then (q == 44534625) else (q == 44620715)) else (if q < 44882958 then (q == 44639556) else (q == 44882958)))))) else (if q < 45803201 then (if q < 45197649 then (if q < 45003321 then (if q < 44995784 then (q == 44945055) else (if q < 45000419 then (q == 44995784) else (q == 45000419))) else (if q < 45170517 then (if q < 45162980 then (q == 45003321) else (q == 45162980)) else (if q < 45179129 then (q == 45170517) else (q == 45179129)))) else (if q < 45525300 then (if q < 45435370 then (if q < 45296839 then (q == 45197649) else (q == 45296839)) else (if q < 45435948 then (q == 45435370) else (q == 45435948))) else (if q < 45632600 then (if q < 45630493 then (q == 45525300) else (q == 45630493)) else (if q < 45633103 then (q == 45632600) else (q == 45633103))))) else (if q < 46182905 then (if q < 46015709 then (if q < 45854932 then (q == 45803201) else (if q < 45963634 then (q == 45854932) else (q == 45963634))) else (if q < 46065444 then (if q < 46044374 then (q == 46015709) else (q == 46044374)) else (if q < 46087473 then (q == 46065444) else (q == 46087473)))) else (if q < 46448336 then (if q < 46297164 then (if q < 46219875 then (q == 46182905) else (q == 46219875)) else (if q < 46380135 then (q == 46297164) else (q == 46380135))) else (if q < 46618434 then (if q < 46602467 then (q == 46448336) else (q == 46602467)) else (if q < 46645566 then (q == 46618434) else (q == 46645566))))))) else (if q < 48492616 then (if q < 47649559 then (if q < 47078410 then (if q < 46902024 then (if q < 46812979 then (q == 46645783) else (if q < 46815589 then (q == 46812979) else (q == 46815589))) else (if q < 46967410 then (if q < 46966767 then (q == 46902024) else (q == 46966767)) else (if q < 47037418 then (q == 46967410) else (q == 47037418)))) else (if q < 47479650 then (if q < 47312454 then (if q < 47146120 then (q == 47078410) else (q == 47146120)) else (if q < 47402361 then (q == 47312454) else (q == 47402361))) else (if q < 47530379 then (if q < 47492291 then (q == 47479650) else (q == 47492291)) else (if q < 47630822 then (q == 47530379) else (q == 47630822))))) else (if q < 47982700 then (if q < 47745081 then (if q < 47714302 then (q == 47649559) else (if q < 47716912 then (q == 47714302) else (q == 47716912))) else (if q < 47828052 then (if q < 47784953 then (q == 47745081) else (q == 47784953)) else (if q < 47979155 then (q == 47828052) else (q == 47979155)))) else (if q < 48149896 then (if q < 48059989 then (if q < 48050384 then (q == 47982700) else (q == 48050384)) else (if q < 48149253 then (q == 48059989) else (q == 48149253))) else (if q < 48399061 then (if q < 48260896 then (q == 48149896) else (q == 48260896)) else (if q < 48415327 then (q == 48399061) else (q == 48415327)))))) else (if q < 49675102 then (if q < 48985833 then (if q < 48896788 then (if q < 48726690 then (q == 48492616) else (if q < 48729592 then (q == 48726690) else (q == 48729592))) else (if q < 48927567 then (if q < 48899398 then (q == 48896788) else (q == 48899398)) else (if q < 48978296 then (q == 48927567) else (q == 48978296)))) else (if q < 49180161 then (if q < 49161641 then (if q < 49097476 then (q == 48985833) else (q == 49097476)) else (if q < 49162219 then (q == 49161641) else (q == 49162219))) else (if q < 49507906 then (if q < 49232870 then (q == 49180161) else (q == 49232870)) else (if q < 49597813 then (q == 49507906) else (q == 49597813))))) else (if q < 50174607 then (if q < 49741980 then (if q < 49725831 then (q == 49675102) else (if q < 49733368 then (q == 49725831) else (q == 49733368))) else (if q < 49946146 then (if q < 49909176 then (q == 49741980) else (q == 49909176)) else (if q < 49998221 then (q == 49946146) else (q == 49998221)))) else (if q < 50366052 then (if q < 50344705 then (if q < 50195451 then (q == 50174607) else (q == 50195451)) else (if q < 50362647 then (q == 50344705) else (q == 50362647))) else (if q < 50628078 then (if q < 50584979 then (q == 50366052) else (q == 50584979)) else (if q < 50628295 then (q == 50628078) else (q == 50628295))))))))) else (if q < 61994913 then (if q < 56249576 then (if q < 53119019 then (if q < 51936533 then (if q < 51375613 then (if q < 50942986 then (if q < 50745756 then (q == 50693681) else (if q < 50924145 then (q == 50745756) else (q == 50924145))) else (if q < 51181285 then (if q < 51128632 then (q == 50942986) else (q == 51128632)) else (if q < 51357093 then (q == 51181285) else (q == 51357093)))) else (if q < 51708971 then (if q < 51378440 then (if q < 51375830 then (q == 51375613) else (q == 51375830)) else (if q < 51600269 then (q == 51378440) else (q == 51600269))) else (if q < 51810564 then (if q < 51767465 then (q == 51708971) else (q == 51767465)) else (if q < 51876167 then (q == 51810564) else (q == 51876167))))) else (if q < 52347804 then (if q < 52042501 then (if q < 51965212 then (q == 51936533) else (if q < 52032896 then (q == 51965212) else (q == 52032896))) else (if q < 52141598 then (if q < 52106631 then (q == 52042501) else (q == 52106631)) else (if q < 52193673 then (q == 52141598) else (q == 52193673)))) else (if q < 52712104 then (if q < 52523305 then (if q < 52390903 then (q == 52347804) else (q == 52390903)) else (if q < 52558099 then (q == 52523305) else (q == 52558099))) else (if q < 52780431 then (if q < 52712747 then (q == 52712104) else (q == 52712747)) else (if q < 52823747 then (q == 52780431) else (q == 52823747)))))) else (if q < 54453326 then (if q < 53705791 then (if q < 53324084 then (if q < 53215382 then (q == 53119019) else (if q < 53270840 then (q == 53215382) else (q == 53270840))) else (if q < 53462249 then (if q < 53459639 then (q == 53324084) else (q == 53459639)) else (if q < 53490418 then (q == 53462249) else (q == 53490418)))) else (if q < 53962917 then (if q < 53795721 then (if q < 53724492 then (q == 53705791) else (q == 53724492)) else (if q < 53903524 then (q == 53795721) else (q == 53903524))) else (if q < 54160664 then (if q < 54020342 then (q == 53962917) else (q == 54020342)) else (if q < 54237953 then (q == 54160664) else (q == 54237953))))) else (if q < 55202828 then (if q < 54906657 then (if q < 54472027 then (q == 54453326) else (if q < 54718757 then (q == 54472027) else (q == 54718757))) else (if q < 54925498 then (if q < 54907556 then (q == 54906657) else (q == 54907556)) else (if q < 55086010 then (q == 54925498) else (q == 55086010)))) else (if q < 55919045 then (if q < 55691483 then (if q < 55654192 then (q == 55202828) else (q == 55654192)) else (if q < 55901243 then (q == 55691483) else (q == 55901243))) else (if q < 55987333 then (if q < 55919944 then (q == 55919045) else (q == 55919944)) else (if q < 56089143 then (q == 55987333) else (q == 56089143))))))) else (if q < 58701269 then (if q < 57681870 then (if q < 56997111 then (if q < 56439018 then (if q < 56330316 then (q == 56249576) else (if q < 56373415 then (q == 56330316) else (q == 56373415))) else (if q < 56669482 then (if q < 56666580 then (q == 56439018) else (q == 56666580)) else (if q < 56836678 then (q == 56669482) else (q == 56836678)))) else (if q < 57120950 then (if q < 57101531 then (if q < 56999721 then (q == 56997111) else (q == 56999721)) else (if q < 57102109 then (q == 57101531) else (q == 57102109))) else (if q < 57253352 then (if q < 57169819 then (q == 57120950) else (q == 57169819)) else (if q < 57432062 then (q == 57253352) else (q == 57432062))))) else (if q < 58179597 then (if q < 57886036 then (if q < 57778233 then (q == 57681870) else (if q < 57849066 then (q == 57778233) else (q == 57849066))) else (if q < 58002854 then (if q < 57886935 then (q == 57886036) else (q == 57886935)) else (if q < 58114497 then (q == 58002854) else (q == 58114497)))) else (if q < 58435838 then (if q < 58268642 then (if q < 58182207 then (q == 58179597) else (q == 58182207)) else (if q < 58284595 then (q == 58268642) else (q == 58284595))) else (if q < 58525768 then (if q < 58445028 then (q == 58435838) else (q == 58445028)) else (if q < 58633571 then (q == 58525768) else (q == 58633571)))))) else (if q < 60198306 then (if q < 59627514 then (if q < 59068522 then (if q < 58750389 then (q == 58701269) else (if q < 59016177 then (q == 58750389) else (q == 59016177))) else (if q < 59296983 then (if q < 59185340 then (q == 59068522) else (q == 59185340)) else (if q < 59448804 then (q == 59296983) else (q == 59448804)))) else (if q < 59883755 then (if q < 59765679 then (if q < 59648861 then (q == 59627514) else (q == 59648861)) else (if q < 59816057 then (q == 59765679) else (q == 59816057))) else (if q < 59969845 then (if q < 59932875 then (q == 59883755) else (q == 59932875)) else (if q < 60081488 then (q == 59969845) else (q == 60081488))))) else (if q < 61152331 then (if q < 60651994 then (if q < 60464094 then (q == 60198306) else (if q < 60631290 then (q == 60464094) else (q == 60631290))) else (if q < 60979623 then (if q < 60717380 then (q == 60651994) else (q == 60717380)) else (if q < 60982233 then (q == 60979623) else (q == 60982233)))) else (if q < 61664382 then (if q < 61380792 then (if q < 61263974 then (q == 61152331) else (q == 61263974)) else (if q < 61399529 then (q == 61380792) else (q == 61399529))) else (if q < 61732670 then (if q < 61729768 then (q == 61664382) else (q == 61729768)) else (if q < 61899866 then (q == 61732670) else (q == 61899866)))))))) else (if q < 70663601 then (if q < 65943643 then (if q < 63631373 then (if q < 62745058 then (if q < 62165297 then (if q < 62162109 then (q == 61994913) else (if q < 62164719 then (q == 62162109) else (q == 62164719))) else (if q < 62427540 then (if q < 62411917 then (q == 62165297) else (q == 62411917)) else (if q < 62742448 then (q == 62427540) else (q == 62742448)))) else (if q < 63175075 then (if q < 62912254 then (if q < 62847446 then (q == 62745058) else (q == 62847446)) else (if q < 62998689 then (q == 62912254) else (q == 62998689))) else (if q < 63347783 then (if q < 63177685 then (q == 63175075) else (q == 63177685)) else (if q < 63610026 then (q == 63347783) else (q == 63610026))))) else (if q < 64378908 then (if q < 64189466 then (if q < 63748191 then (q == 63631373) else (if q < 63859834 then (q == 63748191) else (q == 63859834))) else (if q < 64357561 then (if q < 64190365 then (q == 64189466) else (q == 64190365)) else (if q < 64360171 then (q == 64357561) else (q == 64360171)))) else (if q < 65194141 then (if q < 64495726 then (if q < 64446606 then (q == 64378908) else (q == 64446606)) else (if q < 64937001 then (q == 64495726) else (q == 64937001))) else (if q < 65715182 then (if q < 65371952 then (q == 65194141) else (q == 65371952)) else (if q < 65826825 then (q == 65715182) else (q == 65826825)))))) else (if q < 68203296 then (if q < 67020810 then (if q < 66384918 then (if q < 66119487 then (q == 65943643) else (if q < 66273275 then (q == 66119487) else (q == 66273275))) else (if q < 66724960 then (if q < 66462717 then (q == 66384918) else (q == 66462717)) else (if q < 66727570 then (q == 66724960) else (q == 66727570)))) else (if q < 67567404 then (if q < 67455761 then (if q < 67285663 then (q == 67020810) else (q == 67285663)) else (if q < 67475105 then (q == 67455761) else (q == 67475105))) else (if q < 68033198 then (if q < 67910634 then (q == 67567404) else (q == 67910634)) else (if q < 68172877 then (q == 68033198) else (q == 68172877))))) else (if q < 69252654 then (if q < 68919513 then (if q < 68468149 then (q == 68203296) else (if q < 68468727 then (q == 68468149) else (q == 68468727))) else (if q < 68923022 then (if q < 68920412 then (q == 68919513) else (q == 68920412)) else (if q < 69215684 then (q == 68923022) else (q == 69215684)))) else (if q < 70000189 then (if q < 69651213 then (if q < 69481115 then (q == 69252654) else (q == 69481115)) else (if q < 69934803 then (q == 69651213) else (q == 69934803))) else (if q < 70367430 then (if q < 70101999 then (q == 70000189) else (q == 70101999)) else (if q < 70435140 then (q == 70367430) else (q == 70435140))))))) else (if q < 75393648 then (if q < 73031000 then (if q < 72015710 then (if q < 71114965 then (if q < 70682338 then (q == 70663601) else (if q < 71003322 then (q == 70682338) else (q == 71003322))) else (if q < 71448106 then (if q < 71182675 then (q == 71114965) else (q == 71182675)) else (if q < 71549916 then (q == 71448106) else (q == 71549916)))) else (if q < 72297451 then (if q < 72130255 then (if q < 72018612 then (q == 72015710) else (q == 72018612)) else (if q < 72185808 then (q == 72130255) else (q == 72185808))) else (if q < 72630592 then (if q < 72451239 then (q == 72297451) else (q == 72451239)) else (if q < 72766147 then (q == 72630592) else (q == 72766147))))) else (if q < 74211162 then (if q < 73463627 then (if q < 73198196 then (q == 73031000) else (if q < 73198774 then (q == 73198196) else (q == 73198774))) else (if q < 73778535 then (if q < 73633725 then (q == 73463627) else (q == 73633725)) else (if q < 73982701 then (q == 73778535) else (q == 73982701)))) else (if q < 74664850 then (if q < 74381260 then (if q < 74214064 then (q == 74211162) else (q == 74214064)) else (if q < 74646113 then (q == 74381260) else (q == 74646113))) else (if q < 75165187 then (if q < 74997991 then (q == 74664850) else (q == 74997991)) else (if q < 75226452 then (q == 75165187) else (q == 75226452)))))) else (if q < 79956499 then (if q < 76860302 then (if q < 76112767 then (if q < 75430618 then (q == 75393648) else (if q < 75745526 then (q == 75430618) else (q == 75745526))) else (if q < 76613104 then (if q < 76178153 then (q == 76112767) else (q == 76178153)) else (if q < 76748659 then (q == 76613104) else (q == 76748659)))) else (if q < 78196576 then (if q < 77360639 then (if q < 77193443 then (q == 76860302) else (q == 77193443)) else (if q < 77761047 then (q == 77360639) else (q == 77761047))) else (if q < 79208964 then (if q < 78944111 then (q == 78196576) else (q == 78944111)) else (if q < 79728038 then (q == 79208964) else (q == 79728038))))) else (if q < 82916534 then (if q < 81468617 then (if q < 80286131 then (q == 79956499) else (if q < 81175955 then (q == 80286131) else (q == 81175955))) else (if q < 81923490 then (if q < 81734048 then (q == 81468617) else (q == 81734048)) else (if q < 82481583 then (q == 81923490) else (q == 82481583)))) else (if q < 87479385 then (if q < 86031468 then (if q < 83664069 then (q == 82916534) else (q == 83664069)) else (if q < 86464095 then (q == 86031468) else (q == 86464095))) else (if q < 88226920 then (if q < 87646581 then (q == 87479385) else (q == 87646581)) else (if q < 92209432 then (q == 88226920) else (q == 92209432)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up3 : scan (rejectedDemand queries 244996695 17295624 hit3) (upCost.drop 0) 3 84729164 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk0 : scan (hit3) (downCost.drop 16) 2 92209432 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk1 : scan (hit3) (downCost.drop 16) 1 72677479 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk2 : scan (hit3) (downCost.drop 15) 2 92209432 0 = false := by
  change scan (hit3) (19531953 :: downCost.drop 16) 2 92209432 0 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 16) 2 92209432 0
    (by decide) (by decide) down3Chunk0 down3Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk3 : scan (hit3) (downCost.drop 15) 1 72976998 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk4 : scan (hit3) (downCost.drop 14) 2 92209432 0 = false := by
  change scan (hit3) (19232434 :: downCost.drop 15) 2 92209432 0 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 15) 2 92209432 0
    (by decide) (by decide) down3Chunk2 down3Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk5 : scan (hit3) (downCost.drop 14) 1 73468451 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk6 : scan (hit3) (downCost.drop 13) 2 92209432 0 = false := by
  change scan (hit3) (18740981 :: downCost.drop 14) 2 92209432 0 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 14) 2 92209432 0
    (by decide) (by decide) down3Chunk4 down3Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk7 : scan (hit3) (downCost.drop 13) 1 74013787 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk8 : scan (hit3) (downCost.drop 12) 2 92209432 0 = false := by
  change scan (hit3) (18195645 :: downCost.drop 13) 2 92209432 0 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 13) 2 92209432 0
    (by decide) (by decide) down3Chunk6 down3Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk9 : scan (hit3) (downCost.drop 12) 1 74208193 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk10 : scan (hit3) (downCost.drop 11) 2 92209432 0 = false := by
  change scan (hit3) (18001239 :: downCost.drop 12) 2 92209432 0 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 12) 2 92209432 0
    (by decide) (by decide) down3Chunk8 down3Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk11 : scan (hit3) (downCost.drop 11) 1 75281444 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk12 : scan (hit3) (downCost.drop 10) 2 92209432 0 = false := by
  change scan (hit3) (16927988 :: downCost.drop 11) 2 92209432 0 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 11) 2 92209432 0
    (by decide) (by decide) down3Chunk10 down3Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk13 : scan (hit3) (downCost.drop 10) 1 75517380 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk14 : scan (hit3) (downCost.drop 9) 2 92209432 0 = false := by
  change scan (hit3) (16692052 :: downCost.drop 10) 2 92209432 0 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 10) 2 92209432 0
    (by decide) (by decide) down3Chunk12 down3Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk15 : scan (hit3) (downCost.drop 9) 1 76011757 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk16 : scan (hit3) (downCost.drop 8) 2 92209432 0 = false := by
  change scan (hit3) (16197675 :: downCost.drop 9) 2 92209432 0 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 9) 2 92209432 0
    (by decide) (by decide) down3Chunk14 down3Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk17 : scan (hit3) (downCost.drop 8) 1 76270510 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk18 : scan (hit3) (downCost.drop 7) 2 92209432 0 = false := by
  change scan (hit3) (15938922 :: downCost.drop 8) 2 92209432 0 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 8) 2 92209432 0
    (by decide) (by decide) down3Chunk16 down3Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk19 : scan (hit3) (downCost.drop 7) 1 77995011 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk20 : scan (hit3) (downCost.drop 6) 2 92209432 0 = false := by
  change scan (hit3) (14214421 :: downCost.drop 7) 2 92209432 0 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 7) 2 92209432 0
    (by decide) (by decide) down3Chunk18 down3Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk21 : scan (hit3) (downCost.drop 6) 1 80040236 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk22 : scan (hit3) (downCost.drop 5) 2 92209432 0 = false := by
  change scan (hit3) (12169196 :: downCost.drop 6) 2 92209432 0 = false
  exact scan_reassemble (hit3) 12169196 (downCost.drop 6) 2 92209432 0
    (by decide) (by decide) down3Chunk20 down3Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk23 : scan (hit3) (downCost.drop 5) 1 80799671 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk24 : scan (hit3) (downCost.drop 4) 2 92209432 0 = false := by
  change scan (hit3) (11409761 :: downCost.drop 5) 2 92209432 0 = false
  exact scan_reassemble (hit3) 11409761 (downCost.drop 5) 2 92209432 0
    (by decide) (by decide) down3Chunk22 down3Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk25 : scan (hit3) (downCost.drop 4) 1 81194757 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk26 : scan (hit3) (downCost.drop 3) 2 92209432 0 = false := by
  change scan (hit3) (11014675 :: downCost.drop 4) 2 92209432 0 = false
  exact scan_reassemble (hit3) 11014675 (downCost.drop 4) 2 92209432 0
    (by decide) (by decide) down3Chunk24 down3Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk27 : scan (hit3) (downCost.drop 3) 1 82016578 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk28 : scan (hit3) (downCost.drop 2) 2 92209432 0 = false := by
  change scan (hit3) (10192854 :: downCost.drop 3) 2 92209432 0 = false
  exact scan_reassemble (hit3) 10192854 (downCost.drop 3) 2 92209432 0
    (by decide) (by decide) down3Chunk26 down3Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk29 : scan (hit3) (downCost.drop 2) 1 83331216 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk30 : scan (hit3) (downCost.drop 1) 2 92209432 0 = false := by
  change scan (hit3) (8878216 :: downCost.drop 2) 2 92209432 0 = false
  exact scan_reassemble (hit3) 8878216 (downCost.drop 2) 2 92209432 0
    (by decide) (by decide) down3Chunk28 down3Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk31 : scan (hit3) (downCost.drop 1) 1 83792024 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3 : scan (hit3) (downCost.drop 0) 2 92209432 0 = false := by
  change scan (hit3) (8417408 :: downCost.drop 1) 2 92209432 0 = false
  exact scan_reassemble (hit3) 8417408 (downCost.drop 1) 2 92209432 0
    (by decide) (by decide) down3Chunk30 down3Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=3) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 244996695 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 244996695 102024788 2 3 17295624 9815356 downCost upCost queries hit3 downOrder upOrder qBound
  · exact floor ([8417408,8878216] : List ℕ).toFinset downCost.toFinset 2 8878216 17295624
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=3 := by omega
  exact row3 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := SparseExchangePoints.answer
