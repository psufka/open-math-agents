import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 243357760+103663723 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 40959318 then (if q < 36346732 then (if q < 34321378 then (if q < 33593187 then (if q < 33102872 then (if q < 32809260 then (if q < 32692442 then (if q < 32691799 then (q == 32648483) else (q == 32691799)) else (if q < 32756607 then (q == 32692442) else (if q < 32757185 then (q == 32756607) else (q == 32757185)))) else (if q < 32987071 then (if q < 32827836 then (q == 32809260) else (q == 32827836)) else (if q < 33006490 then (q == 32987071) else (if q < 33022038 then (q == 33006490) else (q == 33022038))))) else (if q < 33250535 then (if q < 33138892 then (if q < 33131355 then (q == 33102872) else (q == 33131355)) else (if q < 33192136 then (q == 33138892) else (if q < 33228244 then (q == 33192136) else (q == 33228244)))) else (if q < 33438539 then (if q < 33271343 then (q == 33250535) else (if q < 33336946 then (q == 33271343) else (q == 33336946))) else (if q < 33439334 then (q == 33438539) else (if q < 33441944 then (q == 33439334) else (q == 33441944)))))) else (if q < 33830969 then (if q < 33734606 then (if q < 33663773 then (if q < 33660871 then (q == 33593187) else (q == 33660871)) else (if q < 33685486 then (q == 33663773) else (if q < 33704187 then (q == 33685486) else (q == 33704187)))) else (if q < 33771576 then (if q < 33769573 then (q == 33734606) else (q == 33769573)) else (if q < 33772475 then (q == 33771576) else (if q < 33790417 then (q == 33772475) else (q == 33790417))))) else (if q < 34106005 then (if q < 34000037 then (if q < 33939671 then (q == 33830969) else (q == 33939671)) else (if q < 34018878 then (q == 34000037) else (if q < 34028716 then (q == 34018878) else (q == 34028716)))) else (if q < 34223044 then (if q < 34151280 then (q == 34106005) else (if q < 34204524 then (q == 34151280) else (q == 34204524))) else (if q < 34223261 then (q == 34223044) else (if q < 34313841 then (q == 34223261) else (q == 34313841))))))) else (if q < 35238334 then (if q < 34783964 then (if q < 34519111 then (if q < 34411308 then (if q < 34340079 then (q == 34321378) else (q == 34340079)) else (if q < 34433021 then (q == 34411308) else (if q < 34451722 then (q == 34433021) else (q == 34451722)))) else (if q < 34676161 then (if q < 34586809 then (q == 34519111) else (q == 34586809)) else (if q < 34776251 then (q == 34676161) else (if q < 34781354 then (q == 34776251) else (q == 34781354))))) else (if q < 34954062 then (if q < 34843357 then (if q < 34784863 then (q == 34783964) else (q == 34784863)) else (if q < 34905193 then (q == 34843357) else (if q < 34952059 then (q == 34905193) else (q == 34952059)))) else (if q < 35118393 then (if q < 35038494 then (q == 34954062) else (if q < 35041104 then (q == 35038494) else (q == 35041104))) else (if q < 35182523 then (q == 35118393) else (if q < 35195235 then (q == 35182523) else (q == 35195235)))))) else (if q < 35769295 then (if q < 35531499 then (if q < 35334344 then (if q < 35333766 then (q == 35238334) else (q == 35333766)) else (if q < 35405530 then (q == 35334344) else (if q < 35423696 then (q == 35405530) else (q == 35423696)))) else (if q < 35627862 then (if q < 35599197 then (q == 35531499) else (q == 35599197)) else (if q < 35671178 then (q == 35627862) else (if q < 35701597 then (q == 35671178) else (q == 35701597))))) else (if q < 35967028 then (if q < 35788639 then (if q < 35787996 then (q == 35769295) else (q == 35787996)) else (if q < 35963840 then (q == 35788639) else (if q < 35966450 then (q == 35963840) else (q == 35966450)))) else (if q < 36229271 then (if q < 35985869 then (q == 35967028) else (if q < 36118271 then (q == 35985869) else (q == 36118271))) else (if q < 36307070 then (q == 36229271) else (if q < 36310011 then (q == 36307070) else (q == 36310011)))))))) else (if q < 38501623 then (if q < 37411757 then (if q < 36865163 then (if q < 36643152 then (if q < 36516830 then (if q < 36418713 then (q == 36346732) else (q == 36418713)) else (if q < 36534632 then (q == 36516830) else (if q < 36535531 then (q == 36534632) else (q == 36535531)))) else (if q < 36781683 then (if q < 36713985 then (q == 36643152) else (q == 36713985)) else (if q < 36800420 then (q == 36781683) else (if q < 36810348 then (q == 36800420) else (q == 36810348))))) else (if q < 37085384 then (if q < 36976806 then (if q < 36867773 then (q == 36865163) else (q == 36867773)) else (if q < 36979416 then (q == 36976806) else (if q < 36989002 then (q == 36979416) else (q == 36989002)))) else (if q < 37300757 then (if q < 37149514 then (q == 37085384) else (if q < 37233047 then (q == 37149514) else (q == 37233047))) else (if q < 37319458 then (q == 37300757) else (if q < 37390687 then (q == 37319458) else (q == 37390687)))))) else (if q < 38001390 then (if q < 37643477 then (if q < 37549922 then (if q < 37529218 then (q == 37411757) else (q == 37529218)) else (if q < 37566188 then (q == 37549922) else (if q < 37615308 then (q == 37566188) else (q == 37615308)))) else (if q < 37754987 then (if q < 37717118 then (q == 37643477) else (q == 37717118)) else (if q < 37877551 then (q == 37754987) else (if q < 37982549 then (q == 37877551) else (q == 37982549))))) else (if q < 38248337 then (if q < 38050259 then (if q < 38047649 then (q == 38001390) else (q == 38047649)) else (if q < 38159292 then (q == 38050259) else (if q < 38161902 then (q == 38159292) else (q == 38161902)))) else (if q < 38313723 then (if q < 38297457 then (q == 38248337) else (if q < 38313080 then (q == 38297457) else (q == 38313080))) else (if q < 38393820 then (q == 38313723) else (if q < 38415533 then (q == 38393820) else (q == 38415533))))))) else (if q < 39516913 then (if q < 39060037 then (if q < 38797794 then (if q < 38730084 then (if q < 38502522 then (q == 38501623) else (q == 38502522)) else (if q < 38748674 then (q == 38730084) else (if q < 38767375 then (q == 38748674) else (q == 38767375)))) else (if q < 38876692 then (if q < 38825963 then (q == 38797794) else (q == 38825963)) else (if q < 38884229 then (q == 38876692) else (if q < 38995872 then (q == 38884229) else (q == 38995872))))) else (if q < 39325468 then (if q < 39063225 then (if q < 39060615 then (q == 39060037) else (q == 39060615)) else (if q < 39165035 then (q == 39063225) else (if q < 39316856 then (q == 39165035) else (q == 39316856)))) else (if q < 39496209 then (if q < 39406208 then (q == 39325468) else (if q < 39495566 then (q == 39406208) else (q == 39495566))) else (if q < 39514011 then (q == 39496209) else (if q < 39514910 then (q == 39514011) else (q == 39514910)))))) else (if q < 40245711 then (if q < 39912570 then (if q < 39745374 then (if q < 39684109 then (q == 39516913) else (q == 39684109)) else (if q < 39844542 then (q == 39745374) else (if q < 39896617 then (q == 39844542) else (q == 39896617)))) else (if q < 39968381 then (if q < 39949540 then (q == 39912570) else (q == 39949540)) else (if q < 40073003 then (q == 39968381) else (if q < 40243101 then (q == 40073003) else (q == 40243101))))) else (if q < 40507954 then (if q < 40329244 then (if q < 40264448 then (q == 40245711) else (q == 40264448)) else (if q < 40332146 then (q == 40329244) else (if q < 40499342 then (q == 40332146) else (q == 40499342)))) else (if q < 40529301 then (if q < 40526474 then (q == 40507954) else (if q < 40526691 then (q == 40526474) else (q == 40526691))) else (if q < 40696497 then (q == 40529301) else (if q < 40697075 then (q == 40696497) else (q == 40697075))))))))) else (if q < 48041572 then (if q < 43727886 then (if q < 42141804 then (if q < 41511730 then (if q < 41255489 then (if q < 41027028 then (if q < 40961928 then (q == 40959318) else (q == 40961928)) else (if q < 41079681 then (q == 41027028) else (if q < 41132026 then (q == 41079681) else (q == 41132026)))) else (if q < 41292459 then (if q < 41276836 then (q == 41255489) else (q == 41276836)) else (if q < 41344534 then (q == 41292459) else (if q < 41373199 then (q == 41344534) else (q == 41373199))))) else (if q < 41863608 then (if q < 41708960 then (if q < 41597820 then (q == 41511730) else (q == 41597820)) else (if q < 41709463 then (q == 41708960) else (if q < 41712365 then (q == 41709463) else (q == 41712365)))) else (if q < 41974608 then (if q < 41879561 then (q == 41863608) else (if q < 41931292 then (q == 41879561) else (q == 41931292))) else (if q < 42039994 then (q == 41974608) else (if q < 42092069 then (q == 42039994) else (q == 42092069)))))) else (if q < 42891949 then (if q < 42610500 then (if q < 42279969 then (if q < 42144414 then (q == 42141804) else (q == 42144414)) else (if q < 42296235 then (q == 42279969) else (if q < 42474945 then (q == 42296235) else (q == 42474945)))) else (if q < 42722143 then (if q < 42613110 then (q == 42610500) else (q == 42613110)) else (if q < 42724753 then (q == 42722143) else (if q < 42780306 then (q == 42724753) else (q == 42780306))))) else (if q < 43222480 then (if q < 43043127 then (if q < 42978384 then (q == 42891949) else (q == 42978384)) else (if q < 43045737 then (q == 43043127) else (if q < 43113778 then (q == 43045737) else (q == 43113778)))) else (if q < 43388814 then (if q < 43311525 then (q == 43222480) else (if q < 43360645 then (q == 43311525) else (q == 43360645))) else (if q < 43478721 then (q == 43388814) else (if q < 43622888 then (q == 43478721) else (q == 43622888))))))) else (if q < 45987539 then (if q < 44805952 then (if q < 44225613 then (if q < 44055515 then (if q < 43793272 then (q == 43727886) else (q == 43793272)) else (if q < 44058417 then (q == 44055515) else (if q < 44059060 then (q == 44058417) else (q == 44059060)))) else (if q < 44246960 then (if q < 44228223 then (q == 44225613) else (q == 44228223)) else (if q < 44475421 then (q == 44246960) else (if q < 44805053 then (q == 44475421) else (q == 44805053))))) else (if q < 45238001 then (if q < 44975758 then (if q < 44808562 then (q == 44805952) else (q == 44808562)) else (if q < 45062193 then (q == 44975758) else (if q < 45070805 then (q == 45062193) else (q == 45070805)))) else (if q < 45694877 then (if q < 45259348 then (q == 45238001) else (if q < 45589879 then (q == 45259348) else (q == 45589879))) else (if q < 45817441 then (q == 45694877) else (if q < 45818340 then (q == 45817441) else (q == 45818340)))))) else (if q < 47037796 then (if q < 46442412 then (if q < 46074581 then (if q < 46022506 then (q == 45987539) else (q == 46022506)) else (if q < 46252970 then (q == 46074581) else (if q < 46271811 then (q == 46252970) else (q == 46271811)))) else (if q < 46707265 then (if q < 46704655 then (q == 46442412) else (q == 46704655)) else (if q < 46999927 then (q == 46707265) else (if q < 47000505 then (q == 46999927) else (q == 47000505))))) else (if q < 47454800 then (if q < 47265358 then (if q < 47204992 then (q == 47037796) else (q == 47204992)) else (if q < 47343157 then (q == 47265358) else (if q < 47435456 then (q == 47343157) else (q == 47435456)))) else (if q < 47785331 then (if q < 47676629 then (q == 47454800) else (if q < 47784432 then (q == 47676629) else (q == 47784432))) else (if q < 47901250 then (q == 47785331) else (if q < 48012893 then (q == 47901250) else (q == 48012893)))))))) else (if q < 53511032 then (if q < 50983017 then (if q < 49349167 then (if q < 48791074 then (if q < 48447844 then (if q < 48182991 then (q == 48041572) else (q == 48182991)) else (if q < 48599665 then (q == 48447844) else (if q < 48788464 then (q == 48599665) else (q == 48788464)))) else (if q < 49083736 then (if q < 48966918 then (q == 48791074) else (q == 48966918)) else (if q < 49195379 then (q == 49083736) else (if q < 49232349 then (q == 49195379) else (q == 49232349))))) else (if q < 49979884 then (if q < 49782151 then (if q < 49538609 then (q == 49349167) else (q == 49538609)) else (if q < 49800852 then (q == 49782151) else (if q < 49868241 then (q == 49800852) else (q == 49868241)))) else (if q < 50531653 then (if q < 50096702 then (q == 49979884) else (if q < 50414835 then (q == 50096702) else (q == 50414835))) else (if q < 50550390 then (q == 50531653) else (if q < 50880629 then (q == 50550390) else (q == 50880629)))))) else (if q < 52063693 then (if q < 51562778 then (if q < 51162370 then (if q < 51050727 then (q == 50983017) else (q == 51050727)) else (if q < 51279188 then (q == 51162370) else (if q < 51316158 then (q == 51279188) else (q == 51316158)))) else (if q < 51995405 then (if q < 51767843 then (q == 51562778) else (q == 51767843)) else (if q < 51998307 then (q == 51995405) else (if q < 52063115 then (q == 51998307) else (q == 52063115))))) else (if q < 52745842 then (if q < 52325936 then (if q < 52165503 then (q == 52063693) else (q == 52165503)) else (if q < 52328546 then (q == 52325936) else (if q < 52498644 then (q == 52328546) else (q == 52498644)))) else (if q < 53177891 then (if q < 53010695 then (q == 52745842) else (if q < 53076081 then (q == 53010695) else (q == 53076081))) else (if q < 53246179 then (q == 53177891) else (if q < 53508422 then (q == 53246179) else (q == 53508422))))))) else (if q < 57740742 then (if q < 55144882 then (if q < 54079214 then (if q < 53646587 then (if q < 53529769 then (q == 53511032) else (q == 53529769)) else (if q < 53758230 then (q == 53646587) else (if q < 53962396 then (q == 53758230) else (q == 53962396)))) else (if q < 54345002 then (if q < 54258567 then (q == 54079214) else (q == 54258567)) else (if q < 54977686 then (q == 54345002) else (if q < 55094504 then (q == 54977686) else (q == 55094504))))) else (if q < 56046205 then (if q < 55613578 then (if q < 55261700 then (q == 55144882) else (q == 55261700)) else (if q < 55725221 then (q == 55613578) else (if q < 55842039 then (q == 55725221) else (q == 55842039)))) else (if q < 57058593 then (if q < 56625966 then (q == 56046205) else (if q < 56728354 then (q == 56625966) else (q == 56728354))) else (if q < 57061495 then (q == 57058593) else (if q < 57228691 then (q == 57061495) else (q == 57228691)))))) else (if q < 62349635 then (if q < 58821418 then (if q < 58071273 then (if q < 57809030 then (q == 57740742) else (q == 57809030)) else (if q < 58073883 then (q == 58071273) else (if q < 58241079 then (q == 58073883) else (q == 58241079)))) else (if q < 60265826 then (if q < 59707733 then (q == 58821418) else (if q < 59824551 then (q == 59707733) else (q == 59824551))) else (if q < 61448312 then (q == 60265826) else (if q < 61791542 then (q == 61448312) else (q == 61791542))))) else (if q < 65329014 then (if q < 63362023 then (if q < 62803930 then (q == 62349635) else (q == 62803930)) else (if q < 63532121 then (q == 63362023) else (if q < 64544509 then (q == 63532121) else (q == 64544509)))) else (if q < 68094972 then (if q < 66011163 then (q == 65329014) else (if q < 66511500 then (q == 66011163) else (q == 66511500))) else (if q < 69107360 then (q == 68094972) else (if q < 71074351 then (q == 69107360) else (q == 71074351))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 243357760 32617290 hit5) (upCost.drop 0) 5 71046433 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 33) 3 71074351 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 33) 2 48685062 22389289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 32) 3 71074351 0 = false := by
  change scan (hit5) (22389289 :: downCost.drop 33) 3 71074351 0 = false
  exact scan_reassemble (hit5) 22389289 (downCost.drop 33) 3 71074351 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 32) 2 48706981 22367370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 31) 3 71074351 0 = false := by
  change scan (hit5) (22367370 :: downCost.drop 32) 3 71074351 0 = false
  exact scan_reassemble (hit5) 22367370 (downCost.drop 32) 3 71074351 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 31) 2 48719425 22354926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 30) 3 71074351 0 = false := by
  change scan (hit5) (22354926 :: downCost.drop 31) 3 71074351 0 = false
  exact scan_reassemble (hit5) 22354926 (downCost.drop 31) 3 71074351 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 30) 2 48763391 22310960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 29) 3 71074351 0 = false := by
  change scan (hit5) (22310960 :: downCost.drop 30) 3 71074351 0 = false
  exact scan_reassemble (hit5) 22310960 (downCost.drop 30) 3 71074351 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 29) 2 48798842 22275509 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 28) 3 71074351 0 = false := by
  change scan (hit5) (22275509 :: downCost.drop 29) 3 71074351 0 = false
  exact scan_reassemble (hit5) 22275509 (downCost.drop 29) 3 71074351 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 28) 2 48862525 22211826 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 27) 3 71074351 0 = false := by
  change scan (hit5) (22211826 :: downCost.drop 28) 3 71074351 0 = false
  exact scan_reassemble (hit5) 22211826 (downCost.drop 28) 3 71074351 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 27) 2 48969971 22104380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 26) 3 71074351 0 = false := by
  change scan (hit5) (22104380 :: downCost.drop 27) 3 71074351 0 = false
  exact scan_reassemble (hit5) 22104380 (downCost.drop 27) 3 71074351 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 26) 2 49034684 22039667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 25) 3 71074351 0 = false := by
  change scan (hit5) (22039667 :: downCost.drop 26) 3 71074351 0 = false
  exact scan_reassemble (hit5) 22039667 (downCost.drop 26) 3 71074351 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 25) 2 49070061 22004290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 24) 3 71074351 0 = false := by
  change scan (hit5) (22004290 :: downCost.drop 25) 3 71074351 0 = false
  exact scan_reassemble (hit5) 22004290 (downCost.drop 25) 3 71074351 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 24) 2 49147264 21927087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 23) 3 71074351 0 = false := by
  change scan (hit5) (21927087 :: downCost.drop 24) 3 71074351 0 = false
  exact scan_reassemble (hit5) 21927087 (downCost.drop 24) 3 71074351 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 23) 2 49189258 21885093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 22) 3 71074351 0 = false := by
  change scan (hit5) (21885093 :: downCost.drop 23) 3 71074351 0 = false
  exact scan_reassemble (hit5) 21885093 (downCost.drop 23) 3 71074351 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 22) 2 49280463 21793888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 21) 3 71074351 0 = false := by
  change scan (hit5) (21793888 :: downCost.drop 22) 3 71074351 0 = false
  exact scan_reassemble (hit5) 21793888 (downCost.drop 22) 3 71074351 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 21) 2 49685035 21389316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 20) 3 71074351 0 = false := by
  change scan (hit5) (21389316 :: downCost.drop 21) 3 71074351 0 = false
  exact scan_reassemble (hit5) 21389316 (downCost.drop 21) 3 71074351 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 20) 2 49828182 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 19) 3 71074351 0 = false := by
  change scan (hit5) (21246169 :: downCost.drop 20) 3 71074351 0 = false
  exact scan_reassemble (hit5) 21246169 (downCost.drop 20) 3 71074351 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 19) 2 50068913 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 18) 3 71074351 0 = false := by
  change scan (hit5) (21005438 :: downCost.drop 19) 3 71074351 0 = false
  exact scan_reassemble (hit5) 21005438 (downCost.drop 19) 3 71074351 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 18) 2 50156520 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 17) 3 71074351 0 = false := by
  change scan (hit5) (20917831 :: downCost.drop 18) 3 71074351 0 = false
  exact scan_reassemble (hit5) 20917831 (downCost.drop 18) 3 71074351 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 17) 2 50654784 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 16) 3 71074351 0 = false := by
  change scan (hit5) (20419567 :: downCost.drop 17) 3 71074351 0 = false
  exact scan_reassemble (hit5) 20419567 (downCost.drop 17) 3 71074351 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 16) 2 50767289 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 15) 3 71074351 0 = false := by
  change scan (hit5) (20307062 :: downCost.drop 16) 3 71074351 0 = false
  exact scan_reassemble (hit5) 20307062 (downCost.drop 16) 3 71074351 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 15) 2 51132654 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 14) 3 71074351 0 = false := by
  change scan (hit5) (19941697 :: downCost.drop 15) 3 71074351 0 = false
  exact scan_reassemble (hit5) 19941697 (downCost.drop 15) 3 71074351 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 14) 2 51542398 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 13) 3 71074351 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 3 71074351 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 3 71074351 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 14) 2 51841917 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 14) 1 32309964 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 13) 2 51841917 19232434 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 51841917 19232434 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 51841917 19232434
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 12) 3 71074351 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 3 71074351 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 3 71074351 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 14) 2 52333370 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 14) 1 32801417 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 13) 2 52333370 18740981 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 52333370 18740981 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 52333370 18740981
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 13) 1 33100936 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 12) 2 52333370 18740981 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 52333370 18740981 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 52333370 18740981
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 11) 3 71074351 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 3 71074351 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 3 71074351 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 14) 2 52878706 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 14) 1 33346753 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 13) 2 52878706 18195645 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 52878706 18195645 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 52878706 18195645
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 13) 1 33646272 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 12) 2 52878706 18195645 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 52878706 18195645 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 52878706 18195645
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 12) 1 34137725 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 11) 2 52878706 18195645 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 52878706 18195645 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 52878706 18195645
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 10) 3 71074351 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 3 71074351 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 3 71074351 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 14) 2 53073112 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 14) 1 33541159 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 13) 2 53073112 18001239 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 53073112 18001239 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 53073112 18001239
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 13) 1 33840678 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 12) 2 53073112 18001239 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 53073112 18001239 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 53073112 18001239
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 12) 1 34332131 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 11) 2 53073112 18001239 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 53073112 18001239 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 53073112 18001239
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 11) 1 34877467 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 10) 2 53073112 18001239 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 53073112 18001239 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 53073112 18001239
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 9) 3 71074351 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 3 71074351 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 3 71074351 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 14) 2 54146363 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 14) 1 34614410 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 13) 2 54146363 16927988 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 54146363 16927988 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 54146363 16927988
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 13) 1 34913929 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 12) 2 54146363 16927988 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 54146363 16927988 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 54146363 16927988
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 12) 1 35405382 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 11) 2 54146363 16927988 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 54146363 16927988 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 54146363 16927988
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 11) 1 35950718 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 10) 2 54146363 16927988 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 54146363 16927988 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 54146363 16927988
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 10) 1 36145124 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 9) 2 54146363 16927988 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 54146363 16927988 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 54146363 16927988
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 8) 3 71074351 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 3 71074351 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 3 71074351 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 14) 2 54382299 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 14) 1 34850346 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 13) 2 54382299 16692052 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 54382299 16692052 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 54382299 16692052
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 13) 1 35149865 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 12) 2 54382299 16692052 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 54382299 16692052 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 54382299 16692052
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 12) 1 35641318 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 11) 2 54382299 16692052 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 54382299 16692052 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 54382299 16692052
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 11) 1 36186654 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 10) 2 54382299 16692052 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 54382299 16692052 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 54382299 16692052
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 10) 1 36381060 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 9) 2 54382299 16692052 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 54382299 16692052 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 54382299 16692052
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 9) 1 37454311 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 8) 2 54382299 16692052 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 54382299 16692052 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 54382299 16692052
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 7) 3 71074351 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 3 71074351 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 3 71074351 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 14) 2 54876676 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 14) 1 35344723 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 13) 2 54876676 16197675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 54876676 16197675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 54876676 16197675
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 13) 1 35644242 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 12) 2 54876676 16197675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 54876676 16197675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 54876676 16197675
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 12) 1 36135695 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 11) 2 54876676 16197675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 54876676 16197675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 54876676 16197675
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 11) 1 36681031 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 10) 2 54876676 16197675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 54876676 16197675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 54876676 16197675
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 10) 1 36875437 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 9) 2 54876676 16197675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 54876676 16197675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 54876676 16197675
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 9) 1 37948688 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 8) 2 54876676 16197675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 54876676 16197675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 54876676 16197675
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 8) 1 38184624 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 7) 2 54876676 16197675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 54876676 16197675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 54876676 16197675
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 6) 3 71074351 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 3 71074351 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 3 71074351 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 14) 2 55135429 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 14) 1 35603476 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 13) 2 55135429 15938922 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 55135429 15938922 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 55135429 15938922
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 13) 1 35902995 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 12) 2 55135429 15938922 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 55135429 15938922 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 55135429 15938922
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 12) 1 36394448 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 11) 2 55135429 15938922 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 55135429 15938922 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 55135429 15938922
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 11) 1 36939784 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 10) 2 55135429 15938922 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 55135429 15938922 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 55135429 15938922
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 10) 1 37134190 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 9) 2 55135429 15938922 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 55135429 15938922 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 55135429 15938922
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 9) 1 38207441 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 8) 2 55135429 15938922 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 55135429 15938922 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 55135429 15938922
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 8) 1 38443377 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 7) 2 55135429 15938922 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 55135429 15938922 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 55135429 15938922
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 7) 1 38937754 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 6) 2 55135429 15938922 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 55135429 15938922 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 55135429 15938922
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 5) 3 71074351 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 3 71074351 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 3 71074351 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 14) 2 56859930 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 14) 1 37327977 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 13) 2 56859930 14214421 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 56859930 14214421 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 56859930 14214421
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 13) 1 37627496 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 12) 2 56859930 14214421 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 56859930 14214421 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 56859930 14214421
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 12) 1 38118949 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 11) 2 56859930 14214421 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 56859930 14214421 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 56859930 14214421
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 11) 1 38664285 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 10) 2 56859930 14214421 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 56859930 14214421 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 56859930 14214421
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 10) 1 38858691 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 9) 2 56859930 14214421 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 56859930 14214421 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 56859930 14214421
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 9) 1 39931942 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 8) 2 56859930 14214421 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 56859930 14214421 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 56859930 14214421
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 8) 1 40167878 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 7) 2 56859930 14214421 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 56859930 14214421 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 56859930 14214421
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 7) 1 40662255 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 6) 2 56859930 14214421 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 56859930 14214421 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 56859930 14214421
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 6) 1 40921008 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 5) 2 56859930 14214421 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 56859930 14214421 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 56859930 14214421
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 4) 3 71074351 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 3 71074351 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 3 71074351 0
    (by decide) (by decide) down5Chunk128 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 14) 2 58905155 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 14) 1 39373202 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 13) 2 58905155 12169196 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 58905155 12169196 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 58905155 12169196
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 13) 1 39672721 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 12) 2 58905155 12169196 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 58905155 12169196 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 58905155 12169196
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 12) 1 40164174 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 11) 2 58905155 12169196 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 58905155 12169196 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 58905155 12169196
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 11) 1 40709510 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 10) 2 58905155 12169196 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 58905155 12169196 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 58905155 12169196
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 10) 1 40903916 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 9) 2 58905155 12169196 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 58905155 12169196 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 58905155 12169196
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 9) 1 41977167 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 8) 2 58905155 12169196 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 58905155 12169196 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 58905155 12169196
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 8) 1 42213103 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 7) 2 58905155 12169196 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 58905155 12169196 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 58905155 12169196
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 7) 1 42707480 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 6) 2 58905155 12169196 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 58905155 12169196 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 58905155 12169196
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 6) 1 42966233 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 5) 2 58905155 12169196 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 58905155 12169196 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 58905155 12169196
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 5) 1 44690734 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 4) 2 58905155 12169196 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 58905155 12169196 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 58905155 12169196
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 3) 3 71074351 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 3 71074351 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 3 71074351 0
    (by decide) (by decide) down5Chunk148 down5Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 14) 2 59664590 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 14) 1 40132637 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 13) 2 59664590 11409761 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 59664590 11409761 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 59664590 11409761
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 13) 1 40432156 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 12) 2 59664590 11409761 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 59664590 11409761 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 59664590 11409761
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 12) 1 40923609 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 11) 2 59664590 11409761 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 59664590 11409761 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 59664590 11409761
    (by decide) (by decide) down5Chunk175 down5Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 11) 1 41468945 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 10) 2 59664590 11409761 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 59664590 11409761 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 59664590 11409761
    (by decide) (by decide) down5Chunk177 down5Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 10) 1 41663351 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 9) 2 59664590 11409761 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 59664590 11409761 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 59664590 11409761
    (by decide) (by decide) down5Chunk179 down5Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan (hit5) (downCost.drop 9) 1 42736602 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan (hit5) (downCost.drop 8) 2 59664590 11409761 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 59664590 11409761 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 59664590 11409761
    (by decide) (by decide) down5Chunk181 down5Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan (hit5) (downCost.drop 8) 1 42972538 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan (hit5) (downCost.drop 7) 2 59664590 11409761 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 59664590 11409761 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 59664590 11409761
    (by decide) (by decide) down5Chunk183 down5Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan (hit5) (downCost.drop 7) 1 43466915 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan (hit5) (downCost.drop 6) 2 59664590 11409761 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 59664590 11409761 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 59664590 11409761
    (by decide) (by decide) down5Chunk185 down5Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk188 : scan (hit5) (downCost.drop 6) 1 43725668 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk189 : scan (hit5) (downCost.drop 5) 2 59664590 11409761 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 59664590 11409761 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 59664590 11409761
    (by decide) (by decide) down5Chunk187 down5Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk190 : scan (hit5) (downCost.drop 5) 1 45450169 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk191 : scan (hit5) (downCost.drop 4) 2 59664590 11409761 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 59664590 11409761 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 59664590 11409761
    (by decide) (by decide) down5Chunk189 down5Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk192 : scan (hit5) (downCost.drop 4) 1 47495394 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk193 : scan (hit5) (downCost.drop 3) 2 59664590 11409761 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 2 59664590 11409761 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 2 59664590 11409761
    (by decide) (by decide) down5Chunk191 down5Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk194 : scan (hit5) (downCost.drop 2) 3 71074351 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 3 71074351 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 3 71074351 0
    (by decide) (by decide) down5Chunk170 down5Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk195 : scan (hit5) (downCost.drop 14) 2 60059676 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk196 : scan (hit5) (downCost.drop 14) 1 40527723 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk197 : scan (hit5) (downCost.drop 13) 2 60059676 11014675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 60059676 11014675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 60059676 11014675
    (by decide) (by decide) down5Chunk195 down5Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk198 : scan (hit5) (downCost.drop 13) 1 40827242 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk199 : scan (hit5) (downCost.drop 12) 2 60059676 11014675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 60059676 11014675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 60059676 11014675
    (by decide) (by decide) down5Chunk197 down5Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk200 : scan (hit5) (downCost.drop 12) 1 41318695 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk201 : scan (hit5) (downCost.drop 11) 2 60059676 11014675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 60059676 11014675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 60059676 11014675
    (by decide) (by decide) down5Chunk199 down5Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk202 : scan (hit5) (downCost.drop 11) 1 41864031 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk203 : scan (hit5) (downCost.drop 10) 2 60059676 11014675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 60059676 11014675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 60059676 11014675
    (by decide) (by decide) down5Chunk201 down5Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk204 : scan (hit5) (downCost.drop 10) 1 42058437 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk205 : scan (hit5) (downCost.drop 9) 2 60059676 11014675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 60059676 11014675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 60059676 11014675
    (by decide) (by decide) down5Chunk203 down5Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk206 : scan (hit5) (downCost.drop 9) 1 43131688 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk207 : scan (hit5) (downCost.drop 8) 2 60059676 11014675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 60059676 11014675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 60059676 11014675
    (by decide) (by decide) down5Chunk205 down5Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk208 : scan (hit5) (downCost.drop 8) 1 43367624 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk209 : scan (hit5) (downCost.drop 7) 2 60059676 11014675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 60059676 11014675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 60059676 11014675
    (by decide) (by decide) down5Chunk207 down5Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk210 : scan (hit5) (downCost.drop 7) 1 43862001 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk211 : scan (hit5) (downCost.drop 6) 2 60059676 11014675 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 60059676 11014675 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 60059676 11014675
    (by decide) (by decide) down5Chunk209 down5Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk212 : scan (hit5) (downCost.drop 6) 1 44120754 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk213 : scan (hit5) (downCost.drop 5) 2 60059676 11014675 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 60059676 11014675 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 60059676 11014675
    (by decide) (by decide) down5Chunk211 down5Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk214 : scan (hit5) (downCost.drop 5) 1 45845255 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk215 : scan (hit5) (downCost.drop 4) 2 60059676 11014675 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 60059676 11014675 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 60059676 11014675
    (by decide) (by decide) down5Chunk213 down5Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk216 : scan (hit5) (downCost.drop 4) 1 47890480 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk217 : scan (hit5) (downCost.drop 3) 2 60059676 11014675 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 2 60059676 11014675 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 2 60059676 11014675
    (by decide) (by decide) down5Chunk215 down5Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk218 : scan (hit5) (downCost.drop 3) 1 48649915 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk219 : scan (hit5) (downCost.drop 2) 2 60059676 11014675 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 2 60059676 11014675 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 2 60059676 11014675
    (by decide) (by decide) down5Chunk217 down5Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk220 : scan (hit5) (downCost.drop 1) 3 71074351 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 2) 3 71074351 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 2) 3 71074351 0
    (by decide) (by decide) down5Chunk194 down5Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk221 : scan (hit5) (downCost.drop 14) 2 60881497 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk222 : scan (hit5) (downCost.drop 14) 1 41349544 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk223 : scan (hit5) (downCost.drop 13) 2 60881497 10192854 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 60881497 10192854 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 60881497 10192854
    (by decide) (by decide) down5Chunk221 down5Chunk222

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk224 : scan (hit5) (downCost.drop 13) 1 41649063 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk225 : scan (hit5) (downCost.drop 12) 2 60881497 10192854 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 60881497 10192854 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 60881497 10192854
    (by decide) (by decide) down5Chunk223 down5Chunk224

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk226 : scan (hit5) (downCost.drop 12) 1 42140516 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk227 : scan (hit5) (downCost.drop 11) 2 60881497 10192854 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 60881497 10192854 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 60881497 10192854
    (by decide) (by decide) down5Chunk225 down5Chunk226

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk228 : scan (hit5) (downCost.drop 11) 1 42685852 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk229 : scan (hit5) (downCost.drop 10) 2 60881497 10192854 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 60881497 10192854 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 60881497 10192854
    (by decide) (by decide) down5Chunk227 down5Chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk230 : scan (hit5) (downCost.drop 10) 1 42880258 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk231 : scan (hit5) (downCost.drop 9) 2 60881497 10192854 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 60881497 10192854 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 60881497 10192854
    (by decide) (by decide) down5Chunk229 down5Chunk230

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk232 : scan (hit5) (downCost.drop 9) 1 43953509 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk233 : scan (hit5) (downCost.drop 8) 2 60881497 10192854 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 60881497 10192854 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 60881497 10192854
    (by decide) (by decide) down5Chunk231 down5Chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk234 : scan (hit5) (downCost.drop 8) 1 44189445 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk235 : scan (hit5) (downCost.drop 7) 2 60881497 10192854 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 60881497 10192854 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 60881497 10192854
    (by decide) (by decide) down5Chunk233 down5Chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk236 : scan (hit5) (downCost.drop 7) 1 44683822 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk237 : scan (hit5) (downCost.drop 6) 2 60881497 10192854 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 60881497 10192854 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 60881497 10192854
    (by decide) (by decide) down5Chunk235 down5Chunk236

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk238 : scan (hit5) (downCost.drop 6) 1 44942575 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk239 : scan (hit5) (downCost.drop 5) 2 60881497 10192854 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 60881497 10192854 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 60881497 10192854
    (by decide) (by decide) down5Chunk237 down5Chunk238

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk240 : scan (hit5) (downCost.drop 5) 1 46667076 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk241 : scan (hit5) (downCost.drop 4) 2 60881497 10192854 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 60881497 10192854 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 60881497 10192854
    (by decide) (by decide) down5Chunk239 down5Chunk240

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk242 : scan (hit5) (downCost.drop 4) 1 48712301 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk243 : scan (hit5) (downCost.drop 3) 2 60881497 10192854 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 2 60881497 10192854 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 2 60881497 10192854
    (by decide) (by decide) down5Chunk241 down5Chunk242

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk244 : scan (hit5) (downCost.drop 3) 1 49471736 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk245 : scan (hit5) (downCost.drop 2) 2 60881497 10192854 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 2 60881497 10192854 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 2 60881497 10192854
    (by decide) (by decide) down5Chunk243 down5Chunk244

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk246 : scan (hit5) (downCost.drop 2) 1 49866822 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk247 : scan (hit5) (downCost.drop 1) 2 60881497 10192854 = false := by
  change scan (hit5) (11014675 :: downCost.drop 2) 2 60881497 10192854 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 2) 2 60881497 10192854
    (by decide) (by decide) down5Chunk245 down5Chunk246

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 71074351 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 1) 3 71074351 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 1) 3 71074351 0
    (by decide) (by decide) down5Chunk220 down5Chunk247

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 243357760 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 243357760 103663723 3 5 32617290 32589372 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H4 := SparseExchangePoints.answer
