import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1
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



private def downCost : List ℕ := [11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 250076143+96945340 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 44844395 then (if q < 41066049 then (if q < 39356198 then (if q < 38540965 then (if q < 38257375 then (if q < 38087569 then (q == 38086670) else (if q < 38090179 then (q == 38087569) else (q == 38090179))) else (if q < 38352422 then (if q < 38343810 then (q == 38257375) else (q == 38343810)) else (if q < 38519618 then (q == 38352422) else (q == 38519618)))) else (if q < 39099058 then (if q < 38871496 then (q == 38540965) else (if q < 38976494 then (q == 38871496) else (q == 38976494))) else (if q < 39269156 then (if q < 39099957 then (q == 39099058) else (q == 39099957)) else (if q < 39304123 then (q == 39269156) else (q == 39304123))))) else (if q < 40282122 then (if q < 39724029 then (if q < 39534587 then (q == 39356198) else (if q < 39553428 then (q == 39534587) else (q == 39553428))) else (if q < 39988882 then (if q < 39986272 then (q == 39724029) else (q == 39986272)) else (if q < 40281544 then (q == 39988882) else (q == 40281544)))) else (if q < 40624774 then (if q < 40486609 then (if q < 40319413 then (q == 40282122) else (q == 40319413)) else (if q < 40546975 then (q == 40486609) else (q == 40546975))) else (if q < 40736417 then (if q < 40717073 then (q == 40624774) else (q == 40717073)) else (if q < 40958246 then (q == 40736417) else (q == 40958246)))))) else (if q < 42820226 then (if q < 41881282 then (if q < 41294510 then (if q < 41066948 then (q == 41066049) else (if q < 41182867 then (q == 41066948) else (q == 41182867))) else (if q < 41464608 then (if q < 41323189 then (q == 41294510) else (q == 41323189)) else (if q < 41729461 then (q == 41464608) else (q == 41729461)))) else (if q < 42365353 then (if q < 42072691 then (if q < 42070081 then (q == 41881282) else (q == 42070081)) else (if q < 42248535 then (q == 42072691) else (q == 42248535))) else (if q < 42513966 then (if q < 42476996 then (q == 42365353) else (q == 42476996)) else (if q < 42630784 then (q == 42513966) else (q == 42630784))))) else (if q < 43813270 then (if q < 43149858 then (if q < 43063768 then (q == 42820226) else (if q < 43082469 then (q == 43063768) else (q == 43082469))) else (if q < 43378319 then (if q < 43261501 then (q == 43149858) else (q == 43261501)) else (if q < 43696452 then (q == 43378319) else (q == 43696452)))) else (if q < 44332344 then (if q < 44162246 then (if q < 43832007 then (q == 43813270) else (q == 43832007)) else (if q < 44264634 then (q == 44162246) else (q == 44264634))) else (if q < 44560805 then (if q < 44443987 then (q == 44332344) else (q == 44443987)) else (if q < 44597775 then (q == 44560805) else (q == 44597775))))))) else (if q < 49006838 then (if q < 46527796 then (if q < 45607553 then (if q < 45279924 then (if q < 45049460 then (q == 44844395) else (if q < 45277022 then (q == 45049460) else (q == 45277022))) else (if q < 45345310 then (if q < 45344732 then (q == 45279924) else (q == 45344732)) else (if q < 45447120 then (q == 45345310) else (q == 45447120)))) else (if q < 46027459 then (if q < 45610163 then (q == 45607553) else (if q < 45780261 then (q == 45610163) else (q == 45780261))) else (if q < 46357698 then (if q < 46292312 then (q == 46027459) else (q == 46292312)) else (if q < 46459508 then (q == 46357698) else (q == 46459508))))) else (if q < 47360831 then (if q < 46811386 then (if q < 46790039 then (q == 46527796) else (if q < 46792649 then (q == 46790039) else (q == 46792649))) else (if q < 47039847 then (if q < 46928204 then (q == 46811386) else (q == 46928204)) else (if q < 47244013 then (q == 47039847) else (q == 47244013)))) else (if q < 48376121 then (if q < 47626619 then (if q < 47540184 then (q == 47360831) else (q == 47540184)) else (if q < 48259303 then (q == 47626619) else (q == 48259303))) else (if q < 48543317 then (if q < 48426499 then (q == 48376121) else (q == 48426499)) else (if q < 48895195 then (q == 48543317) else (q == 48895195)))))) else (if q < 53106168 then (if q < 50510308 then (if q < 49907583 then (if q < 49123656 then (q == 49006838) else (if q < 49327822 then (q == 49123656) else (q == 49327822))) else (if q < 50340210 then (if q < 50009971 then (q == 49907583) else (q == 50009971)) else (if q < 50343112 then (q == 50340210) else (q == 50343112)))) else (if q < 51355500 then (if q < 51090647 then (if q < 51022359 then (q == 50510308) else (q == 51022359)) else (if q < 51352890 then (q == 51090647) else (q == 51352890))) else (if q < 52103035 then (if q < 51522696 then (q == 51355500) else (q == 51522696)) else (if q < 52989350 then (q == 52103035) else (q == 52989350))))) else (if q < 56813738 then (if q < 55073159 then (if q < 53547443 then (q == 53106168) else (if q < 54729929 then (q == 53547443) else (q == 54729929))) else (if q < 56085547 then (if q < 55631252 then (q == 55073159) else (q == 55631252)) else (if q < 56643640 then (q == 56085547) else (q == 56643640)))) else (if q < 59793117 then (if q < 58610631 then (if q < 57826126 then (q == 56813738) else (q == 57826126)) else (if q < 59292780 then (q == 58610631) else (q == 59292780))) else (if q < 62388977 then (if q < 61376589 then (q == 59793117) else (q == 61376589)) else (if q < 64355968 then (q == 62388977) else (q == 64355968))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 250076143 37793378 hit5) (upCost.drop 0) 5 59151962 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 13) 3 64355968 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 13) 2 44414271 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 12) 3 64355968 0 = false := by
  change scan (hit5) (19941697 :: downCost.drop 13) 3 64355968 0 = false
  exact scan_reassemble (hit5) 19941697 (downCost.drop 13) 3 64355968 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 12) 2 44824015 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 11) 3 64355968 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 12) 3 64355968 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 12) 3 64355968 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 12) 2 45123534 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 12) 1 25591581 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 11) 2 45123534 19232434 = false := by
  change scan (hit5) (19531953 :: downCost.drop 12) 2 45123534 19232434 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 12) 2 45123534 19232434
    (by decide) (by decide) down5Chunk5 down5Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 10) 3 64355968 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 11) 3 64355968 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 11) 3 64355968 0
    (by decide) (by decide) down5Chunk4 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 12) 2 45614987 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 12) 1 26083034 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 11) 2 45614987 18740981 = false := by
  change scan (hit5) (19531953 :: downCost.drop 12) 2 45614987 18740981 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 12) 2 45614987 18740981
    (by decide) (by decide) down5Chunk9 down5Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 11) 1 26382553 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 10) 2 45614987 18740981 = false := by
  change scan (hit5) (19232434 :: downCost.drop 11) 2 45614987 18740981 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 11) 2 45614987 18740981
    (by decide) (by decide) down5Chunk11 down5Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 9) 3 64355968 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 10) 3 64355968 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 10) 3 64355968 0
    (by decide) (by decide) down5Chunk8 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 12) 2 46160323 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 12) 1 26628370 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 11) 2 46160323 18195645 = false := by
  change scan (hit5) (19531953 :: downCost.drop 12) 2 46160323 18195645 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 12) 2 46160323 18195645
    (by decide) (by decide) down5Chunk15 down5Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 11) 1 26927889 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 10) 2 46160323 18195645 = false := by
  change scan (hit5) (19232434 :: downCost.drop 11) 2 46160323 18195645 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 11) 2 46160323 18195645
    (by decide) (by decide) down5Chunk17 down5Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 10) 1 27419342 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 9) 2 46160323 18195645 = false := by
  change scan (hit5) (18740981 :: downCost.drop 10) 2 46160323 18195645 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 10) 2 46160323 18195645
    (by decide) (by decide) down5Chunk19 down5Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 8) 3 64355968 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 9) 3 64355968 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 9) 3 64355968 0
    (by decide) (by decide) down5Chunk14 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 12) 2 46354729 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 12) 1 26822776 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 11) 2 46354729 18001239 = false := by
  change scan (hit5) (19531953 :: downCost.drop 12) 2 46354729 18001239 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 12) 2 46354729 18001239
    (by decide) (by decide) down5Chunk23 down5Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 11) 1 27122295 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 10) 2 46354729 18001239 = false := by
  change scan (hit5) (19232434 :: downCost.drop 11) 2 46354729 18001239 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 11) 2 46354729 18001239
    (by decide) (by decide) down5Chunk25 down5Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 10) 1 27613748 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 9) 2 46354729 18001239 = false := by
  change scan (hit5) (18740981 :: downCost.drop 10) 2 46354729 18001239 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 10) 2 46354729 18001239
    (by decide) (by decide) down5Chunk27 down5Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 9) 1 28159084 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 8) 2 46354729 18001239 = false := by
  change scan (hit5) (18195645 :: downCost.drop 9) 2 46354729 18001239 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 9) 2 46354729 18001239
    (by decide) (by decide) down5Chunk29 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 7) 3 64355968 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 8) 3 64355968 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 8) 3 64355968 0
    (by decide) (by decide) down5Chunk22 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 12) 2 47427980 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 12) 1 27896027 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 11) 2 47427980 16927988 = false := by
  change scan (hit5) (19531953 :: downCost.drop 12) 2 47427980 16927988 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 12) 2 47427980 16927988
    (by decide) (by decide) down5Chunk33 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 11) 1 28195546 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 10) 2 47427980 16927988 = false := by
  change scan (hit5) (19232434 :: downCost.drop 11) 2 47427980 16927988 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 11) 2 47427980 16927988
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 10) 1 28686999 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 9) 2 47427980 16927988 = false := by
  change scan (hit5) (18740981 :: downCost.drop 10) 2 47427980 16927988 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 10) 2 47427980 16927988
    (by decide) (by decide) down5Chunk37 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 9) 1 29232335 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 8) 2 47427980 16927988 = false := by
  change scan (hit5) (18195645 :: downCost.drop 9) 2 47427980 16927988 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 9) 2 47427980 16927988
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 8) 1 29426741 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 7) 2 47427980 16927988 = false := by
  change scan (hit5) (18001239 :: downCost.drop 8) 2 47427980 16927988 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 8) 2 47427980 16927988
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 6) 3 64355968 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 7) 3 64355968 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 7) 3 64355968 0
    (by decide) (by decide) down5Chunk32 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 12) 2 47663916 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 12) 1 28131963 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 11) 2 47663916 16692052 = false := by
  change scan (hit5) (19531953 :: downCost.drop 12) 2 47663916 16692052 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 12) 2 47663916 16692052
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 11) 1 28431482 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 10) 2 47663916 16692052 = false := by
  change scan (hit5) (19232434 :: downCost.drop 11) 2 47663916 16692052 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 11) 2 47663916 16692052
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 10) 1 28922935 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 9) 2 47663916 16692052 = false := by
  change scan (hit5) (18740981 :: downCost.drop 10) 2 47663916 16692052 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 10) 2 47663916 16692052
    (by decide) (by decide) down5Chunk49 down5Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 9) 1 29468271 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 8) 2 47663916 16692052 = false := by
  change scan (hit5) (18195645 :: downCost.drop 9) 2 47663916 16692052 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 9) 2 47663916 16692052
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 8) 1 29662677 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 7) 2 47663916 16692052 = false := by
  change scan (hit5) (18001239 :: downCost.drop 8) 2 47663916 16692052 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 8) 2 47663916 16692052
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 7) 1 30735928 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 6) 2 47663916 16692052 = false := by
  change scan (hit5) (16927988 :: downCost.drop 7) 2 47663916 16692052 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 7) 2 47663916 16692052
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 5) 3 64355968 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 6) 3 64355968 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 6) 3 64355968 0
    (by decide) (by decide) down5Chunk44 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 12) 2 48158293 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 12) 1 28626340 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 11) 2 48158293 16197675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 12) 2 48158293 16197675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 12) 2 48158293 16197675
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 11) 1 28925859 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 10) 2 48158293 16197675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 11) 2 48158293 16197675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 11) 2 48158293 16197675
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 10) 1 29417312 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 9) 2 48158293 16197675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 10) 2 48158293 16197675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 10) 2 48158293 16197675
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 9) 1 29962648 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 8) 2 48158293 16197675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 9) 2 48158293 16197675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 9) 2 48158293 16197675
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 8) 1 30157054 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 7) 2 48158293 16197675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 8) 2 48158293 16197675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 8) 2 48158293 16197675
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 7) 1 31230305 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 6) 2 48158293 16197675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 7) 2 48158293 16197675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 7) 2 48158293 16197675
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 6) 1 31466241 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 5) 2 48158293 16197675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 6) 2 48158293 16197675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 6) 2 48158293 16197675
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 4) 3 64355968 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 5) 3 64355968 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 5) 3 64355968 0
    (by decide) (by decide) down5Chunk58 down5Chunk73

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 12) 2 48417046 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 12) 1 28885093 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 11) 2 48417046 15938922 = false := by
  change scan (hit5) (19531953 :: downCost.drop 12) 2 48417046 15938922 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 12) 2 48417046 15938922
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 11) 1 29184612 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 10) 2 48417046 15938922 = false := by
  change scan (hit5) (19232434 :: downCost.drop 11) 2 48417046 15938922 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 11) 2 48417046 15938922
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 10) 1 29676065 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 9) 2 48417046 15938922 = false := by
  change scan (hit5) (18740981 :: downCost.drop 10) 2 48417046 15938922 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 10) 2 48417046 15938922
    (by decide) (by decide) down5Chunk79 down5Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 9) 1 30221401 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 8) 2 48417046 15938922 = false := by
  change scan (hit5) (18195645 :: downCost.drop 9) 2 48417046 15938922 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 9) 2 48417046 15938922
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 8) 1 30415807 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 7) 2 48417046 15938922 = false := by
  change scan (hit5) (18001239 :: downCost.drop 8) 2 48417046 15938922 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 8) 2 48417046 15938922
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 7) 1 31489058 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 6) 2 48417046 15938922 = false := by
  change scan (hit5) (16927988 :: downCost.drop 7) 2 48417046 15938922 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 7) 2 48417046 15938922
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 6) 1 31724994 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 5) 2 48417046 15938922 = false := by
  change scan (hit5) (16692052 :: downCost.drop 6) 2 48417046 15938922 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 6) 2 48417046 15938922
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 5) 1 32219371 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 4) 2 48417046 15938922 = false := by
  change scan (hit5) (16197675 :: downCost.drop 5) 2 48417046 15938922 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 5) 2 48417046 15938922
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 3) 3 64355968 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 4) 3 64355968 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 4) 3 64355968 0
    (by decide) (by decide) down5Chunk74 down5Chunk91

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 12) 2 50141547 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 12) 1 30609594 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 11) 2 50141547 14214421 = false := by
  change scan (hit5) (19531953 :: downCost.drop 12) 2 50141547 14214421 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 12) 2 50141547 14214421
    (by decide) (by decide) down5Chunk93 down5Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 11) 1 30909113 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 10) 2 50141547 14214421 = false := by
  change scan (hit5) (19232434 :: downCost.drop 11) 2 50141547 14214421 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 11) 2 50141547 14214421
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 10) 1 31400566 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 9) 2 50141547 14214421 = false := by
  change scan (hit5) (18740981 :: downCost.drop 10) 2 50141547 14214421 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 10) 2 50141547 14214421
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 9) 1 31945902 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 8) 2 50141547 14214421 = false := by
  change scan (hit5) (18195645 :: downCost.drop 9) 2 50141547 14214421 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 9) 2 50141547 14214421
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 8) 1 32140308 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 7) 2 50141547 14214421 = false := by
  change scan (hit5) (18001239 :: downCost.drop 8) 2 50141547 14214421 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 8) 2 50141547 14214421
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 7) 1 33213559 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 6) 2 50141547 14214421 = false := by
  change scan (hit5) (16927988 :: downCost.drop 7) 2 50141547 14214421 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 7) 2 50141547 14214421
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 6) 1 33449495 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 5) 2 50141547 14214421 = false := by
  change scan (hit5) (16692052 :: downCost.drop 6) 2 50141547 14214421 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 6) 2 50141547 14214421
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 5) 1 33943872 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 4) 2 50141547 14214421 = false := by
  change scan (hit5) (16197675 :: downCost.drop 5) 2 50141547 14214421 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 5) 2 50141547 14214421
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 4) 1 34202625 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 3) 2 50141547 14214421 = false := by
  change scan (hit5) (15938922 :: downCost.drop 4) 2 50141547 14214421 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 4) 2 50141547 14214421
    (by decide) (by decide) down5Chunk109 down5Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 2) 3 64355968 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 3) 3 64355968 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 3) 3 64355968 0
    (by decide) (by decide) down5Chunk92 down5Chunk111

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 12) 2 52186772 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 12) 1 32654819 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 11) 2 52186772 12169196 = false := by
  change scan (hit5) (19531953 :: downCost.drop 12) 2 52186772 12169196 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 12) 2 52186772 12169196
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 11) 1 32954338 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 10) 2 52186772 12169196 = false := by
  change scan (hit5) (19232434 :: downCost.drop 11) 2 52186772 12169196 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 11) 2 52186772 12169196
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 10) 1 33445791 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 9) 2 52186772 12169196 = false := by
  change scan (hit5) (18740981 :: downCost.drop 10) 2 52186772 12169196 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 10) 2 52186772 12169196
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 9) 1 33991127 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 8) 2 52186772 12169196 = false := by
  change scan (hit5) (18195645 :: downCost.drop 9) 2 52186772 12169196 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 9) 2 52186772 12169196
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 8) 1 34185533 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 7) 2 52186772 12169196 = false := by
  change scan (hit5) (18001239 :: downCost.drop 8) 2 52186772 12169196 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 8) 2 52186772 12169196
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 7) 1 35258784 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 6) 2 52186772 12169196 = false := by
  change scan (hit5) (16927988 :: downCost.drop 7) 2 52186772 12169196 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 7) 2 52186772 12169196
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 6) 1 35494720 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 5) 2 52186772 12169196 = false := by
  change scan (hit5) (16692052 :: downCost.drop 6) 2 52186772 12169196 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 6) 2 52186772 12169196
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 5) 1 35989097 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 4) 2 52186772 12169196 = false := by
  change scan (hit5) (16197675 :: downCost.drop 5) 2 52186772 12169196 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 5) 2 52186772 12169196
    (by decide) (by decide) down5Chunk127 down5Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 4) 1 36247850 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 3) 2 52186772 12169196 = false := by
  change scan (hit5) (15938922 :: downCost.drop 4) 2 52186772 12169196 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 4) 2 52186772 12169196
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 3) 1 37972351 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 2) 2 52186772 12169196 = false := by
  change scan (hit5) (14214421 :: downCost.drop 3) 2 52186772 12169196 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 3) 2 52186772 12169196
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 1) 3 64355968 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 2) 3 64355968 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 2) 3 64355968 0
    (by decide) (by decide) down5Chunk112 down5Chunk133

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 12) 2 52946207 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 12) 1 33414254 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 11) 2 52946207 11409761 = false := by
  change scan (hit5) (19531953 :: downCost.drop 12) 2 52946207 11409761 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 12) 2 52946207 11409761
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 11) 1 33713773 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 10) 2 52946207 11409761 = false := by
  change scan (hit5) (19232434 :: downCost.drop 11) 2 52946207 11409761 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 11) 2 52946207 11409761
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 10) 1 34205226 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 9) 2 52946207 11409761 = false := by
  change scan (hit5) (18740981 :: downCost.drop 10) 2 52946207 11409761 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 10) 2 52946207 11409761
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 9) 1 34750562 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 8) 2 52946207 11409761 = false := by
  change scan (hit5) (18195645 :: downCost.drop 9) 2 52946207 11409761 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 9) 2 52946207 11409761
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 8) 1 34944968 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 7) 2 52946207 11409761 = false := by
  change scan (hit5) (18001239 :: downCost.drop 8) 2 52946207 11409761 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 8) 2 52946207 11409761
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 7) 1 36018219 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 6) 2 52946207 11409761 = false := by
  change scan (hit5) (16927988 :: downCost.drop 7) 2 52946207 11409761 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 7) 2 52946207 11409761
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 6) 1 36254155 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 5) 2 52946207 11409761 = false := by
  change scan (hit5) (16692052 :: downCost.drop 6) 2 52946207 11409761 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 6) 2 52946207 11409761
    (by decide) (by decide) down5Chunk147 down5Chunk148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 5) 1 36748532 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 4) 2 52946207 11409761 = false := by
  change scan (hit5) (16197675 :: downCost.drop 5) 2 52946207 11409761 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 5) 2 52946207 11409761
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 4) 1 37007285 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 3) 2 52946207 11409761 = false := by
  change scan (hit5) (15938922 :: downCost.drop 4) 2 52946207 11409761 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 4) 2 52946207 11409761
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 3) 1 38731786 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 2) 2 52946207 11409761 = false := by
  change scan (hit5) (14214421 :: downCost.drop 3) 2 52946207 11409761 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 3) 2 52946207 11409761
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 2) 1 40777011 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 1) 2 52946207 11409761 = false := by
  change scan (hit5) (12169196 :: downCost.drop 2) 2 52946207 11409761 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 2) 2 52946207 11409761
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 64355968 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 1) 3 64355968 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 1) 3 64355968 0
    (by decide) (by decide) down5Chunk134 down5Chunk157

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 250076143 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 250076143 96945340 3 5 37793378 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([11409761,12169196,14214421] : List ℕ).toFinset downCost.toFinset 3 14214421 37793378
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := SparseExchangePoints.answer
