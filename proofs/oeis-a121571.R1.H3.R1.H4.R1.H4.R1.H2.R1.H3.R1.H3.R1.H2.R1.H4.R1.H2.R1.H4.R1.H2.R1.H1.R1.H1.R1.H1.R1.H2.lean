import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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



private def downCost : List ℕ := [5935227,8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private def hit6 (q : ℕ) : Bool := (if q < 30273633 then (if q < 25951955 then (if q < 24550542 then (if q < 23801040 then (if q < 23631131 then (if q < 23364868 then (if q < 23364651 then (q == 23337519) else (q == 23364651)) else (if q < 23534749 then (q == 23364868) else (if q < 23535252 then (q == 23534749) else (q == 23535252)))) else (if q < 23757081 then (if q < 23681860 then (q == 23631131) else (if q < 23689397 then (q == 23681860) else (q == 23689397))) else (if q < 23797495 then (q == 23757081) else (if q < 23800397 then (q == 23797495) else (q == 23800397))))) else (if q < 24122024 then (if q < 23917858 then (if q < 23865205 then (q == 23801040) else (if q < 23865783 then (q == 23865205) else (q == 23865783))) else (if q < 23967593 then (q == 23917858) else (if q < 23970203 then (q == 23967593) else (q == 23970203)))) else (if q < 24300734 then (if q < 24130636 then (q == 24122024) else (if q < 24211376 then (q == 24130636) else (q == 24211376))) else (if q < 24547137 then (q == 24300734) else (if q < 24547932 then (q == 24547137) else (q == 24547932)))))) else (if q < 25137314 then (if q < 24812785 then (if q < 24717738 then (if q < 24701785 then (q == 24550542) else (q == 24701785)) else (if q < 24769469 then (q == 24717738) else (if q < 24804173 then (q == 24769469) else (q == 24804173)))) else (if q < 24979981 then (if q < 24878171 then (q == 24812785) else (if q < 24939567 then (q == 24878171) else (q == 24939567))) else (if q < 25048269 then (q == 24979981) else (if q < 25134412 then (q == 25048269) else (q == 25134412))))) else (if q < 25448677 then (if q < 25313122 then (if q < 25214603 then (q == 25137314) else (if q < 25304510 then (q == 25214603) else (q == 25304510))) else (if q < 25331642 then (q == 25313122) else (if q < 25331859 then (q == 25331642) else (q == 25331859)))) else (if q < 25816561 then (if q < 25560320 then (q == 25448677) else (if q < 25764486 then (q == 25560320) else (q == 25764486))) else (if q < 25881304 then (q == 25816561) else (if q < 25884849 then (q == 25881304) else (q == 25884849))))))) else (if q < 27918946 then (if q < 26897237 then (if q < 26226991 then (if q < 26060657 then (if q < 26013791 then (q == 25951955) else (q == 26013791)) else (if q < 26147092 then (q == 26060657) else (if q < 26149702 then (q == 26147092) else (q == 26149702)))) else (if q < 26736460 then (if q < 26316898 then (q == 26226991) else (if q < 26514128 then (q == 26316898) else (q == 26514128))) else (if q < 26779776 then (q == 26736460) else (if q < 26896594 then (q == 26779776) else (q == 26896594))))) else (if q < 27527311 then (if q < 27085137 then (if q < 26946972 then (q == 26897237) else (if q < 27063790 then (q == 26946972) else (q == 27063790))) else (if q < 27415668 then (q == 27085137) else (if q < 27418609 then (q == 27415668) else (q == 27418609)))) else (if q < 27783552 then (if q < 27643230 then (q == 27527311) else (if q < 27644129 then (q == 27643230) else (q == 27644129))) else (if q < 27848295 then (q == 27783552) else (if q < 27900370 then (q == 27848295) else (q == 27900370)))))) else (if q < 29091147 then (if q < 28530444 then (if q < 28193982 then (if q < 28097600 then (q == 27918946) else (q == 28097600)) else (if q < 28341645 then (q == 28193982) else (if q < 28428056 then (q == 28341645) else (q == 28428056)))) else (if q < 28860683 then (if q < 28533054 then (q == 28530444) else (if q < 28825716 then (q == 28533054) else (q == 28825716))) else (if q < 28863585 then (q == 28860683) else (if q < 29030781 then (q == 28863585) else (q == 29030781))))) else (if q < 29610221 then (if q < 29502418 then (if q < 29109988 then (q == 29091147) else (if q < 29280589 then (q == 29109988) else (q == 29280589))) else (if q < 29524131 then (q == 29502418) else (if q < 29542832 then (q == 29524131) else (q == 29542832)))) else (if q < 29867361 then (if q < 29611120 then (q == 29610221) else (if q < 29838682 then (q == 29611120) else (q == 29838682))) else (if q < 29875973 then (q == 29867361) else (if q < 30043169 then (q == 29875973) else (q == 30043169)))))))) else (if q < 36084356 then (if q < 32988159 then (if q < 31509823 then (if q < 30792707 then (if q < 30514806 then (if q < 30425454 then (q == 30273633) else (q == 30425454)) else (if q < 30622609 then (q == 30514806) else (if q < 30623508 then (q == 30622609) else (q == 30623508)))) else (if q < 31058138 then (if q < 30879749 then (q == 30792707) else (if q < 31021168 then (q == 30879749) else (q == 31021168))) else (if q < 31076979 then (q == 31058138) else (if q < 31437842 then (q == 31076979) else (q == 31437842))))) else (if q < 32070526 then (if q < 31805095 then (if q < 31607940 then (q == 31509823) else (if q < 31626641 then (q == 31607940) else (q == 31626641))) else (if q < 31805673 then (q == 31805095) else (if q < 32067916 then (q == 31805673) else (q == 32067916)))) else (if q < 32620328 then (if q < 32240624 then (q == 32070526) else (if q < 32481797 then (q == 32240624) else (q == 32481797))) else (if q < 32706418 then (q == 32620328) else (if q < 32818061 then (q == 32706418) else (q == 32818061)))))) else (if q < 34154335 then (if q < 33593632 then (if q < 33253012 then (if q < 33250402 then (q == 32988159) else (q == 33250402)) else (if q < 33388567 then (q == 33253012) else (if q < 33404833 then (q == 33388567) else (q == 33404833)))) else (if q < 34000547 then (if q < 33821194 then (q == 33593632) else (if q < 33888904 then (q == 33821194) else (q == 33888904))) else (if q < 34086982 then (q == 34000547) else (if q < 34151725 then (q == 34086982) else (q == 34151725))))) else (if q < 35164113 then (if q < 34836484 then (if q < 34587319 then (q == 34154335) else (if q < 34606020 then (q == 34587319) else (q == 34606020))) else (if q < 34901870 then (q == 34836484) else (if q < 35003680 then (q == 34901870) else (q == 35003680)))) else (if q < 35355558 then (if q < 35334211 then (q == 35164113) else (if q < 35336821 then (q == 35334211) else (q == 35336821))) else (if q < 35584019 then (q == 35355558) else (if q < 35788185 then (q == 35584019) else (q == 35788185))))))) else (if q < 40909450 then (if q < 37815863 then (if q < 36803475 then (if q < 36346599 then (if q < 36170791 then (q == 36084356) else (q == 36170791)) else (if q < 36367946 then (q == 36346599) else (if q < 36800573 then (q == 36367946) else (q == 36800573)))) else (if q < 37183179 then (if q < 36970671 then (q == 36803475) else (if q < 37131104 then (q == 36970671) else (q == 37131104))) else (if q < 37551010 then (q == 37183179) else (if q < 37813253 then (q == 37551010) else (q == 37813253))))) else (if q < 39150170 then (if q < 38451755 then (if q < 37983059 then (q == 37815863) else (if q < 38313590 then (q == 37983059) else (q == 38313590))) else (if q < 38563398 then (q == 38451755) else (if q < 38884382 then (q == 38563398) else (q == 38884382)))) else (if q < 39899672 then (if q < 39566531 then (q == 39150170) else (if q < 39897062 then (q == 39566531) else (q == 39897062))) else (if q < 40066868 then (q == 39899672) else (if q < 40647207 then (q == 40066868) else (q == 40647207)))))) else (if q < 46253480 then (if q < 43104003 then (if q < 42091615 then (if q < 41533522 then (q == 40909450) else (q == 41533522)) else (if q < 42545910 then (q == 42091615) else (if q < 42876441 then (q == 42545910) else (q == 42876441)))) else (if q < 44629719 then (if q < 43274101 then (q == 43104003) else (if q < 44286489 then (q == 43274101) else (q == 44286489))) else (if q < 45070994 then (q == 44629719) else (if q < 45187812 then (q == 45070994) else (q == 45187812))))) else (if q < 48849340 then (if q < 47836952 then (if q < 46370298 then (q == 46253480) else (if q < 47154803 then (q == 46370298) else (q == 47154803))) else (if q < 48167191 then (q == 47836952) else (if q < 48337289 then (q == 48167191) else (q == 48337289)))) else (if q < 50933149 then (if q < 49349677 then (q == 48849340) else (if q < 50816331 then (q == 49349677) else (q == 50816331))) else (if q < 52900140 then (q == 50933149) else (if q < 53912528 then (q == 52900140) else (q == 53912528)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up6 : scan (rejectedDemand queries 244013869 23230851 hit6) (upCost.drop 0) 6 79776763 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk0 : scan (hit6) (downCost.drop 7) 3 53912528 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk1 : scan (hit6) (downCost.drop 7) 2 41743332 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk2 : scan (hit6) (downCost.drop 6) 3 53912528 0 = false := by
  change scan (hit6) (12169196 :: downCost.drop 7) 3 53912528 0 = false
  exact scan_reassemble (hit6) 12169196 (downCost.drop 7) 3 53912528 0
    (by decide) (by decide) down6Chunk0 down6Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk3 : scan (hit6) (downCost.drop 6) 2 42502767 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk4 : scan (hit6) (downCost.drop 5) 3 53912528 0 = false := by
  change scan (hit6) (11409761 :: downCost.drop 6) 3 53912528 0 = false
  exact scan_reassemble (hit6) 11409761 (downCost.drop 6) 3 53912528 0
    (by decide) (by decide) down6Chunk2 down6Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk5 : scan (hit6) (downCost.drop 5) 2 42897853 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk6 : scan (hit6) (downCost.drop 4) 3 53912528 0 = false := by
  change scan (hit6) (11014675 :: downCost.drop 5) 3 53912528 0 = false
  exact scan_reassemble (hit6) 11014675 (downCost.drop 5) 3 53912528 0
    (by decide) (by decide) down6Chunk4 down6Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk7 : scan (hit6) (downCost.drop 7) 2 43719674 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk8 : scan (hit6) (downCost.drop 7) 1 31550478 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk9 : scan (hit6) (downCost.drop 6) 2 43719674 10192854 = false := by
  change scan (hit6) (12169196 :: downCost.drop 7) 2 43719674 10192854 = false
  exact scan_reassemble (hit6) 12169196 (downCost.drop 7) 2 43719674 10192854
    (by decide) (by decide) down6Chunk7 down6Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk10 : scan (hit6) (downCost.drop 6) 1 32309913 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk11 : scan (hit6) (downCost.drop 5) 2 43719674 10192854 = false := by
  change scan (hit6) (11409761 :: downCost.drop 6) 2 43719674 10192854 = false
  exact scan_reassemble (hit6) 11409761 (downCost.drop 6) 2 43719674 10192854
    (by decide) (by decide) down6Chunk9 down6Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk12 : scan (hit6) (downCost.drop 5) 1 32704999 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk13 : scan (hit6) (downCost.drop 4) 2 43719674 10192854 = false := by
  change scan (hit6) (11014675 :: downCost.drop 5) 2 43719674 10192854 = false
  exact scan_reassemble (hit6) 11014675 (downCost.drop 5) 2 43719674 10192854
    (by decide) (by decide) down6Chunk11 down6Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk14 : scan (hit6) (downCost.drop 3) 3 53912528 0 = false := by
  change scan (hit6) (10192854 :: downCost.drop 4) 3 53912528 0 = false
  exact scan_reassemble (hit6) 10192854 (downCost.drop 4) 3 53912528 0
    (by decide) (by decide) down6Chunk6 down6Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk15 : scan (hit6) (downCost.drop 17) 2 45034312 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk16 : scan (hit6) (downCost.drop 17) 1 25502359 28410169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk17 : scan (hit6) (downCost.drop 16) 2 45034312 8878216 = false := by
  change scan (hit6) (19531953 :: downCost.drop 17) 2 45034312 8878216 = false
  exact scan_reassemble (hit6) 19531953 (downCost.drop 17) 2 45034312 8878216
    (by decide) (by decide) down6Chunk15 down6Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk18 : scan (hit6) (downCost.drop 16) 1 25801878 28110650 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk19 : scan (hit6) (downCost.drop 15) 2 45034312 8878216 = false := by
  change scan (hit6) (19232434 :: downCost.drop 16) 2 45034312 8878216 = false
  exact scan_reassemble (hit6) 19232434 (downCost.drop 16) 2 45034312 8878216
    (by decide) (by decide) down6Chunk17 down6Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk20 : scan (hit6) (downCost.drop 15) 1 26293331 27619197 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk21 : scan (hit6) (downCost.drop 14) 2 45034312 8878216 = false := by
  change scan (hit6) (18740981 :: downCost.drop 15) 2 45034312 8878216 = false
  exact scan_reassemble (hit6) 18740981 (downCost.drop 15) 2 45034312 8878216
    (by decide) (by decide) down6Chunk19 down6Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk22 : scan (hit6) (downCost.drop 14) 1 26838667 27073861 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk23 : scan (hit6) (downCost.drop 13) 2 45034312 8878216 = false := by
  change scan (hit6) (18195645 :: downCost.drop 14) 2 45034312 8878216 = false
  exact scan_reassemble (hit6) 18195645 (downCost.drop 14) 2 45034312 8878216
    (by decide) (by decide) down6Chunk21 down6Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk24 : scan (hit6) (downCost.drop 13) 1 27033073 26879455 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk25 : scan (hit6) (downCost.drop 12) 2 45034312 8878216 = false := by
  change scan (hit6) (18001239 :: downCost.drop 13) 2 45034312 8878216 = false
  exact scan_reassemble (hit6) 18001239 (downCost.drop 13) 2 45034312 8878216
    (by decide) (by decide) down6Chunk23 down6Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk26 : scan (hit6) (downCost.drop 12) 1 28106324 25806204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk27 : scan (hit6) (downCost.drop 11) 2 45034312 8878216 = false := by
  change scan (hit6) (16927988 :: downCost.drop 12) 2 45034312 8878216 = false
  exact scan_reassemble (hit6) 16927988 (downCost.drop 12) 2 45034312 8878216
    (by decide) (by decide) down6Chunk25 down6Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk28 : scan (hit6) (downCost.drop 11) 1 28342260 25570268 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk29 : scan (hit6) (downCost.drop 10) 2 45034312 8878216 = false := by
  change scan (hit6) (16692052 :: downCost.drop 11) 2 45034312 8878216 = false
  exact scan_reassemble (hit6) 16692052 (downCost.drop 11) 2 45034312 8878216
    (by decide) (by decide) down6Chunk27 down6Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk30 : scan (hit6) (downCost.drop 10) 1 28836637 25075891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk31 : scan (hit6) (downCost.drop 9) 2 45034312 8878216 = false := by
  change scan (hit6) (16197675 :: downCost.drop 10) 2 45034312 8878216 = false
  exact scan_reassemble (hit6) 16197675 (downCost.drop 10) 2 45034312 8878216
    (by decide) (by decide) down6Chunk29 down6Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk32 : scan (hit6) (downCost.drop 9) 1 29095390 24817138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk33 : scan (hit6) (downCost.drop 8) 2 45034312 8878216 = false := by
  change scan (hit6) (15938922 :: downCost.drop 9) 2 45034312 8878216 = false
  exact scan_reassemble (hit6) 15938922 (downCost.drop 9) 2 45034312 8878216
    (by decide) (by decide) down6Chunk31 down6Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk34 : scan (hit6) (downCost.drop 8) 1 30819891 23092637 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk35 : scan (hit6) (downCost.drop 7) 2 45034312 8878216 = false := by
  change scan (hit6) (14214421 :: downCost.drop 8) 2 45034312 8878216 = false
  exact scan_reassemble (hit6) 14214421 (downCost.drop 8) 2 45034312 8878216
    (by decide) (by decide) down6Chunk33 down6Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk36 : scan (hit6) (downCost.drop 7) 1 32865116 21047412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk37 : scan (hit6) (downCost.drop 6) 2 45034312 8878216 = false := by
  change scan (hit6) (12169196 :: downCost.drop 7) 2 45034312 8878216 = false
  exact scan_reassemble (hit6) 12169196 (downCost.drop 7) 2 45034312 8878216
    (by decide) (by decide) down6Chunk35 down6Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk38 : scan (hit6) (downCost.drop 6) 1 33624551 20287977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk39 : scan (hit6) (downCost.drop 5) 2 45034312 8878216 = false := by
  change scan (hit6) (11409761 :: downCost.drop 6) 2 45034312 8878216 = false
  exact scan_reassemble (hit6) 11409761 (downCost.drop 6) 2 45034312 8878216
    (by decide) (by decide) down6Chunk37 down6Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk40 : scan (hit6) (downCost.drop 5) 1 34019637 19892891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk41 : scan (hit6) (downCost.drop 4) 2 45034312 8878216 = false := by
  change scan (hit6) (11014675 :: downCost.drop 5) 2 45034312 8878216 = false
  exact scan_reassemble (hit6) 11014675 (downCost.drop 5) 2 45034312 8878216
    (by decide) (by decide) down6Chunk39 down6Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk42 : scan (hit6) (downCost.drop 4) 1 34841458 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk43 : scan (hit6) (downCost.drop 3) 2 45034312 8878216 = false := by
  change scan (hit6) (10192854 :: downCost.drop 4) 2 45034312 8878216 = false
  exact scan_reassemble (hit6) 10192854 (downCost.drop 4) 2 45034312 8878216
    (by decide) (by decide) down6Chunk41 down6Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk44 : scan (hit6) (downCost.drop 2) 3 53912528 0 = false := by
  change scan (hit6) (8878216 :: downCost.drop 3) 3 53912528 0 = false
  exact scan_reassemble (hit6) 8878216 (downCost.drop 3) 3 53912528 0
    (by decide) (by decide) down6Chunk14 down6Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk45 : scan (hit6) (downCost.drop 17) 2 45495120 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk46 : scan (hit6) (downCost.drop 17) 1 25963167 27949361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk47 : scan (hit6) (downCost.drop 16) 2 45495120 8417408 = false := by
  change scan (hit6) (19531953 :: downCost.drop 17) 2 45495120 8417408 = false
  exact scan_reassemble (hit6) 19531953 (downCost.drop 17) 2 45495120 8417408
    (by decide) (by decide) down6Chunk45 down6Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk48 : scan (hit6) (downCost.drop 16) 1 26262686 27649842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk49 : scan (hit6) (downCost.drop 15) 2 45495120 8417408 = false := by
  change scan (hit6) (19232434 :: downCost.drop 16) 2 45495120 8417408 = false
  exact scan_reassemble (hit6) 19232434 (downCost.drop 16) 2 45495120 8417408
    (by decide) (by decide) down6Chunk47 down6Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk50 : scan (hit6) (downCost.drop 15) 1 26754139 27158389 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk51 : scan (hit6) (downCost.drop 14) 2 45495120 8417408 = false := by
  change scan (hit6) (18740981 :: downCost.drop 15) 2 45495120 8417408 = false
  exact scan_reassemble (hit6) 18740981 (downCost.drop 15) 2 45495120 8417408
    (by decide) (by decide) down6Chunk49 down6Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk52 : scan (hit6) (downCost.drop 14) 1 27299475 26613053 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk53 : scan (hit6) (downCost.drop 13) 2 45495120 8417408 = false := by
  change scan (hit6) (18195645 :: downCost.drop 14) 2 45495120 8417408 = false
  exact scan_reassemble (hit6) 18195645 (downCost.drop 14) 2 45495120 8417408
    (by decide) (by decide) down6Chunk51 down6Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk54 : scan (hit6) (downCost.drop 13) 1 27493881 26418647 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk55 : scan (hit6) (downCost.drop 12) 2 45495120 8417408 = false := by
  change scan (hit6) (18001239 :: downCost.drop 13) 2 45495120 8417408 = false
  exact scan_reassemble (hit6) 18001239 (downCost.drop 13) 2 45495120 8417408
    (by decide) (by decide) down6Chunk53 down6Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk56 : scan (hit6) (downCost.drop 12) 1 28567132 25345396 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk57 : scan (hit6) (downCost.drop 11) 2 45495120 8417408 = false := by
  change scan (hit6) (16927988 :: downCost.drop 12) 2 45495120 8417408 = false
  exact scan_reassemble (hit6) 16927988 (downCost.drop 12) 2 45495120 8417408
    (by decide) (by decide) down6Chunk55 down6Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk58 : scan (hit6) (downCost.drop 11) 1 28803068 25109460 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk59 : scan (hit6) (downCost.drop 10) 2 45495120 8417408 = false := by
  change scan (hit6) (16692052 :: downCost.drop 11) 2 45495120 8417408 = false
  exact scan_reassemble (hit6) 16692052 (downCost.drop 11) 2 45495120 8417408
    (by decide) (by decide) down6Chunk57 down6Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk60 : scan (hit6) (downCost.drop 10) 1 29297445 24615083 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk61 : scan (hit6) (downCost.drop 9) 2 45495120 8417408 = false := by
  change scan (hit6) (16197675 :: downCost.drop 10) 2 45495120 8417408 = false
  exact scan_reassemble (hit6) 16197675 (downCost.drop 10) 2 45495120 8417408
    (by decide) (by decide) down6Chunk59 down6Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk62 : scan (hit6) (downCost.drop 9) 1 29556198 24356330 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk63 : scan (hit6) (downCost.drop 8) 2 45495120 8417408 = false := by
  change scan (hit6) (15938922 :: downCost.drop 9) 2 45495120 8417408 = false
  exact scan_reassemble (hit6) 15938922 (downCost.drop 9) 2 45495120 8417408
    (by decide) (by decide) down6Chunk61 down6Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk64 : scan (hit6) (downCost.drop 8) 1 31280699 22631829 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk65 : scan (hit6) (downCost.drop 7) 2 45495120 8417408 = false := by
  change scan (hit6) (14214421 :: downCost.drop 8) 2 45495120 8417408 = false
  exact scan_reassemble (hit6) 14214421 (downCost.drop 8) 2 45495120 8417408
    (by decide) (by decide) down6Chunk63 down6Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk66 : scan (hit6) (downCost.drop 7) 1 33325924 20586604 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk67 : scan (hit6) (downCost.drop 6) 2 45495120 8417408 = false := by
  change scan (hit6) (12169196 :: downCost.drop 7) 2 45495120 8417408 = false
  exact scan_reassemble (hit6) 12169196 (downCost.drop 7) 2 45495120 8417408
    (by decide) (by decide) down6Chunk65 down6Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk68 : scan (hit6) (downCost.drop 6) 1 34085359 19827169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk69 : scan (hit6) (downCost.drop 5) 2 45495120 8417408 = false := by
  change scan (hit6) (11409761 :: downCost.drop 6) 2 45495120 8417408 = false
  exact scan_reassemble (hit6) 11409761 (downCost.drop 6) 2 45495120 8417408
    (by decide) (by decide) down6Chunk67 down6Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk70 : scan (hit6) (downCost.drop 5) 1 34480445 19432083 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk71 : scan (hit6) (downCost.drop 4) 2 45495120 8417408 = false := by
  change scan (hit6) (11014675 :: downCost.drop 5) 2 45495120 8417408 = false
  exact scan_reassemble (hit6) 11014675 (downCost.drop 5) 2 45495120 8417408
    (by decide) (by decide) down6Chunk69 down6Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk72 : scan (hit6) (downCost.drop 4) 1 35302266 18610262 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk73 : scan (hit6) (downCost.drop 3) 2 45495120 8417408 = false := by
  change scan (hit6) (10192854 :: downCost.drop 4) 2 45495120 8417408 = false
  exact scan_reassemble (hit6) 10192854 (downCost.drop 4) 2 45495120 8417408
    (by decide) (by decide) down6Chunk71 down6Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk74 : scan (hit6) (downCost.drop 3) 1 36616904 17295624 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk75 : scan (hit6) (downCost.drop 2) 2 45495120 8417408 = false := by
  change scan (hit6) (8878216 :: downCost.drop 3) 2 45495120 8417408 = false
  exact scan_reassemble (hit6) 8878216 (downCost.drop 3) 2 45495120 8417408
    (by decide) (by decide) down6Chunk73 down6Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk76 : scan (hit6) (downCost.drop 1) 3 53912528 0 = false := by
  change scan (hit6) (8417408 :: downCost.drop 2) 3 53912528 0 = false
  exact scan_reassemble (hit6) 8417408 (downCost.drop 2) 3 53912528 0
    (by decide) (by decide) down6Chunk44 down6Chunk75

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk77 : scan (hit6) (downCost.drop 17) 2 47977301 5935227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk78 : scan (hit6) (downCost.drop 17) 1 28445348 25467180 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk79 : scan (hit6) (downCost.drop 16) 2 47977301 5935227 = false := by
  change scan (hit6) (19531953 :: downCost.drop 17) 2 47977301 5935227 = false
  exact scan_reassemble (hit6) 19531953 (downCost.drop 17) 2 47977301 5935227
    (by decide) (by decide) down6Chunk77 down6Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk80 : scan (hit6) (downCost.drop 16) 1 28744867 25167661 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk81 : scan (hit6) (downCost.drop 15) 2 47977301 5935227 = false := by
  change scan (hit6) (19232434 :: downCost.drop 16) 2 47977301 5935227 = false
  exact scan_reassemble (hit6) 19232434 (downCost.drop 16) 2 47977301 5935227
    (by decide) (by decide) down6Chunk79 down6Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk82 : scan (hit6) (downCost.drop 15) 1 29236320 24676208 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk83 : scan (hit6) (downCost.drop 14) 2 47977301 5935227 = false := by
  change scan (hit6) (18740981 :: downCost.drop 15) 2 47977301 5935227 = false
  exact scan_reassemble (hit6) 18740981 (downCost.drop 15) 2 47977301 5935227
    (by decide) (by decide) down6Chunk81 down6Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk84 : scan (hit6) (downCost.drop 14) 1 29781656 24130872 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk85 : scan (hit6) (downCost.drop 13) 2 47977301 5935227 = false := by
  change scan (hit6) (18195645 :: downCost.drop 14) 2 47977301 5935227 = false
  exact scan_reassemble (hit6) 18195645 (downCost.drop 14) 2 47977301 5935227
    (by decide) (by decide) down6Chunk83 down6Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk86 : scan (hit6) (downCost.drop 13) 1 29976062 23936466 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk87 : scan (hit6) (downCost.drop 12) 2 47977301 5935227 = false := by
  change scan (hit6) (18001239 :: downCost.drop 13) 2 47977301 5935227 = false
  exact scan_reassemble (hit6) 18001239 (downCost.drop 13) 2 47977301 5935227
    (by decide) (by decide) down6Chunk85 down6Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk88 : scan (hit6) (downCost.drop 12) 1 31049313 22863215 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk89 : scan (hit6) (downCost.drop 11) 2 47977301 5935227 = false := by
  change scan (hit6) (16927988 :: downCost.drop 12) 2 47977301 5935227 = false
  exact scan_reassemble (hit6) 16927988 (downCost.drop 12) 2 47977301 5935227
    (by decide) (by decide) down6Chunk87 down6Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk90 : scan (hit6) (downCost.drop 11) 1 31285249 22627279 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk91 : scan (hit6) (downCost.drop 10) 2 47977301 5935227 = false := by
  change scan (hit6) (16692052 :: downCost.drop 11) 2 47977301 5935227 = false
  exact scan_reassemble (hit6) 16692052 (downCost.drop 11) 2 47977301 5935227
    (by decide) (by decide) down6Chunk89 down6Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk92 : scan (hit6) (downCost.drop 10) 1 31779626 22132902 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk93 : scan (hit6) (downCost.drop 9) 2 47977301 5935227 = false := by
  change scan (hit6) (16197675 :: downCost.drop 10) 2 47977301 5935227 = false
  exact scan_reassemble (hit6) 16197675 (downCost.drop 10) 2 47977301 5935227
    (by decide) (by decide) down6Chunk91 down6Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk94 : scan (hit6) (downCost.drop 9) 1 32038379 21874149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk95 : scan (hit6) (downCost.drop 8) 2 47977301 5935227 = false := by
  change scan (hit6) (15938922 :: downCost.drop 9) 2 47977301 5935227 = false
  exact scan_reassemble (hit6) 15938922 (downCost.drop 9) 2 47977301 5935227
    (by decide) (by decide) down6Chunk93 down6Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk96 : scan (hit6) (downCost.drop 8) 1 33762880 20149648 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk97 : scan (hit6) (downCost.drop 7) 2 47977301 5935227 = false := by
  change scan (hit6) (14214421 :: downCost.drop 8) 2 47977301 5935227 = false
  exact scan_reassemble (hit6) 14214421 (downCost.drop 8) 2 47977301 5935227
    (by decide) (by decide) down6Chunk95 down6Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk98 : scan (hit6) (downCost.drop 7) 1 35808105 18104423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk99 : scan (hit6) (downCost.drop 6) 2 47977301 5935227 = false := by
  change scan (hit6) (12169196 :: downCost.drop 7) 2 47977301 5935227 = false
  exact scan_reassemble (hit6) 12169196 (downCost.drop 7) 2 47977301 5935227
    (by decide) (by decide) down6Chunk97 down6Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk100 : scan (hit6) (downCost.drop 6) 1 36567540 17344988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk101 : scan (hit6) (downCost.drop 5) 2 47977301 5935227 = false := by
  change scan (hit6) (11409761 :: downCost.drop 6) 2 47977301 5935227 = false
  exact scan_reassemble (hit6) 11409761 (downCost.drop 6) 2 47977301 5935227
    (by decide) (by decide) down6Chunk99 down6Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk102 : scan (hit6) (downCost.drop 5) 1 36962626 16949902 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk103 : scan (hit6) (downCost.drop 4) 2 47977301 5935227 = false := by
  change scan (hit6) (11014675 :: downCost.drop 5) 2 47977301 5935227 = false
  exact scan_reassemble (hit6) 11014675 (downCost.drop 5) 2 47977301 5935227
    (by decide) (by decide) down6Chunk101 down6Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk104 : scan (hit6) (downCost.drop 4) 1 37784447 16128081 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk105 : scan (hit6) (downCost.drop 3) 2 47977301 5935227 = false := by
  change scan (hit6) (10192854 :: downCost.drop 4) 2 47977301 5935227 = false
  exact scan_reassemble (hit6) 10192854 (downCost.drop 4) 2 47977301 5935227
    (by decide) (by decide) down6Chunk103 down6Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk106 : scan (hit6) (downCost.drop 3) 1 39099085 14813443 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk107 : scan (hit6) (downCost.drop 2) 2 47977301 5935227 = false := by
  change scan (hit6) (8878216 :: downCost.drop 3) 2 47977301 5935227 = false
  exact scan_reassemble (hit6) 8878216 (downCost.drop 3) 2 47977301 5935227
    (by decide) (by decide) down6Chunk105 down6Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk108 : scan (hit6) (downCost.drop 2) 1 39559893 14352635 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk109 : scan (hit6) (downCost.drop 1) 2 47977301 5935227 = false := by
  change scan (hit6) (8417408 :: downCost.drop 2) 2 47977301 5935227 = false
  exact scan_reassemble (hit6) 8417408 (downCost.drop 2) 2 47977301 5935227
    (by decide) (by decide) down6Chunk107 down6Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6 : scan (hit6) (downCost.drop 0) 3 53912528 0 = false := by
  change scan (hit6) (5935227 :: downCost.drop 1) 3 53912528 0 = false
  exact scan_reassemble (hit6) 5935227 (downCost.drop 1) 3 53912528 0
    (by decide) (by decide) down6Chunk76 down6Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row6 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=6) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 244013869 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 244013869 103007614 3 6 23230851 49095086 downCost upCost queries hit6 downOrder upOrder qBound
  · exact floor ([5935227,8417408,8878216] : List ℕ).toFinset downCost.toFinset 3 8878216 23230851
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2057329,3505246,4252781,8235293,14538723,16505714] : List ℕ).toFinset upCost.toFinset 6 16505714 49095086
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up6
  · simpa only [List.drop_zero] using down6
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=6 := by omega
  exact row6 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := SparseExchangePoints.answer
