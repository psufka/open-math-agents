import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1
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



private def downCost : List ℕ := [2538458,4296292,5935227,8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 239717577+107303906 := by decide +kernel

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
private def hit6 (q : ℕ) : Bool := (if q < 37002710 then (if q < 33159877 then (if q < 31381429 then (if q < 30523283 then (if q < 30310083 then (if q < 30181141 then (if q < 30177596 then (q == 30112853) else (q == 30177596)) else (if q < 30248247 then (q == 30181141) else (q == 30248247))) else (if q < 30443384 then (if q < 30356949 then (q == 30310083) else (q == 30356949)) else (if q < 30445994 then (q == 30443384) else (q == 30445994)))) else (if q < 31076068 then (if q < 30810420 then (if q < 30613190 then (q == 30523283) else (q == 30613190)) else (if q < 31032752 then (q == 30810420) else (q == 31032752))) else (if q < 31193529 then (if q < 31192886 then (q == 31076068) else (q == 31192886)) else (if q < 31243264 then (q == 31193529) else (if q < 31360082 then (q == 31243264) else (q == 31360082)))))) else (if q < 32215238 then (if q < 31939522 then (if q < 31714901 then (if q < 31711960 then (q == 31381429) else (q == 31711960)) else (if q < 31823603 then (q == 31714901) else (q == 31823603))) else (if q < 32079844 then (if q < 31940421 then (q == 31939522) else (q == 31940421)) else (if q < 32144587 then (q == 32079844) else (if q < 32196662 then (q == 32144587) else (q == 32196662))))) else (if q < 32724348 then (if q < 32490274 then (if q < 32393892 then (q == 32215238) else (q == 32393892)) else (if q < 32637937 then (q == 32490274) else (q == 32637937))) else (if q < 32829346 then (if q < 32826736 then (q == 32724348) else (q == 32826736)) else (if q < 33122008 then (q == 32829346) else (if q < 33156975 then (q == 33122008) else (q == 33156975))))))) else (if q < 34918901 then (if q < 33906513 then (if q < 33576881 then (if q < 33387439 then (if q < 33327073 then (q == 33159877) else (q == 33327073)) else (if q < 33406280 then (q == 33387439) else (q == 33406280))) else (if q < 33820423 then (if q < 33798710 then (q == 33576881) else (q == 33798710)) else (if q < 33839124 then (q == 33820423) else (q == 33839124)))) else (if q < 34172265 then (if q < 34134974 then (if q < 33907412 then (q == 33906513) else (q == 33907412)) else (if q < 34163653 then (q == 34134974) else (q == 34163653))) else (if q < 34569925 then (if q < 34339461 then (q == 34172265) else (q == 34339461)) else (if q < 34721746 then (q == 34569925) else (if q < 34811098 then (q == 34721746) else (q == 34811098)))))) else (if q < 35904232 then (if q < 35317460 then (if q < 35088999 then (if q < 34919800 then (q == 34918901) else (q == 34919800)) else (if q < 35176041 then (q == 35088999) else (q == 35176041))) else (if q < 35373271 then (if q < 35354430 then (q == 35317460) else (q == 35354430)) else (if q < 35734134 then (q == 35373271) else (if q < 35806115 then (q == 35734134) else (q == 35806115))))) else (if q < 36364208 then (if q < 36101387 then (if q < 35922933 then (q == 35904232) else (q == 35922933)) else (if q < 36101965 then (q == 36101387) else (q == 36101965))) else (if q < 36536916 then (if q < 36366818 then (q == 36364208) else (q == 36366818)) else (if q < 36778089 then (q == 36536916) else (if q < 36916620 then (q == 36778089) else (q == 36916620)))))))) else (if q < 42109545 then (if q < 39198162 then (if q < 38117486 then (if q < 37549304 then (if q < 37284451 then (if q < 37114353 then (q == 37002710) else (q == 37114353)) else (if q < 37546694 then (q == 37284451) else (q == 37546694))) else (if q < 37701125 then (if q < 37684859 then (q == 37549304) else (q == 37684859)) else (if q < 37889924 then (q == 37701125) else (q == 37889924)))) else (if q < 38448017 then (if q < 38296839 then (if q < 38185196 then (q == 38117486) else (q == 38185196)) else (if q < 38383274 then (q == 38296839) else (q == 38383274))) else (if q < 38883611 then (if q < 38450627 then (q == 38448017) else (q == 38450627)) else (if q < 38902312 then (q == 38883611) else (if q < 39132776 then (q == 38902312) else (q == 39132776)))))) else (if q < 40467083 then (if q < 39633113 then (if q < 39460405 then (if q < 39299972 then (q == 39198162) else (q == 39299972)) else (if q < 39630503 then (q == 39460405) else (q == 39630503))) else (if q < 39880311 then (if q < 39651850 then (q == 39633113) else (q == 39651850)) else (if q < 40084477 then (q == 39880311) else (if q < 40380648 then (q == 40084477) else (q == 40380648))))) else (if q < 41099767 then (if q < 40664238 then (if q < 40642891 then (q == 40467083) else (q == 40642891)) else (if q < 41096865 then (q == 40664238) else (q == 41096865))) else (if q < 41427396 then (if q < 41266963 then (q == 41099767) else (q == 41266963)) else (if q < 41479471 then (q == 41427396) else (if q < 41847302 then (q == 41479471) else (q == 41847302))))))) else (if q < 47400295 then (if q < 44193354 then (if q < 42748047 then (if q < 42279351 then (if q < 42112155 then (q == 42109545) else (q == 42112155)) else (if q < 42609882 then (q == 42279351) else (q == 42609882))) else (if q < 43180674 then (if q < 42859690 then (q == 42748047) else (q == 42859690)) else (if q < 43446462 then (q == 43180674) else (if q < 43862823 then (q == 43446462) else (q == 43862823))))) else (if q < 45205742 then (if q < 44363160 then (if q < 44195964 then (q == 44193354) else (q == 44195964)) else (if q < 44943499 then (q == 44363160) else (q == 44943499))) else (if q < 46387907 then (if q < 45829814 then (q == 45205742) else (q == 45829814)) else (if q < 46842202 then (q == 46387907) else (if q < 47172733 then (q == 46842202) else (q == 47172733)))))) else (if q < 52133244 then (if q < 49367286 then (if q < 48582781 then (if q < 47570393 then (q == 47400295) else (q == 47570393)) else (if q < 48926011 then (q == 48582781) else (q == 48926011))) else (if q < 50549772 then (if q < 49484104 then (q == 49367286) else (q == 49484104)) else (if q < 50666590 then (q == 50549772) else (if q < 51451095 then (q == 50666590) else (q == 51451095))))) else (if q < 53645969 then (if q < 52633581 then (if q < 52463483 then (q == 52133244) else (q == 52463483)) else (if q < 53145632 then (q == 52633581) else (q == 53145632))) else (if q < 55229441 then (if q < 55112623 then (q == 53645969) else (q == 55112623)) else (if q < 57196432 then (q == 55229441) else (if q < 58208820 then (q == 57196432) else (q == 58208820)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up6 : scan (rejectedDemand queries 239717577 30065601 hit6) (upCost.drop 0) 6 77238305 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk0 : scan (hit6) (downCost.drop 3) 5 58208820 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk1 : scan (hit6) (downCost.drop 3) 4 52273593 5935227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk2 : scan (hit6) (downCost.drop 2) 5 58208820 0 = false := by
  change scan (hit6) (5935227 :: downCost.drop 3) 5 58208820 0 = false
  exact scan_reassemble (hit6) 5935227 (downCost.drop 3) 5 58208820 0
    (by decide) (by decide) down6Chunk0 down6Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk3 : scan (hit6) (downCost.drop 4) 4 53912528 4296292 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk4 : scan (hit6) (downCost.drop 4) 3 45495120 12713700 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk5 : scan (hit6) (downCost.drop 3) 4 53912528 4296292 = false := by
  change scan (hit6) (8417408 :: downCost.drop 4) 4 53912528 4296292 = false
  exact scan_reassemble (hit6) 8417408 (downCost.drop 4) 4 53912528 4296292
    (by decide) (by decide) down6Chunk3 down6Chunk4

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk6 : scan (hit6) (downCost.drop 5) 3 47977301 10231519 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk7 : scan (hit6) (downCost.drop 5) 2 39099085 19109735 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk8 : scan (hit6) (downCost.drop 4) 3 47977301 10231519 = false := by
  change scan (hit6) (8878216 :: downCost.drop 5) 3 47977301 10231519 = false
  exact scan_reassemble (hit6) 8878216 (downCost.drop 5) 3 47977301 10231519
    (by decide) (by decide) down6Chunk6 down6Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk9 : scan (hit6) (downCost.drop 4) 2 39559893 18648927 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk10 : scan (hit6) (downCost.drop 3) 3 47977301 10231519 = false := by
  change scan (hit6) (8417408 :: downCost.drop 4) 3 47977301 10231519 = false
  exact scan_reassemble (hit6) 8417408 (downCost.drop 4) 3 47977301 10231519
    (by decide) (by decide) down6Chunk8 down6Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk11 : scan (hit6) (downCost.drop 2) 4 53912528 4296292 = false := by
  change scan (hit6) (5935227 :: downCost.drop 3) 4 53912528 4296292 = false
  exact scan_reassemble (hit6) 5935227 (downCost.drop 3) 4 53912528 4296292
    (by decide) (by decide) down6Chunk5 down6Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk12 : scan (hit6) (downCost.drop 1) 5 58208820 0 = false := by
  change scan (hit6) (4296292 :: downCost.drop 2) 5 58208820 0 = false
  exact scan_reassemble (hit6) 4296292 (downCost.drop 2) 5 58208820 0
    (by decide) (by decide) down6Chunk2 down6Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk13 : scan (hit6) (downCost.drop 5) 4 55670362 2538458 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk14 : scan (hit6) (downCost.drop 5) 3 46792146 11416674 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk15 : scan (hit6) (downCost.drop 4) 4 55670362 2538458 = false := by
  change scan (hit6) (8878216 :: downCost.drop 5) 4 55670362 2538458 = false
  exact scan_reassemble (hit6) 8878216 (downCost.drop 5) 4 55670362 2538458
    (by decide) (by decide) down6Chunk13 down6Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk16 : scan (hit6) (downCost.drop 5) 3 47252954 10955866 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk17 : scan (hit6) (downCost.drop 5) 2 38374738 19834082 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk18 : scan (hit6) (downCost.drop 4) 3 47252954 10955866 = false := by
  change scan (hit6) (8878216 :: downCost.drop 5) 3 47252954 10955866 = false
  exact scan_reassemble (hit6) 8878216 (downCost.drop 5) 3 47252954 10955866
    (by decide) (by decide) down6Chunk16 down6Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk19 : scan (hit6) (downCost.drop 3) 4 55670362 2538458 = false := by
  change scan (hit6) (8417408 :: downCost.drop 4) 4 55670362 2538458 = false
  exact scan_reassemble (hit6) 8417408 (downCost.drop 4) 4 55670362 2538458
    (by decide) (by decide) down6Chunk15 down6Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk20 : scan (hit6) (downCost.drop 6) 3 49735135 8473685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk21 : scan (hit6) (downCost.drop 6) 2 39542281 18666539 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk22 : scan (hit6) (downCost.drop 5) 3 49735135 8473685 = false := by
  change scan (hit6) (10192854 :: downCost.drop 6) 3 49735135 8473685 = false
  exact scan_reassemble (hit6) 10192854 (downCost.drop 6) 3 49735135 8473685
    (by decide) (by decide) down6Chunk20 down6Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk23 : scan (hit6) (downCost.drop 5) 2 40856919 17351901 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk24 : scan (hit6) (downCost.drop 4) 3 49735135 8473685 = false := by
  change scan (hit6) (8878216 :: downCost.drop 5) 3 49735135 8473685 = false
  exact scan_reassemble (hit6) 8878216 (downCost.drop 5) 3 49735135 8473685
    (by decide) (by decide) down6Chunk22 down6Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk25 : scan (hit6) (downCost.drop 4) 2 41317727 16891093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk26 : scan (hit6) (downCost.drop 3) 3 49735135 8473685 = false := by
  change scan (hit6) (8417408 :: downCost.drop 4) 3 49735135 8473685 = false
  exact scan_reassemble (hit6) 8417408 (downCost.drop 4) 3 49735135 8473685
    (by decide) (by decide) down6Chunk24 down6Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk27 : scan (hit6) (downCost.drop 2) 4 55670362 2538458 = false := by
  change scan (hit6) (5935227 :: downCost.drop 3) 4 55670362 2538458 = false
  exact scan_reassemble (hit6) 5935227 (downCost.drop 3) 4 55670362 2538458
    (by decide) (by decide) down6Chunk19 down6Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk28 : scan (hit6) (downCost.drop 7) 3 51374070 6834750 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk29 : scan (hit6) (downCost.drop 7) 2 40359395 17849425 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk30 : scan (hit6) (downCost.drop 6) 3 51374070 6834750 = false := by
  change scan (hit6) (11014675 :: downCost.drop 7) 3 51374070 6834750 = false
  exact scan_reassemble (hit6) 11014675 (downCost.drop 7) 3 51374070 6834750
    (by decide) (by decide) down6Chunk28 down6Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk31 : scan (hit6) (downCost.drop 6) 2 41181216 17027604 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk32 : scan (hit6) (downCost.drop 5) 3 51374070 6834750 = false := by
  change scan (hit6) (10192854 :: downCost.drop 6) 3 51374070 6834750 = false
  exact scan_reassemble (hit6) 10192854 (downCost.drop 6) 3 51374070 6834750
    (by decide) (by decide) down6Chunk30 down6Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk33 : scan (hit6) (downCost.drop 6) 2 42495854 15712966 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk34 : scan (hit6) (downCost.drop 6) 1 32303000 25905820 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk35 : scan (hit6) (downCost.drop 5) 2 42495854 15712966 = false := by
  change scan (hit6) (10192854 :: downCost.drop 6) 2 42495854 15712966 = false
  exact scan_reassemble (hit6) 10192854 (downCost.drop 6) 2 42495854 15712966
    (by decide) (by decide) down6Chunk33 down6Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk36 : scan (hit6) (downCost.drop 4) 3 51374070 6834750 = false := by
  change scan (hit6) (8878216 :: downCost.drop 5) 3 51374070 6834750 = false
  exact scan_reassemble (hit6) 8878216 (downCost.drop 5) 3 51374070 6834750
    (by decide) (by decide) down6Chunk32 down6Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk37 : scan (hit6) (downCost.drop 7) 2 42956662 15252158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk38 : scan (hit6) (downCost.drop 7) 1 31941987 26266833 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk39 : scan (hit6) (downCost.drop 6) 2 42956662 15252158 = false := by
  change scan (hit6) (11014675 :: downCost.drop 7) 2 42956662 15252158 = false
  exact scan_reassemble (hit6) 11014675 (downCost.drop 7) 2 42956662 15252158
    (by decide) (by decide) down6Chunk37 down6Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk40 : scan (hit6) (downCost.drop 6) 1 32763808 25445012 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk41 : scan (hit6) (downCost.drop 5) 2 42956662 15252158 = false := by
  change scan (hit6) (10192854 :: downCost.drop 6) 2 42956662 15252158 = false
  exact scan_reassemble (hit6) 10192854 (downCost.drop 6) 2 42956662 15252158
    (by decide) (by decide) down6Chunk39 down6Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk42 : scan (hit6) (downCost.drop 5) 1 34078446 24130374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk43 : scan (hit6) (downCost.drop 4) 2 42956662 15252158 = false := by
  change scan (hit6) (8878216 :: downCost.drop 5) 2 42956662 15252158 = false
  exact scan_reassemble (hit6) 8878216 (downCost.drop 5) 2 42956662 15252158
    (by decide) (by decide) down6Chunk41 down6Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk44 : scan (hit6) (downCost.drop 3) 3 51374070 6834750 = false := by
  change scan (hit6) (8417408 :: downCost.drop 4) 3 51374070 6834750 = false
  exact scan_reassemble (hit6) 8417408 (downCost.drop 4) 3 51374070 6834750
    (by decide) (by decide) down6Chunk36 down6Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk45 : scan (hit6) (downCost.drop 19) 2 45438843 12769977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk46 : scan (hit6) (downCost.drop 19) 1 25906890 32301930 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk47 : scan (hit6) (downCost.drop 18) 2 45438843 12769977 = false := by
  change scan (hit6) (19531953 :: downCost.drop 19) 2 45438843 12769977 = false
  exact scan_reassemble (hit6) 19531953 (downCost.drop 19) 2 45438843 12769977
    (by decide) (by decide) down6Chunk45 down6Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk48 : scan (hit6) (downCost.drop 18) 1 26206409 32002411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk49 : scan (hit6) (downCost.drop 17) 2 45438843 12769977 = false := by
  change scan (hit6) (19232434 :: downCost.drop 18) 2 45438843 12769977 = false
  exact scan_reassemble (hit6) 19232434 (downCost.drop 18) 2 45438843 12769977
    (by decide) (by decide) down6Chunk47 down6Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk50 : scan (hit6) (downCost.drop 17) 1 26697862 31510958 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk51 : scan (hit6) (downCost.drop 16) 2 45438843 12769977 = false := by
  change scan (hit6) (18740981 :: downCost.drop 17) 2 45438843 12769977 = false
  exact scan_reassemble (hit6) 18740981 (downCost.drop 17) 2 45438843 12769977
    (by decide) (by decide) down6Chunk49 down6Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk52 : scan (hit6) (downCost.drop 16) 1 27243198 30965622 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk53 : scan (hit6) (downCost.drop 15) 2 45438843 12769977 = false := by
  change scan (hit6) (18195645 :: downCost.drop 16) 2 45438843 12769977 = false
  exact scan_reassemble (hit6) 18195645 (downCost.drop 16) 2 45438843 12769977
    (by decide) (by decide) down6Chunk51 down6Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk54 : scan (hit6) (downCost.drop 15) 1 27437604 30771216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk55 : scan (hit6) (downCost.drop 14) 2 45438843 12769977 = false := by
  change scan (hit6) (18001239 :: downCost.drop 15) 2 45438843 12769977 = false
  exact scan_reassemble (hit6) 18001239 (downCost.drop 15) 2 45438843 12769977
    (by decide) (by decide) down6Chunk53 down6Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk56 : scan (hit6) (downCost.drop 14) 1 28510855 29697965 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk57 : scan (hit6) (downCost.drop 13) 2 45438843 12769977 = false := by
  change scan (hit6) (16927988 :: downCost.drop 14) 2 45438843 12769977 = false
  exact scan_reassemble (hit6) 16927988 (downCost.drop 14) 2 45438843 12769977
    (by decide) (by decide) down6Chunk55 down6Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk58 : scan (hit6) (downCost.drop 13) 1 28746791 29462029 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk59 : scan (hit6) (downCost.drop 12) 2 45438843 12769977 = false := by
  change scan (hit6) (16692052 :: downCost.drop 13) 2 45438843 12769977 = false
  exact scan_reassemble (hit6) 16692052 (downCost.drop 13) 2 45438843 12769977
    (by decide) (by decide) down6Chunk57 down6Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk60 : scan (hit6) (downCost.drop 12) 1 29241168 28967652 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk61 : scan (hit6) (downCost.drop 11) 2 45438843 12769977 = false := by
  change scan (hit6) (16197675 :: downCost.drop 12) 2 45438843 12769977 = false
  exact scan_reassemble (hit6) 16197675 (downCost.drop 12) 2 45438843 12769977
    (by decide) (by decide) down6Chunk59 down6Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk62 : scan (hit6) (downCost.drop 11) 1 29499921 28708899 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk63 : scan (hit6) (downCost.drop 10) 2 45438843 12769977 = false := by
  change scan (hit6) (15938922 :: downCost.drop 11) 2 45438843 12769977 = false
  exact scan_reassemble (hit6) 15938922 (downCost.drop 11) 2 45438843 12769977
    (by decide) (by decide) down6Chunk61 down6Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk64 : scan (hit6) (downCost.drop 10) 1 31224422 26984398 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk65 : scan (hit6) (downCost.drop 9) 2 45438843 12769977 = false := by
  change scan (hit6) (14214421 :: downCost.drop 10) 2 45438843 12769977 = false
  exact scan_reassemble (hit6) 14214421 (downCost.drop 10) 2 45438843 12769977
    (by decide) (by decide) down6Chunk63 down6Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk66 : scan (hit6) (downCost.drop 9) 1 33269647 24939173 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk67 : scan (hit6) (downCost.drop 8) 2 45438843 12769977 = false := by
  change scan (hit6) (12169196 :: downCost.drop 9) 2 45438843 12769977 = false
  exact scan_reassemble (hit6) 12169196 (downCost.drop 9) 2 45438843 12769977
    (by decide) (by decide) down6Chunk65 down6Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk68 : scan (hit6) (downCost.drop 8) 1 34029082 24179738 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk69 : scan (hit6) (downCost.drop 7) 2 45438843 12769977 = false := by
  change scan (hit6) (11409761 :: downCost.drop 8) 2 45438843 12769977 = false
  exact scan_reassemble (hit6) 11409761 (downCost.drop 8) 2 45438843 12769977
    (by decide) (by decide) down6Chunk67 down6Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk70 : scan (hit6) (downCost.drop 7) 1 34424168 23784652 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk71 : scan (hit6) (downCost.drop 6) 2 45438843 12769977 = false := by
  change scan (hit6) (11014675 :: downCost.drop 7) 2 45438843 12769977 = false
  exact scan_reassemble (hit6) 11014675 (downCost.drop 7) 2 45438843 12769977
    (by decide) (by decide) down6Chunk69 down6Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk72 : scan (hit6) (downCost.drop 6) 1 35245989 22962831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk73 : scan (hit6) (downCost.drop 5) 2 45438843 12769977 = false := by
  change scan (hit6) (10192854 :: downCost.drop 6) 2 45438843 12769977 = false
  exact scan_reassemble (hit6) 10192854 (downCost.drop 6) 2 45438843 12769977
    (by decide) (by decide) down6Chunk71 down6Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk74 : scan (hit6) (downCost.drop 5) 1 36560627 21648193 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk75 : scan (hit6) (downCost.drop 4) 2 45438843 12769977 = false := by
  change scan (hit6) (8878216 :: downCost.drop 5) 2 45438843 12769977 = false
  exact scan_reassemble (hit6) 8878216 (downCost.drop 5) 2 45438843 12769977
    (by decide) (by decide) down6Chunk73 down6Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk76 : scan (hit6) (downCost.drop 4) 1 37021435 21187385 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk77 : scan (hit6) (downCost.drop 3) 2 45438843 12769977 = false := by
  change scan (hit6) (8417408 :: downCost.drop 4) 2 45438843 12769977 = false
  exact scan_reassemble (hit6) 8417408 (downCost.drop 4) 2 45438843 12769977
    (by decide) (by decide) down6Chunk75 down6Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk78 : scan (hit6) (downCost.drop 2) 3 51374070 6834750 = false := by
  change scan (hit6) (5935227 :: downCost.drop 3) 3 51374070 6834750 = false
  exact scan_reassemble (hit6) 5935227 (downCost.drop 3) 3 51374070 6834750
    (by decide) (by decide) down6Chunk44 down6Chunk77

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk79 : scan (hit6) (downCost.drop 1) 4 55670362 2538458 = false := by
  change scan (hit6) (4296292 :: downCost.drop 2) 4 55670362 2538458 = false
  exact scan_reassemble (hit6) 4296292 (downCost.drop 2) 4 55670362 2538458
    (by decide) (by decide) down6Chunk27 down6Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6 : scan (hit6) (downCost.drop 0) 5 58208820 0 = false := by
  change scan (hit6) (2538458 :: downCost.drop 1) 5 58208820 0 = false
  exact scan_reassemble (hit6) 2538458 (downCost.drop 1) 5 58208820 0
    (by decide) (by decide) down6Chunk12 down6Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row6 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=5) (cy : y.card=6) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239717577 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239717577 107303906 5 6 30065601 49095086 downCost upCost queries hit6 downOrder upOrder qBound
  · exact floor ([2538458,4296292,5935227,8417408,8878216] : List ℕ).toFinset downCost.toFinset 5 8878216 30065601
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=6 := by omega
  exact row6 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := SparseExchangePoints.answer
