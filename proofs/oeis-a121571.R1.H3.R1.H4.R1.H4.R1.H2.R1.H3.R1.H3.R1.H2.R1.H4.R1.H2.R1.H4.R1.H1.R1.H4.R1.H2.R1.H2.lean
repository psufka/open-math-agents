import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 253874911+93146572 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 40014502 then (if q < 36187504 then (if q < 34288801 then (if q < 33538364 then (if q < 32961570 then (if q < 32843494 then (if q < 32794374 then (q == 32705329) else (q == 32794374)) else (if q < 32871663 then (q == 32843494) else (q == 32871663))) else (if q < 33210735 then (if q < 33105737 then (q == 32961570) else (q == 33105737)) else (if q < 33276121 then (q == 33210735) else (q == 33276121)))) else (if q < 33711072 then (if q < 33541909 then (if q < 33541266 then (q == 33538364) else (q == 33541266)) else (if q < 33708462 then (q == 33541909) else (q == 33708462))) else (if q < 33958270 then (if q < 33729809 then (q == 33711072) else (q == 33729809)) else (if q < 34287902 then (q == 33958270) else (q == 34287902))))) else (if q < 35177726 then (if q < 34553654 then (if q < 34458607 then (if q < 34291411 then (q == 34288801) else (q == 34291411)) else (if q < 34545042 then (q == 34458607) else (q == 34545042))) else (if q < 34742197 then (if q < 34720850 then (q == 34553654) else (q == 34720850)) else (if q < 35072728 then (q == 34742197) else (q == 35072728)))) else (if q < 35505355 then (if q < 35301189 then (if q < 35300290 then (q == 35177726) else (q == 35300290)) else (if q < 35470388 then (q == 35301189) else (q == 35470388))) else (if q < 35735819 then (if q < 35557430 then (q == 35505355) else (q == 35557430)) else (if q < 35754660 then (q == 35735819) else (if q < 35925261 then (q == 35754660) else (q == 35925261))))))) else (if q < 37665840 then (if q < 36918305 then (if q < 36520645 then (if q < 36482776 then (if q < 36190114 then (q == 36187504) else (q == 36190114)) else (if q < 36483354 then (q == 36482776) else (q == 36483354))) else (if q < 36748207 then (if q < 36687841 then (q == 36520645) else (q == 36687841)) else (if q < 36826006 then (q == 36748207) else (q == 36826006)))) else (if q < 37268180 then (if q < 37159478 then (if q < 36937649 then (q == 36918305) else (q == 36937649)) else (if q < 37267281 then (q == 37159478) else (q == 37267281))) else (if q < 37495742 then (if q < 37384099 then (q == 37268180) else (q == 37384099)) else (if q < 37524421 then (q == 37495742) else (q == 37524421))))) else (if q < 38715198 then (if q < 38273923 then (if q < 38082514 then (if q < 37930693 then (q == 37665840) else (q == 37930693)) else (if q < 38271313 then (q == 38082514) else (q == 38271313))) else (if q < 38566585 then (if q < 38449767 then (q == 38273923) else (q == 38449767)) else (if q < 38678228 then (q == 38566585) else (q == 38678228)))) else (if q < 39283701 then (if q < 39021458 then (if q < 38832016 then (q == 38715198) else (q == 38832016)) else (if q < 39265000 then (q == 39021458) else (q == 39265000))) else (if q < 39462733 then (if q < 39351090 then (q == 39283701) else (q == 39351090)) else (if q < 39579551 then (q == 39462733) else (if q < 39897684 then (q == 39579551) else (q == 39897684)))))))) else (if q < 44577353 then (if q < 41811395 then (if q < 41045627 then (if q < 40533576 then (if q < 40363478 then (if q < 40033239 then (q == 40014502) else (q == 40033239)) else (if q < 40465866 then (q == 40363478) else (q == 40465866))) else (if q < 40762037 then (if q < 40645219 then (q == 40533576) else (q == 40645219)) else (if q < 40799007 then (q == 40762037) else (q == 40799007)))) else (if q < 41545964 then (if q < 41478254 then (if q < 41250692 then (q == 41045627) else (q == 41250692)) else (if q < 41481156 then (q == 41478254) else (q == 41481156))) else (if q < 41648352 then (if q < 41546542 then (q == 41545964) else (q == 41546542)) else (if q < 41808785 then (q == 41648352) else (q == 41808785))))) else (if q < 42993881 then (if q < 42558930 then (if q < 42228691 then (if q < 41981493 then (q == 41811395) else (q == 41981493)) else (if q < 42493544 then (q == 42228691) else (q == 42493544))) else (if q < 42729028 then (if q < 42660740 then (q == 42558930) else (q == 42660740)) else (if q < 42991271 then (q == 42729028) else (q == 42991271)))) else (if q < 43445245 then (if q < 43129436 then (if q < 43012618 then (q == 42993881) else (q == 43012618)) else (if q < 43241079 then (q == 43129436) else (q == 43241079))) else (if q < 43741416 then (if q < 43562063 then (q == 43445245) else (q == 43562063)) else (if q < 43827851 then (q == 43741416) else (if q < 44460535 then (q == 43827851) else (q == 44460535))))))) else (if q < 48304267 then (if q < 46211203 then (if q < 45208070 then (if q < 44744549 then (if q < 44627731 then (q == 44577353) else (q == 44627731)) else (if q < 45096427 then (q == 44744549) else (q == 45096427))) else (if q < 45529054 then (if q < 45324888 then (q == 45208070) else (q == 45324888)) else (if q < 46108815 then (q == 45529054) else (q == 46108815)))) else (if q < 47223591 then (if q < 46544344 then (if q < 46541442 then (q == 46211203) else (q == 46541442)) else (if q < 46711540 then (q == 46544344) else (q == 46711540))) else (if q < 47554122 then (if q < 47291879 then (q == 47223591) else (q == 47291879)) else (if q < 47556732 then (q == 47554122) else (if q < 47723928 then (q == 47556732) else (q == 47723928)))))) else (if q < 52844872 then (if q < 50931161 then (if q < 49307400 then (if q < 49190582 then (q == 48304267) else (q == 49190582)) else (if q < 49748675 then (q == 49307400) else (q == 49748675))) else (if q < 51832484 then (if q < 51274391 then (q == 50931161) else (q == 51274391)) else (if q < 52286779 then (q == 51832484) else (q == 52286779)))) else (if q < 55494012 then (if q < 54027358 then (if q < 53014970 then (q == 52844872) else (q == 53014970)) else (if q < 54811863 then (q == 54027358) else (q == 54811863))) else (if q < 57577821 then (if q < 55994349 then (q == 55494012) else (q == 55994349)) else (if q < 58590209 then (q == 57577821) else (if q < 60557200 then (q == 58590209) else (q == 60557200)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 253874911 32617290 hit5) (upCost.drop 0) 5 60529282 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 9) 3 60557200 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 9) 2 43629212 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 8) 3 60557200 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 3 60557200 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 3 60557200 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 8) 2 43865148 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 7) 3 60557200 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 3 60557200 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 3 60557200 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 7) 2 44359525 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 6) 3 60557200 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 3 60557200 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 3 60557200 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 8) 2 44618278 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 8) 1 27926226 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 7) 2 44618278 15938922 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 44618278 15938922 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 44618278 15938922
    (by decide) (by decide) down5Chunk7 down5Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 7) 1 28420603 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 6) 2 44618278 15938922 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 44618278 15938922 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 44618278 15938922
    (by decide) (by decide) down5Chunk9 down5Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 5) 3 60557200 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 3 60557200 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 3 60557200 0
    (by decide) (by decide) down5Chunk6 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 14) 2 46342779 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 14) 1 26810826 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 13) 2 46342779 14214421 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 46342779 14214421 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 46342779 14214421
    (by decide) (by decide) down5Chunk13 down5Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 13) 1 27110345 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 12) 2 46342779 14214421 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 46342779 14214421 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 46342779 14214421
    (by decide) (by decide) down5Chunk15 down5Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 12) 1 27601798 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 11) 2 46342779 14214421 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 46342779 14214421 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 46342779 14214421
    (by decide) (by decide) down5Chunk17 down5Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 11) 1 28147134 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 10) 2 46342779 14214421 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 46342779 14214421 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 46342779 14214421
    (by decide) (by decide) down5Chunk19 down5Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 10) 1 28341540 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 9) 2 46342779 14214421 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 46342779 14214421 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 46342779 14214421
    (by decide) (by decide) down5Chunk21 down5Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 9) 1 29414791 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 8) 2 46342779 14214421 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 46342779 14214421 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 46342779 14214421
    (by decide) (by decide) down5Chunk23 down5Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 8) 1 29650727 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 7) 2 46342779 14214421 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 46342779 14214421 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 46342779 14214421
    (by decide) (by decide) down5Chunk25 down5Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 7) 1 30145104 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 6) 2 46342779 14214421 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 46342779 14214421 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 46342779 14214421
    (by decide) (by decide) down5Chunk27 down5Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 6) 1 30403857 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 5) 2 46342779 14214421 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 46342779 14214421 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 46342779 14214421
    (by decide) (by decide) down5Chunk29 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 4) 3 60557200 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 3 60557200 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 3 60557200 0
    (by decide) (by decide) down5Chunk12 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 14) 2 48388004 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 14) 1 28856051 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 13) 2 48388004 12169196 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 48388004 12169196 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 48388004 12169196
    (by decide) (by decide) down5Chunk33 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 13) 1 29155570 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 12) 2 48388004 12169196 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 48388004 12169196 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 48388004 12169196
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 12) 1 29647023 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 11) 2 48388004 12169196 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 48388004 12169196 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 48388004 12169196
    (by decide) (by decide) down5Chunk37 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 11) 1 30192359 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 10) 2 48388004 12169196 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 48388004 12169196 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 48388004 12169196
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 10) 1 30386765 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 9) 2 48388004 12169196 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 48388004 12169196 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 48388004 12169196
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 9) 1 31460016 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 8) 2 48388004 12169196 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 48388004 12169196 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 48388004 12169196
    (by decide) (by decide) down5Chunk43 down5Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 8) 1 31695952 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 7) 2 48388004 12169196 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 48388004 12169196 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 48388004 12169196
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 7) 1 32190329 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 6) 2 48388004 12169196 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 48388004 12169196 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 48388004 12169196
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 6) 1 32449082 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 5) 2 48388004 12169196 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 48388004 12169196 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 48388004 12169196
    (by decide) (by decide) down5Chunk49 down5Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 5) 1 34173583 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 4) 2 48388004 12169196 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 48388004 12169196 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 48388004 12169196
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 3) 3 60557200 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 3 60557200 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 3 60557200 0
    (by decide) (by decide) down5Chunk32 down5Chunk53

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 14) 2 49147439 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 14) 1 29615486 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 13) 2 49147439 11409761 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 49147439 11409761 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 49147439 11409761
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 13) 1 29915005 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 12) 2 49147439 11409761 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 49147439 11409761 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 49147439 11409761
    (by decide) (by decide) down5Chunk57 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 12) 1 30406458 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 11) 2 49147439 11409761 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 49147439 11409761 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 49147439 11409761
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 11) 1 30951794 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 10) 2 49147439 11409761 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 49147439 11409761 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 49147439 11409761
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 10) 1 31146200 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 9) 2 49147439 11409761 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 49147439 11409761 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 49147439 11409761
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 9) 1 32219451 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 8) 2 49147439 11409761 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 49147439 11409761 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 49147439 11409761
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 8) 1 32455387 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 7) 2 49147439 11409761 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 49147439 11409761 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 49147439 11409761
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 7) 1 32949764 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 6) 2 49147439 11409761 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 49147439 11409761 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 49147439 11409761
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 6) 1 33208517 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 5) 2 49147439 11409761 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 49147439 11409761 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 49147439 11409761
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 5) 1 34933018 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 4) 2 49147439 11409761 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 49147439 11409761 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 49147439 11409761
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 4) 1 36978243 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 3) 2 49147439 11409761 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 2 49147439 11409761 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 2 49147439 11409761
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 2) 3 60557200 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 3 60557200 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 3 60557200 0
    (by decide) (by decide) down5Chunk54 down5Chunk77

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 14) 2 49542525 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 14) 1 30010572 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 13) 2 49542525 11014675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 49542525 11014675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 49542525 11014675
    (by decide) (by decide) down5Chunk79 down5Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 13) 1 30310091 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 12) 2 49542525 11014675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 49542525 11014675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 49542525 11014675
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 12) 1 30801544 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 11) 2 49542525 11014675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 49542525 11014675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 49542525 11014675
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 11) 1 31346880 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 10) 2 49542525 11014675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 49542525 11014675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 49542525 11014675
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 10) 1 31541286 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 9) 2 49542525 11014675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 49542525 11014675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 49542525 11014675
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 9) 1 32614537 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 8) 2 49542525 11014675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 49542525 11014675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 49542525 11014675
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 8) 1 32850473 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 7) 2 49542525 11014675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 49542525 11014675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 49542525 11014675
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 7) 1 33344850 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 6) 2 49542525 11014675 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 49542525 11014675 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 49542525 11014675
    (by decide) (by decide) down5Chunk93 down5Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 6) 1 33603603 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 5) 2 49542525 11014675 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 49542525 11014675 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 49542525 11014675
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 5) 1 35328104 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 4) 2 49542525 11014675 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 49542525 11014675 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 49542525 11014675
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 4) 1 37373329 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 3) 2 49542525 11014675 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 2 49542525 11014675 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 2 49542525 11014675
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 3) 1 38132764 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 2) 2 49542525 11014675 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 2 49542525 11014675 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 2 49542525 11014675
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 1) 3 60557200 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 2) 3 60557200 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 2) 3 60557200 0
    (by decide) (by decide) down5Chunk78 down5Chunk103

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 14) 2 50364346 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 14) 1 30832393 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 13) 2 50364346 10192854 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 50364346 10192854 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 50364346 10192854
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 13) 1 31131912 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 12) 2 50364346 10192854 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 50364346 10192854 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 50364346 10192854
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 12) 1 31623365 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 11) 2 50364346 10192854 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 50364346 10192854 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 50364346 10192854
    (by decide) (by decide) down5Chunk109 down5Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 11) 1 32168701 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 10) 2 50364346 10192854 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 50364346 10192854 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 50364346 10192854
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 10) 1 32363107 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 9) 2 50364346 10192854 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 50364346 10192854 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 50364346 10192854
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 9) 1 33436358 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 8) 2 50364346 10192854 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 50364346 10192854 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 50364346 10192854
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 8) 1 33672294 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 7) 2 50364346 10192854 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 50364346 10192854 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 50364346 10192854
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 7) 1 34166671 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 6) 2 50364346 10192854 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 50364346 10192854 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 50364346 10192854
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 6) 1 34425424 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 5) 2 50364346 10192854 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 50364346 10192854 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 50364346 10192854
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 5) 1 36149925 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 4) 2 50364346 10192854 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 50364346 10192854 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 50364346 10192854
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 4) 1 38195150 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 3) 2 50364346 10192854 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 2 50364346 10192854 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 2 50364346 10192854
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 3) 1 38954585 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 2) 2 50364346 10192854 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 2 50364346 10192854 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 2 50364346 10192854
    (by decide) (by decide) down5Chunk127 down5Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 2) 1 39349671 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 1) 2 50364346 10192854 = false := by
  change scan (hit5) (11014675 :: downCost.drop 2) 2 50364346 10192854 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 2) 2 50364346 10192854
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 60557200 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 1) 3 60557200 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 1) 3 60557200 0
    (by decide) (by decide) down5Chunk104 down5Chunk131

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 253874911 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 253874911 93146572 3 5 32617290 32589372 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := SparseExchangePoints.answer
