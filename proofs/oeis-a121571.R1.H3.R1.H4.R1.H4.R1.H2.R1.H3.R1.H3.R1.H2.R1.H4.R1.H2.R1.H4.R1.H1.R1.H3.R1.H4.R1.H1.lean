import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 250478142+96543341 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 40144976 then (if q < 35601761 then (if q < 34011644 then (if q < 33211764 then (if q < 32847999 then (if q < 32776235 then (if q < 32724160 then (q == 32624992) else (q == 32724160)) else (if q < 32792188 then (q == 32776235) else (if q < 32829158 then (q == 32792188) else (q == 32829158)))) else (if q < 33125329 then (if q < 32952621 then (q == 32847999) else (if q < 33122719 then (q == 32952621) else (q == 33122719))) else (if q < 33144066 then (q == 33125329) else (if q < 33208862 then (q == 33144066) else (q == 33208862))))) else (if q < 33576115 then (if q < 33406092 then (if q < 33378960 then (q == 33211764) else (if q < 33387572 then (q == 33378960) else (q == 33387572))) else (if q < 33406309 then (q == 33406092) else (if q < 33408919 then (q == 33406309) else (q == 33408919)))) else (if q < 33841546 then (if q < 33576693 then (q == 33576115) else (if q < 33838936 then (q == 33576693) else (q == 33838936))) else (if q < 33906646 then (q == 33841546) else (if q < 33959299 then (q == 33906646) else (q == 33959299)))))) else (if q < 34759179 then (if q < 34391348 then (if q < 34172077 then (if q < 34135107 then (q == 34011644) else (if q < 34156454 then (q == 34135107) else (q == 34156454))) else (if q < 34224152 then (q == 34172077) else (if q < 34252817 then (q == 34224152) else (q == 34252817)))) else (if q < 34589081 then (if q < 34477438 then (q == 34391348) else (if q < 34588578 then (q == 34477438) else (q == 34588578))) else (if q < 34591983 then (q == 34589081) else (if q < 34743226 then (q == 34591983) else (q == 34743226))))) else (if q < 35024032 then (if q < 34919612 then (if q < 34810910 then (q == 34759179) else (if q < 34854226 then (q == 34810910) else (q == 34854226))) else (if q < 34971687 then (q == 34919612) else (if q < 35021422 then (q == 34971687) else (q == 35021422)))) else (if q < 35354563 then (if q < 35159587 then (q == 35024032) else (if q < 35175853 then (q == 35159587) else (q == 35175853))) else (if q < 35490118 then (q == 35354563) else (if q < 35492728 then (q == 35490118) else (q == 35492728))))))) else (if q < 37684671 then (if q < 36268432 then (if q < 35922745 then (if q < 35659924 then (if q < 35604371 then (q == 35601761) else (q == 35604371)) else (if q < 35771567 then (q == 35659924) else (if q < 35858002 then (q == 35771567) else (q == 35858002)))) else (if q < 36102098 then (if q < 35925355 then (q == 35922745) else (if q < 35993396 then (q == 35925355) else (q == 35993396))) else (if q < 36191143 then (q == 36102098) else (if q < 36240263 then (q == 36191143) else (q == 36240263))))) else (if q < 36938035 then (if q < 36607504 then (if q < 36358339 then (q == 36268432) else (if q < 36502506 then (q == 36358339) else (q == 36502506))) else (if q < 36672890 then (q == 36607504) else (if q < 36935133 then (q == 36672890) else (q == 36935133)))) else (if q < 37107841 then (if q < 36938678 then (q == 36938035) else (if q < 37105231 then (q == 36938678) else (q == 37105231))) else (if q < 37126578 then (q == 37107841) else (if q < 37355039 then (q == 37126578) else (q == 37355039)))))) else (if q < 38867157 then (if q < 38117619 then (if q < 37855376 then (if q < 37685570 then (q == 37684671) else (if q < 37688180 then (q == 37685570) else (q == 37688180))) else (if q < 37941811 then (q == 37855376) else (if q < 37950423 then (q == 37941811) else (q == 37950423)))) else (if q < 38574495 then (if q < 38138966 then (q == 38117619) else (if q < 38469497 then (q == 38138966) else (q == 38469497))) else (if q < 38697059 then (q == 38574495) else (if q < 38697958 then (q == 38697059) else (q == 38697958))))) else (if q < 39584273 then (if q < 39132588 then (if q < 38902124 then (q == 38867157) else (if q < 38954199 then (q == 38902124) else (q == 38954199))) else (if q < 39151429 then (q == 39132588) else (if q < 39322030 then (q == 39151429) else (q == 39322030)))) else (if q < 39880123 then (if q < 39586883 then (q == 39584273) else (if q < 39879545 then (q == 39586883) else (q == 39879545))) else (if q < 39917414 then (q == 39880123) else (if q < 40084610 then (q == 39917414) else (q == 40084610)))))))) else (if q < 45955699 then (if q < 42747859 then (if q < 41327462 then (if q < 40664050 then (if q < 40315074 then (if q < 40222775 then (q == 40144976) else (q == 40222775)) else (if q < 40334418 then (q == 40315074) else (if q < 40556247 then (q == 40334418) else (q == 40556247)))) else (if q < 40892511 then (if q < 40664949 then (q == 40664050) else (if q < 40780868 then (q == 40664949) else (q == 40780868))) else (if q < 40921190 then (q == 40892511) else (if q < 41062609 then (q == 40921190) else (q == 41062609))))) else (if q < 42074997 then (if q < 41670692 then (if q < 41479283 then (q == 41327462) else (if q < 41668082 then (q == 41479283) else (q == 41668082))) else (if q < 41846536 then (q == 41670692) else (if q < 41963354 then (q == 41846536) else (q == 41963354)))) else (if q < 42418227 then (if q < 42111967 then (q == 42074997) else (if q < 42228785 then (q == 42111967) else (q == 42228785))) else (if q < 42661769 then (q == 42418227) else (if q < 42680470 then (q == 42661769) else (q == 42680470)))))) else (if q < 44442396 then (if q < 43760247 then (if q < 43294453 then (if q < 42859502 then (q == 42747859) else (if q < 42976320 then (q == 42859502) else (q == 42976320))) else (if q < 43411271 then (q == 43294453) else (if q < 43430008 then (q == 43411271) else (q == 43430008)))) else (if q < 44041988 then (if q < 43862635 then (q == 43760247) else (if q < 43930345 then (q == 43862635) else (q == 43930345))) else (if q < 44158806 then (q == 44041988) else (if q < 44195776 then (q == 44158806) else (q == 44195776))))) else (if q < 45045121 then (if q < 44877925 then (if q < 44647461 then (q == 44442396) else (if q < 44875023 then (q == 44647461) else (q == 44875023))) else (if q < 44942733 then (q == 44877925) else (if q < 44943311 then (q == 44942733) else (q == 44943311)))) else (if q < 45378262 then (if q < 45205554 then (q == 45045121) else (if q < 45208164 then (q == 45205554) else (q == 45208164))) else (if q < 45625460 then (q == 45378262) else (if q < 45890313 then (q == 45625460) else (q == 45890313))))))) else (if q < 49941113 then (if q < 47224620 then (if q < 46409387 then (if q < 46125797 then (if q < 46057509 then (q == 45955699) else (q == 46057509)) else (if q < 46388040 then (q == 46125797) else (if q < 46390650 then (q == 46388040) else (q == 46390650)))) else (if q < 46842014 then (if q < 46526205 then (q == 46409387) else (if q < 46637848 then (q == 46526205) else (q == 46637848))) else (if q < 46958832 then (q == 46842014) else (if q < 47138185 then (q == 46958832) else (q == 47138185))))) else (if q < 48604839 then (if q < 48024500 then (if q < 47857304 then (q == 47224620) else (if q < 47974122 then (q == 47857304) else (q == 47974122))) else (if q < 48141318 then (q == 48024500) else (if q < 48493196 then (q == 48141318) else (q == 48493196)))) else (if q < 49505584 then (if q < 48721657 then (q == 48604839) else (if q < 48925823 then (q == 48721657) else (q == 48925823))) else (if q < 49607972 then (q == 49505584) else (if q < 49938211 then (q == 49607972) else (q == 49938211)))))) else (if q < 54671160 then (if q < 51120697 then (if q < 50688648 then (if q < 50108309 then (q == 49941113) else (if q < 50620360 then (q == 50108309) else (q == 50620360))) else (if q < 50950891 then (q == 50688648) else (if q < 50953501 then (q == 50950891) else (q == 50953501)))) else (if q < 52704169 then (if q < 51701036 then (q == 51120697) else (if q < 52587351 then (q == 51701036) else (q == 52587351))) else (if q < 53145444 then (q == 52704169) else (if q < 54327930 then (q == 53145444) else (q == 54327930))))) else (if q < 58208632 then (if q < 56241641 then (if q < 55229253 then (q == 54671160) else (if q < 55683548 then (q == 55229253) else (q == 55683548))) else (if q < 56411739 then (q == 56241641) else (if q < 57424127 then (q == 56411739) else (q == 57424127)))) else (if q < 60974590 then (if q < 58890781 then (q == 58208632) else (if q < 59391118 then (q == 58890781) else (q == 59391118))) else (if q < 61986978 then (q == 60974590) else (if q < 63953969 then (q == 61986978) else (q == 63953969)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 250478142 32617290 hit5) (upCost.drop 0) 5 63926051 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 14) 3 63953969 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 14) 2 44422016 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 13) 3 63953969 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 3 63953969 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 3 63953969 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 13) 2 44721535 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 12) 3 63953969 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 3 63953969 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 3 63953969 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 14) 2 45212988 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 14) 1 25681035 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 13) 2 45212988 18740981 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 45212988 18740981 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 45212988 18740981
    (by decide) (by decide) down5Chunk5 down5Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 13) 1 25980554 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 12) 2 45212988 18740981 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 45212988 18740981 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 45212988 18740981
    (by decide) (by decide) down5Chunk7 down5Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 11) 3 63953969 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 3 63953969 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 3 63953969 0
    (by decide) (by decide) down5Chunk4 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 14) 2 45758324 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 14) 1 26226371 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 13) 2 45758324 18195645 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 45758324 18195645 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 45758324 18195645
    (by decide) (by decide) down5Chunk11 down5Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 13) 1 26525890 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 12) 2 45758324 18195645 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 45758324 18195645 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 45758324 18195645
    (by decide) (by decide) down5Chunk13 down5Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 12) 1 27017343 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 11) 2 45758324 18195645 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 45758324 18195645 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 45758324 18195645
    (by decide) (by decide) down5Chunk15 down5Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 10) 3 63953969 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 3 63953969 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 3 63953969 0
    (by decide) (by decide) down5Chunk10 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 14) 2 45952730 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 14) 1 26420777 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 13) 2 45952730 18001239 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 45952730 18001239 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 45952730 18001239
    (by decide) (by decide) down5Chunk19 down5Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 13) 1 26720296 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 12) 2 45952730 18001239 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 45952730 18001239 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 45952730 18001239
    (by decide) (by decide) down5Chunk21 down5Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 12) 1 27211749 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 11) 2 45952730 18001239 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 45952730 18001239 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 45952730 18001239
    (by decide) (by decide) down5Chunk23 down5Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 11) 1 27757085 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 10) 2 45952730 18001239 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 45952730 18001239 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 45952730 18001239
    (by decide) (by decide) down5Chunk25 down5Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 9) 3 63953969 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 3 63953969 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 3 63953969 0
    (by decide) (by decide) down5Chunk18 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 14) 2 47025981 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 14) 1 27494028 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 13) 2 47025981 16927988 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 47025981 16927988 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 47025981 16927988
    (by decide) (by decide) down5Chunk29 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 13) 1 27793547 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 12) 2 47025981 16927988 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 47025981 16927988 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 47025981 16927988
    (by decide) (by decide) down5Chunk31 down5Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 12) 1 28285000 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 11) 2 47025981 16927988 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 47025981 16927988 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 47025981 16927988
    (by decide) (by decide) down5Chunk33 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 11) 1 28830336 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 10) 2 47025981 16927988 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 47025981 16927988 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 47025981 16927988
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 10) 1 29024742 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 9) 2 47025981 16927988 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 47025981 16927988 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 47025981 16927988
    (by decide) (by decide) down5Chunk37 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 8) 3 63953969 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 3 63953969 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 3 63953969 0
    (by decide) (by decide) down5Chunk28 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 14) 2 47261917 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 14) 1 27729964 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 13) 2 47261917 16692052 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 47261917 16692052 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 47261917 16692052
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 13) 1 28029483 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 12) 2 47261917 16692052 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 47261917 16692052 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 47261917 16692052
    (by decide) (by decide) down5Chunk43 down5Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 12) 1 28520936 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 11) 2 47261917 16692052 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 47261917 16692052 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 47261917 16692052
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 11) 1 29066272 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 10) 2 47261917 16692052 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 47261917 16692052 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 47261917 16692052
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 10) 1 29260678 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 9) 2 47261917 16692052 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 47261917 16692052 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 47261917 16692052
    (by decide) (by decide) down5Chunk49 down5Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 9) 1 30333929 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 8) 2 47261917 16692052 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 47261917 16692052 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 47261917 16692052
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 7) 3 63953969 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 3 63953969 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 3 63953969 0
    (by decide) (by decide) down5Chunk40 down5Chunk53

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 14) 2 47756294 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 14) 1 28224341 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 13) 2 47756294 16197675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 47756294 16197675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 47756294 16197675
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 13) 1 28523860 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 12) 2 47756294 16197675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 47756294 16197675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 47756294 16197675
    (by decide) (by decide) down5Chunk57 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 12) 1 29015313 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 11) 2 47756294 16197675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 47756294 16197675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 47756294 16197675
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 11) 1 29560649 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 10) 2 47756294 16197675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 47756294 16197675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 47756294 16197675
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 10) 1 29755055 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 9) 2 47756294 16197675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 47756294 16197675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 47756294 16197675
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 9) 1 30828306 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 8) 2 47756294 16197675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 47756294 16197675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 47756294 16197675
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 8) 1 31064242 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 7) 2 47756294 16197675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 47756294 16197675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 47756294 16197675
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 6) 3 63953969 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 3 63953969 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 3 63953969 0
    (by decide) (by decide) down5Chunk54 down5Chunk69

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 14) 2 48015047 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 14) 1 28483094 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 13) 2 48015047 15938922 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 48015047 15938922 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 48015047 15938922
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 13) 1 28782613 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 12) 2 48015047 15938922 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 48015047 15938922 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 48015047 15938922
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 12) 1 29274066 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 11) 2 48015047 15938922 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 48015047 15938922 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 48015047 15938922
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 11) 1 29819402 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 10) 2 48015047 15938922 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 48015047 15938922 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 48015047 15938922
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 10) 1 30013808 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 9) 2 48015047 15938922 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 48015047 15938922 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 48015047 15938922
    (by decide) (by decide) down5Chunk79 down5Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 9) 1 31087059 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 8) 2 48015047 15938922 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 48015047 15938922 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 48015047 15938922
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 8) 1 31322995 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 7) 2 48015047 15938922 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 48015047 15938922 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 48015047 15938922
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 7) 1 31817372 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 6) 2 48015047 15938922 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 48015047 15938922 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 48015047 15938922
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 5) 3 63953969 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 3 63953969 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 3 63953969 0
    (by decide) (by decide) down5Chunk70 down5Chunk87

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 14) 2 49739548 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 14) 1 30207595 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 13) 2 49739548 14214421 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 49739548 14214421 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 49739548 14214421
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 13) 1 30507114 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 12) 2 49739548 14214421 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 49739548 14214421 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 49739548 14214421
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 12) 1 30998567 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 11) 2 49739548 14214421 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 49739548 14214421 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 49739548 14214421
    (by decide) (by decide) down5Chunk93 down5Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 11) 1 31543903 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 10) 2 49739548 14214421 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 49739548 14214421 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 49739548 14214421
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 10) 1 31738309 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 9) 2 49739548 14214421 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 49739548 14214421 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 49739548 14214421
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 9) 1 32811560 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 8) 2 49739548 14214421 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 49739548 14214421 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 49739548 14214421
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 8) 1 33047496 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 7) 2 49739548 14214421 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 49739548 14214421 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 49739548 14214421
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 7) 1 33541873 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 6) 2 49739548 14214421 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 49739548 14214421 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 49739548 14214421
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 6) 1 33800626 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 5) 2 49739548 14214421 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 49739548 14214421 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 49739548 14214421
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 4) 3 63953969 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 3 63953969 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 3 63953969 0
    (by decide) (by decide) down5Chunk88 down5Chunk107

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 14) 2 51784773 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 14) 1 32252820 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 13) 2 51784773 12169196 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 51784773 12169196 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 51784773 12169196
    (by decide) (by decide) down5Chunk109 down5Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 13) 1 32552339 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 12) 2 51784773 12169196 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 51784773 12169196 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 51784773 12169196
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 12) 1 33043792 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 11) 2 51784773 12169196 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 51784773 12169196 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 51784773 12169196
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 11) 1 33589128 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 10) 2 51784773 12169196 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 51784773 12169196 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 51784773 12169196
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 10) 1 33783534 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 9) 2 51784773 12169196 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 51784773 12169196 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 51784773 12169196
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 9) 1 34856785 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 8) 2 51784773 12169196 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 51784773 12169196 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 51784773 12169196
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 8) 1 35092721 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 7) 2 51784773 12169196 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 51784773 12169196 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 51784773 12169196
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 7) 1 35587098 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 6) 2 51784773 12169196 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 51784773 12169196 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 51784773 12169196
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 6) 1 35845851 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 5) 2 51784773 12169196 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 51784773 12169196 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 51784773 12169196
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 5) 1 37570352 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 4) 2 51784773 12169196 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 51784773 12169196 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 51784773 12169196
    (by decide) (by decide) down5Chunk127 down5Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 3) 3 63953969 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 3 63953969 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 3 63953969 0
    (by decide) (by decide) down5Chunk108 down5Chunk129

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 14) 2 52544208 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 14) 1 33012255 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 13) 2 52544208 11409761 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 52544208 11409761 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 52544208 11409761
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 13) 1 33311774 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 12) 2 52544208 11409761 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 52544208 11409761 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 52544208 11409761
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 12) 1 33803227 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 11) 2 52544208 11409761 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 52544208 11409761 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 52544208 11409761
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 11) 1 34348563 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 10) 2 52544208 11409761 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 52544208 11409761 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 52544208 11409761
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 10) 1 34542969 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 9) 2 52544208 11409761 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 52544208 11409761 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 52544208 11409761
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 9) 1 35616220 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 8) 2 52544208 11409761 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 52544208 11409761 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 52544208 11409761
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 8) 1 35852156 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 7) 2 52544208 11409761 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 52544208 11409761 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 52544208 11409761
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 7) 1 36346533 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 6) 2 52544208 11409761 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 52544208 11409761 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 52544208 11409761
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 6) 1 36605286 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 5) 2 52544208 11409761 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 52544208 11409761 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 52544208 11409761
    (by decide) (by decide) down5Chunk147 down5Chunk148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 5) 1 38329787 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 4) 2 52544208 11409761 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 52544208 11409761 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 52544208 11409761
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 4) 1 40375012 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 3) 2 52544208 11409761 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 2 52544208 11409761 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 2 52544208 11409761
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 2) 3 63953969 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 3 63953969 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 3 63953969 0
    (by decide) (by decide) down5Chunk130 down5Chunk153

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 14) 2 52939294 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 14) 1 33407341 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 13) 2 52939294 11014675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 52939294 11014675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 52939294 11014675
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 13) 1 33706860 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 12) 2 52939294 11014675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 52939294 11014675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 52939294 11014675
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 12) 1 34198313 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 11) 2 52939294 11014675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 52939294 11014675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 52939294 11014675
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 11) 1 34743649 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 10) 2 52939294 11014675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 52939294 11014675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 52939294 11014675
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 10) 1 34938055 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 9) 2 52939294 11014675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 52939294 11014675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 52939294 11014675
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 9) 1 36011306 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 8) 2 52939294 11014675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 52939294 11014675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 52939294 11014675
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 8) 1 36247242 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 7) 2 52939294 11014675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 52939294 11014675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 52939294 11014675
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 7) 1 36741619 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 6) 2 52939294 11014675 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 52939294 11014675 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 52939294 11014675
    (by decide) (by decide) down5Chunk169 down5Chunk170

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 6) 1 37000372 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 5) 2 52939294 11014675 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 52939294 11014675 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 52939294 11014675
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 5) 1 38724873 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 4) 2 52939294 11014675 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 52939294 11014675 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 52939294 11014675
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 4) 1 40770098 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 3) 2 52939294 11014675 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 2 52939294 11014675 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 2 52939294 11014675
    (by decide) (by decide) down5Chunk175 down5Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 3) 1 41529533 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 2) 2 52939294 11014675 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 2 52939294 11014675 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 2 52939294 11014675
    (by decide) (by decide) down5Chunk177 down5Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 1) 3 63953969 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 2) 3 63953969 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 2) 3 63953969 0
    (by decide) (by decide) down5Chunk154 down5Chunk179

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 14) 2 53761115 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan (hit5) (downCost.drop 14) 1 34229162 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan (hit5) (downCost.drop 13) 2 53761115 10192854 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 53761115 10192854 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 53761115 10192854
    (by decide) (by decide) down5Chunk181 down5Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan (hit5) (downCost.drop 13) 1 34528681 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan (hit5) (downCost.drop 12) 2 53761115 10192854 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 53761115 10192854 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 53761115 10192854
    (by decide) (by decide) down5Chunk183 down5Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan (hit5) (downCost.drop 12) 1 35020134 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan (hit5) (downCost.drop 11) 2 53761115 10192854 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 53761115 10192854 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 53761115 10192854
    (by decide) (by decide) down5Chunk185 down5Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk188 : scan (hit5) (downCost.drop 11) 1 35565470 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk189 : scan (hit5) (downCost.drop 10) 2 53761115 10192854 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 53761115 10192854 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 53761115 10192854
    (by decide) (by decide) down5Chunk187 down5Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk190 : scan (hit5) (downCost.drop 10) 1 35759876 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk191 : scan (hit5) (downCost.drop 9) 2 53761115 10192854 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 53761115 10192854 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 53761115 10192854
    (by decide) (by decide) down5Chunk189 down5Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk192 : scan (hit5) (downCost.drop 9) 1 36833127 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk193 : scan (hit5) (downCost.drop 8) 2 53761115 10192854 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 53761115 10192854 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 53761115 10192854
    (by decide) (by decide) down5Chunk191 down5Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk194 : scan (hit5) (downCost.drop 8) 1 37069063 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk195 : scan (hit5) (downCost.drop 7) 2 53761115 10192854 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 53761115 10192854 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 53761115 10192854
    (by decide) (by decide) down5Chunk193 down5Chunk194

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk196 : scan (hit5) (downCost.drop 7) 1 37563440 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk197 : scan (hit5) (downCost.drop 6) 2 53761115 10192854 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 53761115 10192854 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 53761115 10192854
    (by decide) (by decide) down5Chunk195 down5Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk198 : scan (hit5) (downCost.drop 6) 1 37822193 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk199 : scan (hit5) (downCost.drop 5) 2 53761115 10192854 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 53761115 10192854 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 53761115 10192854
    (by decide) (by decide) down5Chunk197 down5Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk200 : scan (hit5) (downCost.drop 5) 1 39546694 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk201 : scan (hit5) (downCost.drop 4) 2 53761115 10192854 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 53761115 10192854 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 53761115 10192854
    (by decide) (by decide) down5Chunk199 down5Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk202 : scan (hit5) (downCost.drop 4) 1 41591919 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk203 : scan (hit5) (downCost.drop 3) 2 53761115 10192854 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 2 53761115 10192854 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 2 53761115 10192854
    (by decide) (by decide) down5Chunk201 down5Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk204 : scan (hit5) (downCost.drop 3) 1 42351354 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk205 : scan (hit5) (downCost.drop 2) 2 53761115 10192854 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 2 53761115 10192854 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 2 53761115 10192854
    (by decide) (by decide) down5Chunk203 down5Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk206 : scan (hit5) (downCost.drop 2) 1 42746440 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk207 : scan (hit5) (downCost.drop 1) 2 53761115 10192854 = false := by
  change scan (hit5) (11014675 :: downCost.drop 2) 2 53761115 10192854 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 2) 2 53761115 10192854
    (by decide) (by decide) down5Chunk205 down5Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 63953969 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 1) 3 63953969 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 1) 3 63953969 0
    (by decide) (by decide) down5Chunk180 down5Chunk207

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 250478142 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 250478142 96543341 3 5 32617290 32589372 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1.H1 := SparseExchangePoints.answer
