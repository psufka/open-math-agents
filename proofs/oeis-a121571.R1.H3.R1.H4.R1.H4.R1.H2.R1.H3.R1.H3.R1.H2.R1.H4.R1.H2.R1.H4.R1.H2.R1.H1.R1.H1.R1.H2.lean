import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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



private def downCost : List ℕ := [4296292,5935227,8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 241599926+105421557 := by decide +kernel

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
private def hit6 (q : ℕ) : Bool := (if q < 34481859 then (if q < 30511543 then (if q < 28640934 then (if q < 28178429 then (if q < 27727065 then (if q < 27628546 then (if q < 27551257 then (q == 27548355) else (q == 27551257)) else (if q < 27718453 then (q == 27628546) else (q == 27718453))) else (if q < 27745802 then (if q < 27745585 then (q == 27727065) else (q == 27745585)) else (if q < 27862620 then (q == 27745802) else (if q < 27974263 then (q == 27862620) else (q == 27974263))))) else (if q < 28365898 then (if q < 28295247 then (if q < 28230504 then (q == 28178429) else (q == 28230504)) else (if q < 28298792 then (q == 28295247) else (q == 28298792))) else (if q < 28474600 then (if q < 28427734 then (q == 28365898) else (q == 28427734)) else (if q < 28561035 then (q == 28474600) else (if q < 28563645 then (q == 28561035) else (q == 28563645)))))) else (if q < 29499080 then (if q < 29193719 then (if q < 28928071 then (if q < 28730841 then (q == 28640934) else (q == 28730841)) else (if q < 29150403 then (q == 28928071) else (q == 29150403))) else (if q < 29311180 then (if q < 29310537 then (q == 29193719) else (q == 29310537)) else (if q < 29360915 then (q == 29311180) else (if q < 29477733 then (q == 29360915) else (q == 29477733))))) else (if q < 30058072 then (if q < 29832552 then (if q < 29829611 then (q == 29499080) else (q == 29829611)) else (if q < 29941254 then (q == 29832552) else (if q < 30057173 then (q == 29941254) else (q == 30057173)))) else (if q < 30262238 then (if q < 30197495 then (q == 30058072) else (q == 30197495)) else (if q < 30314313 then (q == 30262238) else (if q < 30332889 then (q == 30314313) else (q == 30332889))))))) else (if q < 32281304 then (if q < 31444724 then (if q < 30944387 then (if q < 30755588 then (if q < 30607925 then (q == 30511543) else (q == 30607925)) else (if q < 30841999 then (q == 30755588) else (q == 30841999))) else (if q < 31239659 then (if q < 30946997 then (q == 30944387) else (q == 30946997)) else (if q < 31274626 then (q == 31239659) else (if q < 31277528 then (q == 31274626) else (q == 31277528))))) else (if q < 31938074 then (if q < 31523931 then (if q < 31505090 then (q == 31444724) else (q == 31505090)) else (if q < 31694532 then (q == 31523931) else (if q < 31916361 then (q == 31694532) else (q == 31916361)))) else (if q < 32024164 then (if q < 31956775 then (q == 31938074) else (q == 31956775)) else (if q < 32025063 then (q == 32024164) else (if q < 32252625 then (q == 32025063) else (q == 32252625)))))) else (if q < 33293692 then (if q < 32839397 then (if q < 32457112 then (if q < 32289916 then (q == 32281304) else (q == 32289916)) else (if q < 32687576 then (q == 32457112) else (q == 32687576))) else (if q < 33036552 then (if q < 32928749 then (q == 32839397) else (q == 32928749)) else (if q < 33037451 then (q == 33036552) else (if q < 33206650 then (q == 33037451) else (q == 33206650))))) else (if q < 33923766 then (if q < 33472081 then (if q < 33435111 then (q == 33293692) else (q == 33435111)) else (if q < 33490922 then (q == 33472081) else (if q < 33851785 then (q == 33490922) else (q == 33851785)))) else (if q < 34040584 then (if q < 34021883 then (q == 33923766) else (q == 34021883)) else (if q < 34219038 then (q == 34040584) else (if q < 34219616 then (q == 34219038) else (q == 34219616)))))))) else (if q < 39597122 then (if q < 37001262 then (if q < 35666955 then (if q < 35034271 then (if q < 34654567 then (if q < 34484469 then (q == 34481859) else (q == 34484469)) else (if q < 34895740 then (q == 34654567) else (q == 34895740))) else (if q < 35232004 then (if q < 35120361 then (q == 35034271) else (q == 35120361)) else (if q < 35402102 then (q == 35232004) else (if q < 35664345 then (q == 35402102) else (q == 35664345))))) else (if q < 36302847 then (if q < 35818776 then (if q < 35802510 then (q == 35666955) else (q == 35802510)) else (if q < 36007575 then (q == 35818776) else (if q < 36235137 then (q == 36007575) else (q == 36235137)))) else (if q < 36500925 then (if q < 36414490 then (q == 36302847) else (q == 36414490)) else (if q < 36565668 then (q == 36500925) else (if q < 36568278 then (q == 36565668) else (q == 36568278)))))) else (if q < 37997962 then (if q < 37417623 then (if q < 37250427 then (if q < 37019963 then (q == 37001262) else (q == 37019963)) else (if q < 37315813 then (q == 37250427) else (q == 37315813))) else (if q < 37748154 then (if q < 37578056 then (q == 37417623) else (q == 37578056)) else (if q < 37750764 then (q == 37748154) else (if q < 37769501 then (q == 37750764) else (q == 37769501))))) else (if q < 38781889 then (if q < 38498299 then (if q < 38202128 then (q == 37997962) else (q == 38202128)) else (if q < 38584734 then (q == 38498299) else (if q < 38760542 then (q == 38584734) else (q == 38760542)))) else (if q < 39217418 then (if q < 39214516 then (q == 38781889) else (q == 39214516)) else (if q < 39384614 then (q == 39217418) else (if q < 39545047 then (q == 39384614) else (q == 39545047))))))) else (if q < 45290384 then (if q < 41564113 then (if q < 40397002 then (if q < 40227196 then (if q < 39964953 then (q == 39597122) else (q == 39964953)) else (if q < 40229806 then (q == 40227196) else (q == 40229806))) else (if q < 40865698 then (if q < 40727533 then (q == 40397002) else (q == 40727533)) else (if q < 40977341 then (q == 40865698) else (if q < 41298325 then (q == 40977341) else (q == 41298325))))) else (if q < 43061150 then (if q < 42311005 then (if q < 41980474 then (q == 41564113) else (q == 41980474)) else (if q < 42313615 then (q == 42311005) else (if q < 42480811 then (q == 42313615) else (q == 42480811)))) else (if q < 43947465 then (if q < 43323393 then (q == 43061150) else (q == 43323393)) else (if q < 44505558 then (q == 43947465) else (if q < 44959853 then (q == 44505558) else (q == 44959853)))))) else (if q < 49568746 then (if q < 47043662 then (if q < 45688044 then (if q < 45517946 then (q == 45290384) else (q == 45517946)) else (if q < 46700432 then (q == 45688044) else (q == 46700432))) else (if q < 47601755 then (if q < 47484937 then (q == 47043662) else (q == 47484937)) else (if q < 48667423 then (q == 47601755) else (if q < 48784241 then (q == 48667423) else (q == 48784241))))) else (if q < 51763620 then (if q < 50581134 then (if q < 50250895 then (q == 49568746) else (q == 50250895)) else (if q < 50751232 then (q == 50581134) else (if q < 51263283 then (q == 50751232) else (q == 51263283)))) else (if q < 53347092 then (if q < 53230274 then (q == 51763620) else (q == 53230274)) else (if q < 55314083 then (q == 53347092) else (if q < 56326471 then (q == 55314083) else (q == 56326471)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up6 : scan (rejectedDemand queries 241599926 27527143 hit6) (upCost.drop 0) 6 77894414 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk0 : scan (hit6) (downCost.drop 4) 4 56326471 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk1 : scan (hit6) (downCost.drop 4) 3 47448255 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk2 : scan (hit6) (downCost.drop 3) 4 56326471 0 = false := by
  change scan (hit6) (8878216 :: downCost.drop 4) 4 56326471 0 = false
  exact scan_reassemble (hit6) 8878216 (downCost.drop 4) 4 56326471 0
    (by decide) (by decide) down6Chunk0 down6Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk3 : scan (hit6) (downCost.drop 4) 3 47909063 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk4 : scan (hit6) (downCost.drop 4) 2 39030847 17295624 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk5 : scan (hit6) (downCost.drop 3) 3 47909063 8417408 = false := by
  change scan (hit6) (8878216 :: downCost.drop 4) 3 47909063 8417408 = false
  exact scan_reassemble (hit6) 8878216 (downCost.drop 4) 3 47909063 8417408
    (by decide) (by decide) down6Chunk3 down6Chunk4

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk6 : scan (hit6) (downCost.drop 2) 4 56326471 0 = false := by
  change scan (hit6) (8417408 :: downCost.drop 3) 4 56326471 0 = false
  exact scan_reassemble (hit6) 8417408 (downCost.drop 3) 4 56326471 0
    (by decide) (by decide) down6Chunk2 down6Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk7 : scan (hit6) (downCost.drop 6) 3 50391244 5935227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk8 : scan (hit6) (downCost.drop 6) 2 39376569 16949902 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk9 : scan (hit6) (downCost.drop 5) 3 50391244 5935227 = false := by
  change scan (hit6) (11014675 :: downCost.drop 6) 3 50391244 5935227 = false
  exact scan_reassemble (hit6) 11014675 (downCost.drop 6) 3 50391244 5935227
    (by decide) (by decide) down6Chunk7 down6Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk10 : scan (hit6) (downCost.drop 5) 2 40198390 16128081 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk11 : scan (hit6) (downCost.drop 4) 3 50391244 5935227 = false := by
  change scan (hit6) (10192854 :: downCost.drop 5) 3 50391244 5935227 = false
  exact scan_reassemble (hit6) 10192854 (downCost.drop 5) 3 50391244 5935227
    (by decide) (by decide) down6Chunk9 down6Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk12 : scan (hit6) (downCost.drop 4) 2 41513028 14813443 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk13 : scan (hit6) (downCost.drop 3) 3 50391244 5935227 = false := by
  change scan (hit6) (8878216 :: downCost.drop 4) 3 50391244 5935227 = false
  exact scan_reassemble (hit6) 8878216 (downCost.drop 4) 3 50391244 5935227
    (by decide) (by decide) down6Chunk11 down6Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk14 : scan (hit6) (downCost.drop 4) 2 41973836 14352635 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk15 : scan (hit6) (downCost.drop 4) 1 33095620 23230851 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk16 : scan (hit6) (downCost.drop 3) 2 41973836 14352635 = false := by
  change scan (hit6) (8878216 :: downCost.drop 4) 2 41973836 14352635 = false
  exact scan_reassemble (hit6) 8878216 (downCost.drop 4) 2 41973836 14352635
    (by decide) (by decide) down6Chunk14 down6Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk17 : scan (hit6) (downCost.drop 2) 3 50391244 5935227 = false := by
  change scan (hit6) (8417408 :: downCost.drop 3) 3 50391244 5935227 = false
  exact scan_reassemble (hit6) 8417408 (downCost.drop 3) 3 50391244 5935227
    (by decide) (by decide) down6Chunk13 down6Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk18 : scan (hit6) (downCost.drop 1) 4 56326471 0 = false := by
  change scan (hit6) (5935227 :: downCost.drop 2) 4 56326471 0 = false
  exact scan_reassemble (hit6) 5935227 (downCost.drop 2) 4 56326471 0
    (by decide) (by decide) down6Chunk6 down6Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk19 : scan (hit6) (downCost.drop 7) 3 52030179 4296292 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk20 : scan (hit6) (downCost.drop 7) 2 40620418 15706053 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk21 : scan (hit6) (downCost.drop 6) 3 52030179 4296292 = false := by
  change scan (hit6) (11409761 :: downCost.drop 7) 3 52030179 4296292 = false
  exact scan_reassemble (hit6) 11409761 (downCost.drop 7) 3 52030179 4296292
    (by decide) (by decide) down6Chunk19 down6Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk22 : scan (hit6) (downCost.drop 6) 2 41015504 15310967 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk23 : scan (hit6) (downCost.drop 5) 3 52030179 4296292 = false := by
  change scan (hit6) (11014675 :: downCost.drop 6) 3 52030179 4296292 = false
  exact scan_reassemble (hit6) 11014675 (downCost.drop 6) 3 52030179 4296292
    (by decide) (by decide) down6Chunk21 down6Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk24 : scan (hit6) (downCost.drop 5) 2 41837325 14489146 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk25 : scan (hit6) (downCost.drop 4) 3 52030179 4296292 = false := by
  change scan (hit6) (10192854 :: downCost.drop 5) 3 52030179 4296292 = false
  exact scan_reassemble (hit6) 10192854 (downCost.drop 5) 3 52030179 4296292
    (by decide) (by decide) down6Chunk23 down6Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk26 : scan (hit6) (downCost.drop 6) 2 43151963 13174508 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk27 : scan (hit6) (downCost.drop 6) 1 32137288 24189183 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk28 : scan (hit6) (downCost.drop 5) 2 43151963 13174508 = false := by
  change scan (hit6) (11014675 :: downCost.drop 6) 2 43151963 13174508 = false
  exact scan_reassemble (hit6) 11014675 (downCost.drop 6) 2 43151963 13174508
    (by decide) (by decide) down6Chunk26 down6Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk29 : scan (hit6) (downCost.drop 5) 1 32959109 23367362 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk30 : scan (hit6) (downCost.drop 4) 2 43151963 13174508 = false := by
  change scan (hit6) (10192854 :: downCost.drop 5) 2 43151963 13174508 = false
  exact scan_reassemble (hit6) 10192854 (downCost.drop 5) 2 43151963 13174508
    (by decide) (by decide) down6Chunk28 down6Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk31 : scan (hit6) (downCost.drop 3) 3 52030179 4296292 = false := by
  change scan (hit6) (8878216 :: downCost.drop 4) 3 52030179 4296292 = false
  exact scan_reassemble (hit6) 8878216 (downCost.drop 4) 3 52030179 4296292
    (by decide) (by decide) down6Chunk25 down6Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk32 : scan (hit6) (downCost.drop 7) 2 43612771 12713700 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk33 : scan (hit6) (downCost.drop 7) 1 32203010 24123461 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk34 : scan (hit6) (downCost.drop 6) 2 43612771 12713700 = false := by
  change scan (hit6) (11409761 :: downCost.drop 7) 2 43612771 12713700 = false
  exact scan_reassemble (hit6) 11409761 (downCost.drop 7) 2 43612771 12713700
    (by decide) (by decide) down6Chunk32 down6Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk35 : scan (hit6) (downCost.drop 6) 1 32598096 23728375 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk36 : scan (hit6) (downCost.drop 5) 2 43612771 12713700 = false := by
  change scan (hit6) (11014675 :: downCost.drop 6) 2 43612771 12713700 = false
  exact scan_reassemble (hit6) 11014675 (downCost.drop 6) 2 43612771 12713700
    (by decide) (by decide) down6Chunk34 down6Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk37 : scan (hit6) (downCost.drop 5) 1 33419917 22906554 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk38 : scan (hit6) (downCost.drop 4) 2 43612771 12713700 = false := by
  change scan (hit6) (10192854 :: downCost.drop 5) 2 43612771 12713700 = false
  exact scan_reassemble (hit6) 10192854 (downCost.drop 5) 2 43612771 12713700
    (by decide) (by decide) down6Chunk36 down6Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk39 : scan (hit6) (downCost.drop 4) 1 34734555 21591916 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk40 : scan (hit6) (downCost.drop 3) 2 43612771 12713700 = false := by
  change scan (hit6) (8878216 :: downCost.drop 4) 2 43612771 12713700 = false
  exact scan_reassemble (hit6) 8878216 (downCost.drop 4) 2 43612771 12713700
    (by decide) (by decide) down6Chunk38 down6Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk41 : scan (hit6) (downCost.drop 2) 3 52030179 4296292 = false := by
  change scan (hit6) (8417408 :: downCost.drop 3) 3 52030179 4296292 = false
  exact scan_reassemble (hit6) 8417408 (downCost.drop 3) 3 52030179 4296292
    (by decide) (by decide) down6Chunk31 down6Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk42 : scan (hit6) (downCost.drop 18) 2 46094952 10231519 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk43 : scan (hit6) (downCost.drop 18) 1 26562999 29763472 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk44 : scan (hit6) (downCost.drop 17) 2 46094952 10231519 = false := by
  change scan (hit6) (19531953 :: downCost.drop 18) 2 46094952 10231519 = false
  exact scan_reassemble (hit6) 19531953 (downCost.drop 18) 2 46094952 10231519
    (by decide) (by decide) down6Chunk42 down6Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk45 : scan (hit6) (downCost.drop 17) 1 26862518 29463953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk46 : scan (hit6) (downCost.drop 16) 2 46094952 10231519 = false := by
  change scan (hit6) (19232434 :: downCost.drop 17) 2 46094952 10231519 = false
  exact scan_reassemble (hit6) 19232434 (downCost.drop 17) 2 46094952 10231519
    (by decide) (by decide) down6Chunk44 down6Chunk45

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk47 : scan (hit6) (downCost.drop 16) 1 27353971 28972500 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk48 : scan (hit6) (downCost.drop 15) 2 46094952 10231519 = false := by
  change scan (hit6) (18740981 :: downCost.drop 16) 2 46094952 10231519 = false
  exact scan_reassemble (hit6) 18740981 (downCost.drop 16) 2 46094952 10231519
    (by decide) (by decide) down6Chunk46 down6Chunk47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk49 : scan (hit6) (downCost.drop 15) 1 27899307 28427164 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk50 : scan (hit6) (downCost.drop 14) 2 46094952 10231519 = false := by
  change scan (hit6) (18195645 :: downCost.drop 15) 2 46094952 10231519 = false
  exact scan_reassemble (hit6) 18195645 (downCost.drop 15) 2 46094952 10231519
    (by decide) (by decide) down6Chunk48 down6Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk51 : scan (hit6) (downCost.drop 14) 1 28093713 28232758 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk52 : scan (hit6) (downCost.drop 13) 2 46094952 10231519 = false := by
  change scan (hit6) (18001239 :: downCost.drop 14) 2 46094952 10231519 = false
  exact scan_reassemble (hit6) 18001239 (downCost.drop 14) 2 46094952 10231519
    (by decide) (by decide) down6Chunk50 down6Chunk51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk53 : scan (hit6) (downCost.drop 13) 1 29166964 27159507 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk54 : scan (hit6) (downCost.drop 12) 2 46094952 10231519 = false := by
  change scan (hit6) (16927988 :: downCost.drop 13) 2 46094952 10231519 = false
  exact scan_reassemble (hit6) 16927988 (downCost.drop 13) 2 46094952 10231519
    (by decide) (by decide) down6Chunk52 down6Chunk53

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk55 : scan (hit6) (downCost.drop 12) 1 29402900 26923571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk56 : scan (hit6) (downCost.drop 11) 2 46094952 10231519 = false := by
  change scan (hit6) (16692052 :: downCost.drop 12) 2 46094952 10231519 = false
  exact scan_reassemble (hit6) 16692052 (downCost.drop 12) 2 46094952 10231519
    (by decide) (by decide) down6Chunk54 down6Chunk55

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk57 : scan (hit6) (downCost.drop 11) 1 29897277 26429194 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk58 : scan (hit6) (downCost.drop 10) 2 46094952 10231519 = false := by
  change scan (hit6) (16197675 :: downCost.drop 11) 2 46094952 10231519 = false
  exact scan_reassemble (hit6) 16197675 (downCost.drop 11) 2 46094952 10231519
    (by decide) (by decide) down6Chunk56 down6Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk59 : scan (hit6) (downCost.drop 10) 1 30156030 26170441 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk60 : scan (hit6) (downCost.drop 9) 2 46094952 10231519 = false := by
  change scan (hit6) (15938922 :: downCost.drop 10) 2 46094952 10231519 = false
  exact scan_reassemble (hit6) 15938922 (downCost.drop 10) 2 46094952 10231519
    (by decide) (by decide) down6Chunk58 down6Chunk59

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk61 : scan (hit6) (downCost.drop 9) 1 31880531 24445940 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk62 : scan (hit6) (downCost.drop 8) 2 46094952 10231519 = false := by
  change scan (hit6) (14214421 :: downCost.drop 9) 2 46094952 10231519 = false
  exact scan_reassemble (hit6) 14214421 (downCost.drop 9) 2 46094952 10231519
    (by decide) (by decide) down6Chunk60 down6Chunk61

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk63 : scan (hit6) (downCost.drop 8) 1 33925756 22400715 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk64 : scan (hit6) (downCost.drop 7) 2 46094952 10231519 = false := by
  change scan (hit6) (12169196 :: downCost.drop 8) 2 46094952 10231519 = false
  exact scan_reassemble (hit6) 12169196 (downCost.drop 8) 2 46094952 10231519
    (by decide) (by decide) down6Chunk62 down6Chunk63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk65 : scan (hit6) (downCost.drop 7) 1 34685191 21641280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk66 : scan (hit6) (downCost.drop 6) 2 46094952 10231519 = false := by
  change scan (hit6) (11409761 :: downCost.drop 7) 2 46094952 10231519 = false
  exact scan_reassemble (hit6) 11409761 (downCost.drop 7) 2 46094952 10231519
    (by decide) (by decide) down6Chunk64 down6Chunk65

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk67 : scan (hit6) (downCost.drop 6) 1 35080277 21246194 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk68 : scan (hit6) (downCost.drop 5) 2 46094952 10231519 = false := by
  change scan (hit6) (11014675 :: downCost.drop 6) 2 46094952 10231519 = false
  exact scan_reassemble (hit6) 11014675 (downCost.drop 6) 2 46094952 10231519
    (by decide) (by decide) down6Chunk66 down6Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk69 : scan (hit6) (downCost.drop 5) 1 35902098 20424373 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk70 : scan (hit6) (downCost.drop 4) 2 46094952 10231519 = false := by
  change scan (hit6) (10192854 :: downCost.drop 5) 2 46094952 10231519 = false
  exact scan_reassemble (hit6) 10192854 (downCost.drop 5) 2 46094952 10231519
    (by decide) (by decide) down6Chunk68 down6Chunk69

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk71 : scan (hit6) (downCost.drop 4) 1 37216736 19109735 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk72 : scan (hit6) (downCost.drop 3) 2 46094952 10231519 = false := by
  change scan (hit6) (8878216 :: downCost.drop 4) 2 46094952 10231519 = false
  exact scan_reassemble (hit6) 8878216 (downCost.drop 4) 2 46094952 10231519
    (by decide) (by decide) down6Chunk70 down6Chunk71

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk73 : scan (hit6) (downCost.drop 3) 1 37677544 18648927 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk74 : scan (hit6) (downCost.drop 2) 2 46094952 10231519 = false := by
  change scan (hit6) (8417408 :: downCost.drop 3) 2 46094952 10231519 = false
  exact scan_reassemble (hit6) 8417408 (downCost.drop 3) 2 46094952 10231519
    (by decide) (by decide) down6Chunk72 down6Chunk73

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk75 : scan (hit6) (downCost.drop 1) 3 52030179 4296292 = false := by
  change scan (hit6) (5935227 :: downCost.drop 2) 3 52030179 4296292 = false
  exact scan_reassemble (hit6) 5935227 (downCost.drop 2) 3 52030179 4296292
    (by decide) (by decide) down6Chunk41 down6Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6 : scan (hit6) (downCost.drop 0) 4 56326471 0 = false := by
  change scan (hit6) (4296292 :: downCost.drop 1) 4 56326471 0 = false
  exact scan_reassemble (hit6) 4296292 (downCost.drop 1) 4 56326471 0
    (by decide) (by decide) down6Chunk18 down6Chunk75

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row6 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=6) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 241599926 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 241599926 105421557 4 6 27527143 49095086 downCost upCost queries hit6 downOrder upOrder qBound
  · exact floor ([4296292,5935227,8417408,8878216] : List ℕ).toFinset downCost.toFinset 4 8878216 27527143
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=6 := by omega
  exact row6 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := SparseExchangePoints.answer
