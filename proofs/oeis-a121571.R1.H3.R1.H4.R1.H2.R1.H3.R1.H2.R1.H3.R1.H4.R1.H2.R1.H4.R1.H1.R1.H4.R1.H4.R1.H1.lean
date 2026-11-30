import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1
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



private def downCost : List ℕ := [7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
private def upCost : List ℕ := [2482181,4121116,5878950,7761299,8417408,10474737,11922654,12670189,16652701,22956131,24923122,25935510,28019319,35959209,39685480,46353853,47758671,50641668,55153790,61532184,66597817,71913893,75601084,81352677,89446643,93681496,102539710,114367759,116837373,129723944,132411344,140699922,146417781,155289836,167685426,174132387,177419440,184122539,205290708,220315550,228111025,244283731,252667298,265623175,292945058,297686297,342869855,358969263,387004331,404566435,422699094,428872213,447784652,480643305,501181736,522353146,529553166,551588596,574287245,589794634,597662289,646494914,689374140,698194471,716083718,743546803,771777435,781360657,840713652,861216957,892660769,935894595,992089751,1038811605,1099480304,1149872922,1188775279,1228644767,1255769566,1311348856,1354215641,1383365542]
private def queries : List ℕ := [216570283,220883324]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 145918307+74965017 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 35772338 then (if q < 33755729 then (if q < 33159203 then (if q < 32550549 then (if q < 32267803 then (if q < 32133543 then (q == 32132155) else (q == 32133543)) else (if q < 32486345 then (q == 32267803) else (q == 32486345))) else (if q < 32816874 then (if q < 32610809 then (q == 32550549) else (q == 32610809)) else (if q < 33099620 then (q == 32816874) else (if q < 33142454 then (q == 33099620) else (q == 33142454))))) else (if q < 33402617 then (if q < 33233880 then (if q < 33159880 then (q == 33159203) else (q == 33159880)) else (if q < 33294140 then (q == 33233880) else (q == 33294140))) else (if q < 33472983 then (if q < 33441949 then (q == 33402617) else (q == 33441949)) else (if q < 33576886 then (q == 33472983) else (if q < 33593635 then (q == 33576886) else (q == 33593635)))))) else (if q < 34249744 then (if q < 33907415 then (if q < 33889989 then (if q < 33772478 then (q == 33755729) else (q == 33772478)) else (if q < 33906738 then (q == 33889989) else (q == 33906738))) else (if q < 34058726 then (if q < 33998466 then (q == 33907415) else (q == 33998466)) else (if q < 34150152 then (q == 34058726) else (if q < 34189484 then (q == 34150152) else (q == 34189484))))) else (if q < 35351469 then (if q < 35024803 then (if q < 34806261 then (q == 34249744) else (q == 34806261)) else (if q < 35041552 then (q == 35024803) else (if q < 35199783 then (q == 35041552) else (q == 35199783)))) else (if q < 35530312 then (if q < 35355332 then (q == 35351469) else (q == 35355332)) else (if q < 35637401 then (q == 35530312) else (if q < 35697661 then (q == 35637401) else (q == 35697661))))))) else (if q < 38311507 then (if q < 37395235 then (if q < 36116055 then (if q < 35947318 then (if q < 35789087 then (q == 35772338) else (q == 35789087)) else (if q < 36007578 then (q == 35947318) else (q == 36007578))) else (if q < 36799386 then (if q < 36445196 then (q == 36116055) else (q == 36445196)) else (if q < 36863590 then (q == 36799386) else (if q < 37082132 then (q == 36863590) else (q == 37082132))))) else (if q < 37754990 then (if q < 37455495 then (if q < 37412661 then (q == 37395235) else (q == 37412661)) else (if q < 37546921 then (q == 37455495) else (if q < 37738241 then (q == 37546921) else (q == 37738241)))) else (if q < 37889927 then (if q < 37829667 then (q == 37754990) else (q == 37829667)) else (if q < 38068770 then (q == 37889927) else (if q < 38203030 then (q == 38068770) else (q == 38203030)))))) else (if q < 40260359 then (if q < 39337844 then (if q < 38502525 then (if q < 38485776 then (q == 38311507) else (q == 38485776)) else (if q < 39277584 then (q == 38502525) else (q == 39277584))) else (if q < 39933693 then (if q < 39512824 then (q == 39337844) else (q == 39512824)) else (if q < 39950442 then (q == 39933693) else (if q < 40085379 then (q == 39950442) else (q == 40085379))))) else (if q < 42142708 then (if q < 41708276 then (if q < 41395173 then (q == 40260359) else (q == 41395173)) else (if q < 41991022 then (q == 41708276) else (if q < 42051282 then (q == 41991022) else (q == 42051282)))) else (if q < 43590625 then (if q < 42798817 then (q == 42142708) else (q == 42798817)) else (if q < 44246734 then (q == 43590625) else (if q < 46304063 then (q == 44246734) else (q == 46304063))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 145918307 32087005 hit5) (upCost.drop 0) 5 42878012 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 5) 4 46304063 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 6) 3 36720232 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 6) 2 26941995 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 5) 3 36720232 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 3 36720232 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 3 36720232 9583831
    (by decide) (by decide) down5Chunk1 down5Chunk2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 4) 4 46304063 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 4 46304063 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 4 46304063 0
    (by decide) (by decide) down5Chunk0 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 7) 3 37793483 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 7) 2 27469910 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 6) 3 37793483 8510580 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 3 37793483 8510580 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 3 37793483 8510580
    (by decide) (by decide) down5Chunk5 down5Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 6) 2 28015246 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 5) 3 37793483 8510580 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 3 37793483 8510580 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 3 37793483 8510580
    (by decide) (by decide) down5Chunk7 down5Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 9) 2 28209652 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 9) 1 17095107 29208956 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 8) 2 28209652 18094411 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 28209652 18094411 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 28209652 18094411
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 8) 1 17394626 28909437 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 7) 2 28209652 18094411 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 28209652 18094411 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 28209652 18094411
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 7) 1 17886079 28417984 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 6) 2 28209652 18094411 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 28209652 18094411 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 28209652 18094411
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 6) 1 18431415 27872648 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 5) 2 28209652 18094411 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 28209652 18094411 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 28209652 18094411
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 4) 3 37793483 8510580 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 3 37793483 8510580 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 3 37793483 8510580
    (by decide) (by decide) down5Chunk9 down5Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 3) 4 46304063 0 = false := by
  change scan (hit5) (8510580 :: downCost.drop 4) 4 46304063 0 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 4) 4 46304063 0
    (by decide) (by decide) down5Chunk4 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 8) 3 38029419 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 8) 2 27214393 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 7) 3 38029419 8274644 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 3 38029419 8274644 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 3 38029419 8274644
    (by decide) (by decide) down5Chunk21 down5Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 7) 2 27705846 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 6) 3 38029419 8274644 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 3 38029419 8274644 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 3 38029419 8274644
    (by decide) (by decide) down5Chunk23 down5Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 9) 2 28251182 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 9) 1 17136637 29167426 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 8) 2 28251182 18052881 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 28251182 18052881 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 28251182 18052881
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 8) 1 17436156 28867907 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 7) 2 28251182 18052881 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 28251182 18052881 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 28251182 18052881
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 7) 1 17927609 28376454 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 6) 2 28251182 18052881 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 28251182 18052881 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 28251182 18052881
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 5) 3 38029419 8274644 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 3 38029419 8274644 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 3 38029419 8274644
    (by decide) (by decide) down5Chunk25 down5Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 9) 2 28445588 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 9) 1 17331043 28973020 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 8) 2 28445588 17858475 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 28445588 17858475 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 28445588 17858475
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 8) 1 17630562 28673501 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 7) 2 28445588 17858475 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 28445588 17858475 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 28445588 17858475
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 7) 1 18122015 28182048 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 6) 2 28445588 17858475 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 28445588 17858475 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 28445588 17858475
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 6) 1 18667351 27636712 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 5) 2 28445588 17858475 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 28445588 17858475 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 28445588 17858475
    (by decide) (by decide) down5Chunk40 down5Chunk41

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 4) 3 38029419 8274644 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 3 38029419 8274644 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 3 38029419 8274644
    (by decide) (by decide) down5Chunk33 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 9) 2 29518839 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 9) 1 18404294 27899769 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 8) 2 29518839 16785224 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 29518839 16785224 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 29518839 16785224
    (by decide) (by decide) down5Chunk44 down5Chunk45

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 8) 1 18703813 27600250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 7) 2 29518839 16785224 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 29518839 16785224 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 29518839 16785224
    (by decide) (by decide) down5Chunk46 down5Chunk47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 7) 1 19195266 27108797 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 6) 2 29518839 16785224 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 29518839 16785224 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 29518839 16785224
    (by decide) (by decide) down5Chunk48 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 6) 1 19740602 26563461 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 5) 2 29518839 16785224 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 29518839 16785224 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 29518839 16785224
    (by decide) (by decide) down5Chunk50 down5Chunk51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 5) 1 19935008 26369055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 4) 2 29518839 16785224 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 2 29518839 16785224 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 2 29518839 16785224
    (by decide) (by decide) down5Chunk52 down5Chunk53

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 3) 3 38029419 8274644 = false := by
  change scan (hit5) (8510580 :: downCost.drop 4) 3 38029419 8274644 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 4) 3 38029419 8274644
    (by decide) (by decide) down5Chunk43 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 2) 4 46304063 0 = false := by
  change scan (hit5) (8274644 :: downCost.drop 3) 4 46304063 0 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 3) 4 46304063 0
    (by decide) (by decide) down5Chunk20 down5Chunk55

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 8) 3 38523796 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 8) 2 27708770 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 7) 3 38523796 7780267 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 3 38523796 7780267 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 3 38523796 7780267
    (by decide) (by decide) down5Chunk57 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 9) 2 28200223 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 9) 1 17085678 29218385 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 8) 2 28200223 18103840 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 28200223 18103840 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 28200223 18103840
    (by decide) (by decide) down5Chunk60 down5Chunk61

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 8) 1 17385197 28918866 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 7) 2 28200223 18103840 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 28200223 18103840 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 28200223 18103840
    (by decide) (by decide) down5Chunk62 down5Chunk63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 6) 3 38523796 7780267 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 3 38523796 7780267 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 3 38523796 7780267
    (by decide) (by decide) down5Chunk59 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 9) 2 28745559 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 9) 1 17631014 28673049 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 8) 2 28745559 17558504 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 28745559 17558504 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 28745559 17558504
    (by decide) (by decide) down5Chunk66 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 8) 1 17930533 28373530 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 7) 2 28745559 17558504 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 28745559 17558504 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 28745559 17558504
    (by decide) (by decide) down5Chunk68 down5Chunk69

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 7) 1 18421986 27882077 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 6) 2 28745559 17558504 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 28745559 17558504 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 28745559 17558504
    (by decide) (by decide) down5Chunk70 down5Chunk71

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 5) 3 38523796 7780267 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 3 38523796 7780267 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 3 38523796 7780267
    (by decide) (by decide) down5Chunk65 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 9) 2 28939965 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 9) 1 17825420 28478643 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 8) 2 28939965 17364098 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 28939965 17364098 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 28939965 17364098
    (by decide) (by decide) down5Chunk74 down5Chunk75

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 8) 1 18124939 28179124 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 7) 2 28939965 17364098 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 28939965 17364098 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 28939965 17364098
    (by decide) (by decide) down5Chunk76 down5Chunk77

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 7) 1 18616392 27687671 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 6) 2 28939965 17364098 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 28939965 17364098 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 28939965 17364098
    (by decide) (by decide) down5Chunk78 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 6) 1 19161728 27142335 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 5) 2 28939965 17364098 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 28939965 17364098 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 28939965 17364098
    (by decide) (by decide) down5Chunk80 down5Chunk81

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 4) 3 38523796 7780267 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 3 38523796 7780267 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 3 38523796 7780267
    (by decide) (by decide) down5Chunk73 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 9) 2 30013216 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 9) 1 18898671 27405392 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 8) 2 30013216 16290847 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 30013216 16290847 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 30013216 16290847
    (by decide) (by decide) down5Chunk84 down5Chunk85

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 8) 1 19198190 27105873 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 7) 2 30013216 16290847 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 30013216 16290847 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 30013216 16290847
    (by decide) (by decide) down5Chunk86 down5Chunk87

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 7) 1 19689643 26614420 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 6) 2 30013216 16290847 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 30013216 16290847 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 30013216 16290847
    (by decide) (by decide) down5Chunk88 down5Chunk89

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 6) 1 20234979 26069084 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 5) 2 30013216 16290847 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 30013216 16290847 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 30013216 16290847
    (by decide) (by decide) down5Chunk90 down5Chunk91

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 5) 1 20429385 25874678 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 4) 2 30013216 16290847 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 2 30013216 16290847 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 2 30013216 16290847
    (by decide) (by decide) down5Chunk92 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 3) 3 38523796 7780267 = false := by
  change scan (hit5) (8510580 :: downCost.drop 4) 3 38523796 7780267 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 4) 3 38523796 7780267
    (by decide) (by decide) down5Chunk83 down5Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 9) 2 30249152 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 9) 1 19134607 27169456 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 8) 2 30249152 16054911 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 30249152 16054911 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 30249152 16054911
    (by decide) (by decide) down5Chunk96 down5Chunk97

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 8) 1 19434126 26869937 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 7) 2 30249152 16054911 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 30249152 16054911 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 30249152 16054911
    (by decide) (by decide) down5Chunk98 down5Chunk99

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 7) 1 19925579 26378484 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 6) 2 30249152 16054911 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 30249152 16054911 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 30249152 16054911
    (by decide) (by decide) down5Chunk100 down5Chunk101

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 6) 1 20470915 25833148 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 5) 2 30249152 16054911 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 30249152 16054911 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 30249152 16054911
    (by decide) (by decide) down5Chunk102 down5Chunk103

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 5) 1 20665321 25638742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 4) 2 30249152 16054911 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 2 30249152 16054911 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 2 30249152 16054911
    (by decide) (by decide) down5Chunk104 down5Chunk105

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 4) 1 21738572 24565491 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 3) 2 30249152 16054911 = false := by
  change scan (hit5) (8510580 :: downCost.drop 4) 2 30249152 16054911 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 4) 2 30249152 16054911
    (by decide) (by decide) down5Chunk106 down5Chunk107

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 2) 3 38523796 7780267 = false := by
  change scan (hit5) (8274644 :: downCost.drop 3) 3 38523796 7780267 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 3) 3 38523796 7780267
    (by decide) (by decide) down5Chunk95 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 1) 4 46304063 0 = false := by
  change scan (hit5) (7780267 :: downCost.drop 2) 4 46304063 0 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 2) 4 46304063 0
    (by decide) (by decide) down5Chunk56 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 9) 3 38782549 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 9) 2 27668004 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 8) 3 38782549 7521514 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 3 38782549 7521514 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 3 38782549 7521514
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 8) 2 27967523 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 7) 3 38782549 7521514 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 3 38782549 7521514 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 3 38782549 7521514
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 9) 2 28458976 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 9) 1 17344431 28959632 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 8) 2 28458976 17845087 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 28458976 17845087 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 28458976 17845087
    (by decide) (by decide) down5Chunk116 down5Chunk117

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 8) 1 17643950 28660113 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 7) 2 28458976 17845087 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 28458976 17845087 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 28458976 17845087
    (by decide) (by decide) down5Chunk118 down5Chunk119

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 6) 3 38782549 7521514 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 3 38782549 7521514 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 3 38782549 7521514
    (by decide) (by decide) down5Chunk115 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 9) 2 29004312 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 9) 1 17889767 28414296 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 8) 2 29004312 17299751 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 29004312 17299751 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 29004312 17299751
    (by decide) (by decide) down5Chunk122 down5Chunk123

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 8) 1 18189286 28114777 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 7) 2 29004312 17299751 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 29004312 17299751 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 29004312 17299751
    (by decide) (by decide) down5Chunk124 down5Chunk125

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 7) 1 18680739 27623324 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 6) 2 29004312 17299751 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 29004312 17299751 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 29004312 17299751
    (by decide) (by decide) down5Chunk126 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 5) 3 38782549 7521514 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 3 38782549 7521514 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 3 38782549 7521514
    (by decide) (by decide) down5Chunk121 down5Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 9) 2 29198718 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 9) 1 18084173 28219890 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 8) 2 29198718 17105345 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 29198718 17105345 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 29198718 17105345
    (by decide) (by decide) down5Chunk130 down5Chunk131

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 8) 1 18383692 27920371 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 7) 2 29198718 17105345 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 29198718 17105345 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 29198718 17105345
    (by decide) (by decide) down5Chunk132 down5Chunk133

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 7) 1 18875145 27428918 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 6) 2 29198718 17105345 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 29198718 17105345 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 29198718 17105345
    (by decide) (by decide) down5Chunk134 down5Chunk135

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 6) 1 19420481 26883582 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 5) 2 29198718 17105345 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 29198718 17105345 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 29198718 17105345
    (by decide) (by decide) down5Chunk136 down5Chunk137

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 4) 3 38782549 7521514 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 3 38782549 7521514 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 3 38782549 7521514
    (by decide) (by decide) down5Chunk129 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 9) 2 30271969 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 9) 1 19157424 27146639 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 8) 2 30271969 16032094 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 30271969 16032094 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 30271969 16032094
    (by decide) (by decide) down5Chunk140 down5Chunk141

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 8) 1 19456943 26847120 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 7) 2 30271969 16032094 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 30271969 16032094 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 30271969 16032094
    (by decide) (by decide) down5Chunk142 down5Chunk143

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 7) 1 19948396 26355667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 6) 2 30271969 16032094 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 30271969 16032094 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 30271969 16032094
    (by decide) (by decide) down5Chunk144 down5Chunk145

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 6) 1 20493732 25810331 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 5) 2 30271969 16032094 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 30271969 16032094 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 30271969 16032094
    (by decide) (by decide) down5Chunk146 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 5) 1 20688138 25615925 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 4) 2 30271969 16032094 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 2 30271969 16032094 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 2 30271969 16032094
    (by decide) (by decide) down5Chunk148 down5Chunk149

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 3) 3 38782549 7521514 = false := by
  change scan (hit5) (8510580 :: downCost.drop 4) 3 38782549 7521514 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 4) 3 38782549 7521514
    (by decide) (by decide) down5Chunk139 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 9) 2 30507905 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 9) 1 19393360 26910703 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 8) 2 30507905 15796158 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 30507905 15796158 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 30507905 15796158
    (by decide) (by decide) down5Chunk152 down5Chunk153

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 8) 1 19692879 26611184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 7) 2 30507905 15796158 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 30507905 15796158 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 30507905 15796158
    (by decide) (by decide) down5Chunk154 down5Chunk155

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 7) 1 20184332 26119731 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 6) 2 30507905 15796158 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 30507905 15796158 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 30507905 15796158
    (by decide) (by decide) down5Chunk156 down5Chunk157

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 6) 1 20729668 25574395 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 5) 2 30507905 15796158 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 30507905 15796158 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 30507905 15796158
    (by decide) (by decide) down5Chunk158 down5Chunk159

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 5) 1 20924074 25379989 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 4) 2 30507905 15796158 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 2 30507905 15796158 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 2 30507905 15796158
    (by decide) (by decide) down5Chunk160 down5Chunk161

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 4) 1 21997325 24306738 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 3) 2 30507905 15796158 = false := by
  change scan (hit5) (8510580 :: downCost.drop 4) 2 30507905 15796158 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 4) 2 30507905 15796158
    (by decide) (by decide) down5Chunk162 down5Chunk163

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 2) 3 38782549 7521514 = false := by
  change scan (hit5) (8274644 :: downCost.drop 3) 3 38782549 7521514 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 3) 3 38782549 7521514
    (by decide) (by decide) down5Chunk151 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 9) 2 31002282 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 9) 1 19887737 26416326 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 8) 2 31002282 15301781 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 31002282 15301781 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 31002282 15301781
    (by decide) (by decide) down5Chunk166 down5Chunk167

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 8) 1 20187256 26116807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 7) 2 31002282 15301781 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 31002282 15301781 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 31002282 15301781
    (by decide) (by decide) down5Chunk168 down5Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 7) 1 20678709 25625354 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 6) 2 31002282 15301781 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 31002282 15301781 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 31002282 15301781
    (by decide) (by decide) down5Chunk170 down5Chunk171

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 6) 1 21224045 25080018 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 5) 2 31002282 15301781 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 31002282 15301781 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 31002282 15301781
    (by decide) (by decide) down5Chunk172 down5Chunk173

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 5) 1 21418451 24885612 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 4) 2 31002282 15301781 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 2 31002282 15301781 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 2 31002282 15301781
    (by decide) (by decide) down5Chunk174 down5Chunk175

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 4) 1 22491702 23812361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 3) 2 31002282 15301781 = false := by
  change scan (hit5) (8510580 :: downCost.drop 4) 2 31002282 15301781 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 4) 2 31002282 15301781
    (by decide) (by decide) down5Chunk176 down5Chunk177

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 3) 1 22727638 23576425 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 2) 2 31002282 15301781 = false := by
  change scan (hit5) (8274644 :: downCost.drop 3) 2 31002282 15301781 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 3) 2 31002282 15301781
    (by decide) (by decide) down5Chunk178 down5Chunk179

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 1) 3 38782549 7521514 = false := by
  change scan (hit5) (7780267 :: downCost.drop 2) 3 38782549 7521514 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 2) 3 38782549 7521514
    (by decide) (by decide) down5Chunk165 down5Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 4 46304063 0 = false := by
  change scan (hit5) (7521514 :: downCost.drop 1) 4 46304063 0 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 1) 4 46304063 0
    (by decide) (by decide) down5Chunk110 down5Chunk181

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 145918307 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 145918307 74965017 4 5 32087005 28660954 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([7521514,7780267,8274644,8510580] : List ℕ).toFinset downCost.toFinset 4 8510580 32087005
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950,7761299,8417408] : List ℕ).toFinset upCost.toFinset 5 8417408 28660954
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1.H1 := SparseExchangePoints.answer
