import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1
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



private def downCost : List ℕ := [9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 150407320+70476004 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 33249228 then (if q < 31300074 then (if q < 30862456 then (if q < 30535790 then (if q < 29760731 then (q == 29700471) else (if q < 30317248 then (q == 29760731) else (q == 30317248))) else (if q < 30552539 then (q == 30535790) else (if q < 30710770 then (q == 30552539) else (q == 30710770)))) else (if q < 31148388 then (if q < 30866319 then (q == 30862456) else (if q < 31041299 then (q == 30866319) else (q == 31041299))) else (if q < 31208648 then (q == 31148388) else (if q < 31283325 then (q == 31208648) else (q == 31283325))))) else (if q < 32374577 then (if q < 31627042 then (if q < 31458305 then (q == 31300074) else (if q < 31518565 then (q == 31458305) else (q == 31518565))) else (if q < 31956183 then (q == 31627042) else (if q < 32310373 then (q == 31956183) else (q == 32310373)))) else (if q < 32923648 then (if q < 32593119 then (q == 32374577) else (if q < 32906222 then (q == 32593119) else (q == 32906222))) else (if q < 32966482 then (q == 32923648) else (if q < 33057908 then (q == 32966482) else (q == 33057908)))))) else (if q < 35444680 then (if q < 33822494 then (if q < 33400914 then (if q < 33265977 then (q == 33249228) else (if q < 33340654 then (q == 33265977) else (q == 33340654))) else (if q < 33579757 then (q == 33400914) else (if q < 33714017 then (q == 33579757) else (q == 33714017)))) else (if q < 34788571 then (if q < 33996763 then (q == 33822494) else (if q < 34013512 then (q == 33996763) else (q == 34013512))) else (if q < 34848831 then (q == 34788571) else (if q < 35023811 then (q == 34848831) else (q == 35023811))))) else (if q < 37502009 then (if q < 35771346 then (if q < 35461429 then (q == 35444680) else (if q < 35596366 then (q == 35461429) else (q == 35596366))) else (if q < 36906160 then (q == 35771346) else (if q < 37219263 then (q == 36906160) else (q == 37219263)))) else (if q < 38309804 then (if q < 37562269 then (q == 37502009) else (if q < 37653695 then (q == 37562269) else (q == 37653695))) else (if q < 39757721 then (if q < 39101612 then (q == 38309804) else (q == 39101612)) else (if q < 41815050 then (q == 39757721) else (q == 41815050)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 150407320 29685641 hit5) (upCost.drop 0) 5 40790363 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 16) 3 41815050 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 16) 2 28228168 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 15) 3 41815050 0 = false := by
  change scan (hit5) (13586882 :: downCost.drop 16) 3 41815050 0 = false
  exact scan_reassemble (hit5) 13586882 (downCost.drop 16) 3 41815050 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 15) 2 28305371 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 14) 3 41815050 0 = false := by
  change scan (hit5) (13509679 :: downCost.drop 15) 3 41815050 0 = false
  exact scan_reassemble (hit5) 13509679 (downCost.drop 15) 3 41815050 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 14) 2 28347365 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 13) 3 41815050 0 = false := by
  change scan (hit5) (13467685 :: downCost.drop 14) 3 41815050 0 = false
  exact scan_reassemble (hit5) 13467685 (downCost.drop 14) 3 41815050 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 13) 2 28438570 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 12) 3 41815050 0 = false := by
  change scan (hit5) (13376480 :: downCost.drop 13) 3 41815050 0 = false
  exact scan_reassemble (hit5) 13376480 (downCost.drop 13) 3 41815050 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 12) 2 28843142 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 11) 3 41815050 0 = false := by
  change scan (hit5) (12971908 :: downCost.drop 12) 3 41815050 0 = false
  exact scan_reassemble (hit5) 12971908 (downCost.drop 12) 3 41815050 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 11) 2 28986289 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 10) 3 41815050 0 = false := by
  change scan (hit5) (12828761 :: downCost.drop 11) 3 41815050 0 = false
  exact scan_reassemble (hit5) 12828761 (downCost.drop 11) 3 41815050 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 10) 2 29227020 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 9) 3 41815050 0 = false := by
  change scan (hit5) (12588030 :: downCost.drop 10) 3 41815050 0 = false
  exact scan_reassemble (hit5) 12588030 (downCost.drop 10) 3 41815050 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 9) 2 29314627 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 8) 3 41815050 0 = false := by
  change scan (hit5) (12500423 :: downCost.drop 9) 3 41815050 0 = false
  exact scan_reassemble (hit5) 12500423 (downCost.drop 9) 3 41815050 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 8) 2 29812891 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 7) 3 41815050 0 = false := by
  change scan (hit5) (12002159 :: downCost.drop 8) 3 41815050 0 = false
  exact scan_reassemble (hit5) 12002159 (downCost.drop 8) 3 41815050 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 7) 2 29925396 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 6) 3 41815050 0 = false := by
  change scan (hit5) (11889654 :: downCost.drop 7) 3 41815050 0 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 7) 3 41815050 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 6) 2 30290761 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 5) 3 41815050 0 = false := by
  change scan (hit5) (11524289 :: downCost.drop 6) 3 41815050 0 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 6) 3 41815050 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 5) 2 30700505 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 4) 3 41815050 0 = false := by
  change scan (hit5) (11114545 :: downCost.drop 5) 3 41815050 0 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 5) 3 41815050 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 5) 2 31000024 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 5) 1 19885479 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 4) 2 31000024 10815026 = false := by
  change scan (hit5) (11114545 :: downCost.drop 5) 2 31000024 10815026 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 5) 2 31000024 10815026
    (by decide) (by decide) down5Chunk25 down5Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 3) 3 41815050 0 = false := by
  change scan (hit5) (10815026 :: downCost.drop 4) 3 41815050 0 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 4) 3 41815050 0
    (by decide) (by decide) down5Chunk24 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 5) 2 31491477 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 5) 1 20376932 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 4) 2 31491477 10323573 = false := by
  change scan (hit5) (11114545 :: downCost.drop 5) 2 31491477 10323573 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 5) 2 31491477 10323573
    (by decide) (by decide) down5Chunk29 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 4) 1 20676451 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 3) 2 31491477 10323573 = false := by
  change scan (hit5) (10815026 :: downCost.drop 4) 2 31491477 10323573 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 4) 2 31491477 10323573
    (by decide) (by decide) down5Chunk31 down5Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 2) 3 41815050 0 = false := by
  change scan (hit5) (10323573 :: downCost.drop 3) 3 41815050 0 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 3) 3 41815050 0
    (by decide) (by decide) down5Chunk28 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 5) 2 32036813 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 5) 1 20922268 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 4) 2 32036813 9778237 = false := by
  change scan (hit5) (11114545 :: downCost.drop 5) 2 32036813 9778237 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 5) 2 32036813 9778237
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 4) 1 21221787 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 3) 2 32036813 9778237 = false := by
  change scan (hit5) (10815026 :: downCost.drop 4) 2 32036813 9778237 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 4) 2 32036813 9778237
    (by decide) (by decide) down5Chunk37 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 3) 1 21713240 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 2) 2 32036813 9778237 = false := by
  change scan (hit5) (10323573 :: downCost.drop 3) 2 32036813 9778237 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 3) 2 32036813 9778237
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 1) 3 41815050 0 = false := by
  change scan (hit5) (9778237 :: downCost.drop 2) 3 41815050 0 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 2) 3 41815050 0
    (by decide) (by decide) down5Chunk34 down5Chunk41

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 5) 2 32231219 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 5) 1 21116674 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 4) 2 32231219 9583831 = false := by
  change scan (hit5) (11114545 :: downCost.drop 5) 2 32231219 9583831 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 5) 2 32231219 9583831
    (by decide) (by decide) down5Chunk43 down5Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 4) 1 21416193 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 3) 2 32231219 9583831 = false := by
  change scan (hit5) (10815026 :: downCost.drop 4) 2 32231219 9583831 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 4) 2 32231219 9583831
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 3) 1 21907646 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 2) 2 32231219 9583831 = false := by
  change scan (hit5) (10323573 :: downCost.drop 3) 2 32231219 9583831 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 3) 2 32231219 9583831
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 2) 1 22452982 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 1) 2 32231219 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 2) 2 32231219 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 2) 2 32231219 9583831
    (by decide) (by decide) down5Chunk49 down5Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 41815050 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 1) 3 41815050 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 1) 3 41815050 0
    (by decide) (by decide) down5Chunk42 down5Chunk51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 150407320 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 150407320 70476004 3 5 29685641 28660954 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([9583831,9778237,10323573] : List ℕ).toFinset downCost.toFinset 3 10323573 29685641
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := SparseExchangePoints.answer
