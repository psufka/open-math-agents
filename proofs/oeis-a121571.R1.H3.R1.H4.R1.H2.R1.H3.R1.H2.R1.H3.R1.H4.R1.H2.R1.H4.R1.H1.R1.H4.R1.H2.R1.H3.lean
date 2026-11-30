import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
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



private def downCost : List ℕ := [7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 150635161+70248163 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 29038875 then (if q < 26667766 then (if q < 25355497 then (if q < 24937103 then (if q < 24802843 then (if q < 24703251 then (q == 24594774) else (if q < 24742583 then (q == 24703251) else (q == 24742583))) else (if q < 24877520 then (if q < 24876843 then (q == 24802843) else (q == 24876843)) else (if q < 24894269 then (q == 24877520) else (q == 24894269)))) else (if q < 25081495 then (if q < 25028831 then (q == 24937103) else (if q < 25045580 then (q == 25028831) else (q == 25045580))) else (if q < 25180517 then (if q < 25120257 then (q == 25081495) else (q == 25120257)) else (if q < 25219849 then (q == 25180517) else (q == 25219849))))) else (if q < 26321574 then (if q < 25776366 then (if q < 25359360 then (q == 25355497) else (if q < 25550378 then (q == 25359360) else (q == 25550378))) else (if q < 25904568 then (if q < 25793115 then (q == 25776366) else (q == 25793115)) else (if q < 26011657 then (q == 25904568) else (q == 26011657)))) else (if q < 26392377 then (if q < 26325437 then (q == 26321574) else (if q < 26342186 then (q == 26325437) else (q == 26342186))) else (if q < 26560677 then (if q < 26500417 then (q == 26392377) else (q == 26500417)) else (if q < 26652103 then (q == 26560677) else (q == 26652103)))))) else (if q < 27769491 then (if q < 27048486 then (if q < 26819452 then (if q < 26759192 then (q == 26667766) else (if q < 26803414 then (q == 26759192) else (q == 26803414))) else (if q < 26994432 then (if q < 26977683 then (q == 26819452) else (q == 26977683)) else (if q < 26998295 then (q == 26994432) else (q == 26998295)))) else (if q < 27308212 then (if q < 27086160 then (q == 27048486) else (if q < 27237846 then (q == 27086160) else (q == 27237846))) else (if q < 27416689 then (if q < 27415301 then (q == 27308212) else (q == 27415301)) else (if q < 27550949 then (q == 27416689) else (q == 27550949))))) else (if q < 28443026 then (if q < 28100020 then (if q < 27833695 then (q == 27769491) else (if q < 27893955 then (q == 27833695) else (q == 27893955))) else (if q < 28425600 then (if q < 28382766 then (q == 28100020) else (q == 28382766)) else (if q < 28442349 then (q == 28425600) else (q == 28442349)))) else (if q < 28725095 then (if q < 28577286 then (if q < 28517026 then (q == 28443026) else (q == 28517026)) else (if q < 28685763 then (q == 28577286) else (q == 28685763))) else (if q < 28860032 then (if q < 28756129 then (q == 28725095) else (q == 28756129)) else (if q < 28876781 then (q == 28860032) else (q == 28876781))))))) else (if q < 32678381 then (if q < 30634615 then (if q < 29433298 then (if q < 29189884 then (if q < 29055624 then (q == 29038875) else (if q < 29173135 then (q == 29055624) else (q == 29173135))) else (if q < 29281612 then (if q < 29190561 then (q == 29189884) else (q == 29190561)) else (if q < 29341872 then (q == 29281612) else (q == 29341872)))) else (if q < 30089407 then (if q < 29472630 then (q == 29433298) else (if q < 29532890 then (q == 29472630) else (q == 29532890))) else (if q < 30324698 then (if q < 30307949 then (q == 30089407) else (q == 30307949)) else (if q < 30482929 then (q == 30324698) else (q == 30482929))))) else (if q < 31230464 then (if q < 30920547 then (if q < 30638478 then (q == 30634615) else (if q < 30813458 then (q == 30638478) else (q == 30813458))) else (if q < 31055484 then (if q < 30980807 then (q == 30920547) else (q == 30980807)) else (if q < 31072233 then (q == 31055484) else (q == 31072233)))) else (if q < 31728342 then (if q < 31290724 then (q == 31230464) else (if q < 31399201 then (q == 31290724) else (q == 31399201))) else (if q < 32146736 then (if q < 32082532 then (q == 31728342) else (q == 32082532)) else (if q < 32365278 then (q == 32146736) else (q == 32365278)))))) else (if q < 34620990 then (if q < 33173073 then (if q < 32830067 then (if q < 32695807 then (q == 32678381) else (if q < 32738641 then (q == 32695807) else (q == 32738641))) else (if q < 33038136 then (if q < 33021387 then (q == 32830067) else (q == 33021387)) else (if q < 33112813 then (q == 33038136) else (q == 33112813)))) else (if q < 33594653 then (if q < 33351916 then (q == 33173073) else (if q < 33486176 then (q == 33351916) else (q == 33486176))) else (if q < 33785671 then (if q < 33768922 then (q == 33594653) else (q == 33768922)) else (if q < 34560730 then (q == 33785671) else (q == 34560730))))) else (if q < 36991422 then (if q < 35233588 then (if q < 34795970 then (q == 34620990) else (if q < 35216839 then (q == 34795970) else (q == 35216839))) else (if q < 35543505 then (if q < 35368525 then (q == 35233588) else (q == 35368525)) else (if q < 36678319 then (q == 35543505) else (q == 36678319)))) else (if q < 38081963 then (if q < 37334428 then (if q < 37274168 then (q == 36991422) else (q == 37274168)) else (if q < 37425854 then (q == 37334428) else (q == 37425854))) else (if q < 39529880 then (if q < 38873771 then (q == 38081963) else (q == 38873771)) else (if q < 41587209 then (q == 39529880) else (q == 41587209))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 150635161 24565491 hit5) (upCost.drop 0) 5 45682672 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 17) 3 41587209 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 17) 2 28119524 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 16) 3 41587209 0 = false := by
  change scan (hit5) (13467685 :: downCost.drop 17) 3 41587209 0 = false
  exact scan_reassemble (hit5) 13467685 (downCost.drop 17) 3 41587209 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 16) 2 28210729 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 15) 3 41587209 0 = false := by
  change scan (hit5) (13376480 :: downCost.drop 16) 3 41587209 0 = false
  exact scan_reassemble (hit5) 13376480 (downCost.drop 16) 3 41587209 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 15) 2 28615301 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 14) 3 41587209 0 = false := by
  change scan (hit5) (12971908 :: downCost.drop 15) 3 41587209 0 = false
  exact scan_reassemble (hit5) 12971908 (downCost.drop 15) 3 41587209 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 14) 2 28758448 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 13) 3 41587209 0 = false := by
  change scan (hit5) (12828761 :: downCost.drop 14) 3 41587209 0 = false
  exact scan_reassemble (hit5) 12828761 (downCost.drop 14) 3 41587209 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 13) 2 28999179 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 12) 3 41587209 0 = false := by
  change scan (hit5) (12588030 :: downCost.drop 13) 3 41587209 0 = false
  exact scan_reassemble (hit5) 12588030 (downCost.drop 13) 3 41587209 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 12) 2 29086786 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 11) 3 41587209 0 = false := by
  change scan (hit5) (12500423 :: downCost.drop 12) 3 41587209 0 = false
  exact scan_reassemble (hit5) 12500423 (downCost.drop 12) 3 41587209 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 11) 2 29585050 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 10) 3 41587209 0 = false := by
  change scan (hit5) (12002159 :: downCost.drop 11) 3 41587209 0 = false
  exact scan_reassemble (hit5) 12002159 (downCost.drop 11) 3 41587209 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 10) 2 29697555 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 9) 3 41587209 0 = false := by
  change scan (hit5) (11889654 :: downCost.drop 10) 3 41587209 0 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 10) 3 41587209 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 9) 2 30062920 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 8) 3 41587209 0 = false := by
  change scan (hit5) (11524289 :: downCost.drop 9) 3 41587209 0 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 9) 3 41587209 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 8) 2 30472664 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 7) 3 41587209 0 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 3 41587209 0 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 3 41587209 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 8) 2 30772183 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 8) 1 19657638 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 7) 2 30772183 10815026 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 30772183 10815026 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 30772183 10815026
    (by decide) (by decide) down5Chunk21 down5Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 6) 3 41587209 0 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 3 41587209 0 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 3 41587209 0
    (by decide) (by decide) down5Chunk20 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 8) 2 31263636 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 8) 1 20149091 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 7) 2 31263636 10323573 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 31263636 10323573 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 31263636 10323573
    (by decide) (by decide) down5Chunk25 down5Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 7) 1 20448610 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 6) 2 31263636 10323573 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 2 31263636 10323573 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 2 31263636 10323573
    (by decide) (by decide) down5Chunk27 down5Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 5) 3 41587209 0 = false := by
  change scan (hit5) (10323573 :: downCost.drop 6) 3 41587209 0 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 6) 3 41587209 0
    (by decide) (by decide) down5Chunk24 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 8) 2 31808972 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 8) 1 20694427 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 7) 2 31808972 9778237 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 31808972 9778237 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 31808972 9778237
    (by decide) (by decide) down5Chunk31 down5Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 7) 1 20993946 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 6) 2 31808972 9778237 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 2 31808972 9778237 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 2 31808972 9778237
    (by decide) (by decide) down5Chunk33 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 6) 1 21485399 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 5) 2 31808972 9778237 = false := by
  change scan (hit5) (10323573 :: downCost.drop 6) 2 31808972 9778237 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 6) 2 31808972 9778237
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 4) 3 41587209 0 = false := by
  change scan (hit5) (9778237 :: downCost.drop 5) 3 41587209 0 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 5) 3 41587209 0
    (by decide) (by decide) down5Chunk30 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 8) 2 32003378 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 8) 1 20888833 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 7) 2 32003378 9583831 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 32003378 9583831 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 32003378 9583831
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 7) 1 21188352 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 6) 2 32003378 9583831 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 2 32003378 9583831 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 2 32003378 9583831
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 6) 1 21679805 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 5) 2 32003378 9583831 = false := by
  change scan (hit5) (10323573 :: downCost.drop 6) 2 32003378 9583831 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 6) 2 32003378 9583831
    (by decide) (by decide) down5Chunk43 down5Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 5) 1 22225141 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 4) 2 32003378 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 5) 2 32003378 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 5) 2 32003378 9583831
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 3) 3 41587209 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 4) 3 41587209 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 4) 3 41587209 0
    (by decide) (by decide) down5Chunk38 down5Chunk47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 8) 2 33076629 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 8) 1 21962084 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 7) 2 33076629 8510580 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 33076629 8510580 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 33076629 8510580
    (by decide) (by decide) down5Chunk49 down5Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 7) 1 22261603 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 6) 2 33076629 8510580 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 2 33076629 8510580 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 2 33076629 8510580
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 6) 1 22753056 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 5) 2 33076629 8510580 = false := by
  change scan (hit5) (10323573 :: downCost.drop 6) 2 33076629 8510580 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 6) 2 33076629 8510580
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 5) 1 23298392 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 4) 2 33076629 8510580 = false := by
  change scan (hit5) (9778237 :: downCost.drop 5) 2 33076629 8510580 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 5) 2 33076629 8510580
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 4) 1 23492798 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 3) 2 33076629 8510580 = false := by
  change scan (hit5) (9583831 :: downCost.drop 4) 2 33076629 8510580 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 4) 2 33076629 8510580
    (by decide) (by decide) down5Chunk57 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 2) 3 41587209 0 = false := by
  change scan (hit5) (8510580 :: downCost.drop 3) 3 41587209 0 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 3) 3 41587209 0
    (by decide) (by decide) down5Chunk48 down5Chunk59

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 8) 2 33312565 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 8) 1 22198020 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 7) 2 33312565 8274644 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 33312565 8274644 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 33312565 8274644
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 7) 1 22497539 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 6) 2 33312565 8274644 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 2 33312565 8274644 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 2 33312565 8274644
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 6) 1 22988992 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 5) 2 33312565 8274644 = false := by
  change scan (hit5) (10323573 :: downCost.drop 6) 2 33312565 8274644 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 6) 2 33312565 8274644
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 5) 1 23534328 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 4) 2 33312565 8274644 = false := by
  change scan (hit5) (9778237 :: downCost.drop 5) 2 33312565 8274644 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 5) 2 33312565 8274644
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 4) 1 23728734 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 3) 2 33312565 8274644 = false := by
  change scan (hit5) (9583831 :: downCost.drop 4) 2 33312565 8274644 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 4) 2 33312565 8274644
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 3) 1 24801985 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 2) 2 33312565 8274644 = false := by
  change scan (hit5) (8510580 :: downCost.drop 3) 2 33312565 8274644 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 3) 2 33312565 8274644
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 1) 3 41587209 0 = false := by
  change scan (hit5) (8274644 :: downCost.drop 2) 3 41587209 0 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 2) 3 41587209 0
    (by decide) (by decide) down5Chunk60 down5Chunk73

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 8) 2 33806942 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 8) 1 22692397 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 7) 2 33806942 7780267 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 33806942 7780267 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 33806942 7780267
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 7) 1 22991916 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 6) 2 33806942 7780267 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 2 33806942 7780267 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 2 33806942 7780267
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 6) 1 23483369 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 5) 2 33806942 7780267 = false := by
  change scan (hit5) (10323573 :: downCost.drop 6) 2 33806942 7780267 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 6) 2 33806942 7780267
    (by decide) (by decide) down5Chunk79 down5Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 5) 1 24028705 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 4) 2 33806942 7780267 = false := by
  change scan (hit5) (9778237 :: downCost.drop 5) 2 33806942 7780267 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 5) 2 33806942 7780267
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 4) 1 24223111 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 3) 2 33806942 7780267 = false := by
  change scan (hit5) (9583831 :: downCost.drop 4) 2 33806942 7780267 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 4) 2 33806942 7780267
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 3) 1 25296362 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 2) 2 33806942 7780267 = false := by
  change scan (hit5) (8510580 :: downCost.drop 3) 2 33806942 7780267 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 3) 2 33806942 7780267
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 2) 1 25532298 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 1) 2 33806942 7780267 = false := by
  change scan (hit5) (8274644 :: downCost.drop 2) 2 33806942 7780267 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 2) 2 33806942 7780267
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 41587209 0 = false := by
  change scan (hit5) (7780267 :: downCost.drop 1) 3 41587209 0 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 1) 3 41587209 0
    (by decide) (by decide) down5Chunk74 down5Chunk89

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 150635161 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 150635161 70248163 3 5 24565491 28660954 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([7780267,8274644,8510580] : List ℕ).toFinset downCost.toFinset 3 8510580 24565491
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := SparseExchangePoints.answer
