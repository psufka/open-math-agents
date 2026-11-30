import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1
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



private def downCost : List ℕ := [11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 150936320+69947004 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 38690604 then (if q < 36499015 then (if q < 35219158 then (if q < 34876829 then (if q < 34768352 then (if q < 34616666 then (q == 34546300) else (if q < 34633415 then (q == 34616666) else (q == 34633415))) else (if q < 34859403 then (q == 34768352) else (if q < 34875441 then (q == 34859403) else (q == 34875441)))) else (if q < 35050421 then (if q < 34919663 then (q == 34876829) else (if q < 35011089 then (q == 34919663) else (q == 35011089))) else (if q < 35110681 then (q == 35050421) else (if q < 35202409 then (q == 35110681) else (q == 35202409))))) else (if q < 35902489 then (if q < 35532938 then (if q < 35293835 then (q == 35219158) else (if q < 35354095 then (q == 35293835) else (q == 35354095))) else (if q < 35667198 then (q == 35532938) else (if q < 35885740 then (q == 35667198) else (q == 35885740)))) else (if q < 36185235 then (if q < 35949944 then (q == 35902489) else (if q < 35966693 then (q == 35949944) else (q == 35966693))) else (if q < 36216269 then (q == 36185235) else (if q < 36498338 then (q == 36216269) else (q == 36498338)))))) else (if q < 37306133 then (if q < 36802012 then (if q < 36633275 then (if q < 36515764 then (q == 36499015) else (if q < 36558598 then (q == 36515764) else (q == 36558598))) else (if q < 36650024 then (q == 36633275) else (if q < 36741752 then (q == 36650024) else (q == 36741752)))) else (if q < 36976992 then (if q < 36841344 then (q == 36802012) else (if q < 36932770 then (q == 36841344) else (q == 36932770))) else (if q < 36993030 then (q == 36976992) else (if q < 37171873 then (q == 36993030) else (q == 37171873))))) else (if q < 37943069 then (if q < 37549547 then (if q < 37397861 then (q == 37306133) else (if q < 37414610 then (q == 37397861) else (q == 37414610))) else (if q < 37588879 then (q == 37549547) else (if q < 37724527 then (q == 37588879) else (q == 37724527)))) else (if q < 38440947 then (if q < 38273598 then (q == 37943069) else (if q < 38380687 then (q == 38273598) else (q == 38380687))) else (if q < 38599178 then (q == 38440947) else (if q < 38615927 then (q == 38599178) else (q == 38615927))))))) else (if q < 41229062 then (if q < 40138521 then (if q < 39188482 then (if q < 38929707 then (if q < 38750864 then (q == 38690604) else (if q < 38859341 then (q == 38750864) else (q == 38859341))) else (if q < 39036796 then (q == 38929707) else (if q < 39172444 then (q == 39036796) else (q == 39172444)))) else (if q < 39455190 then (if q < 39346713 then (q == 39188482) else (if q < 39363462 then (q == 39346713) else (q == 39363462))) else (if q < 39515450 then (q == 39455190) else (if q < 39606876 then (q == 39515450) else (q == 39606876))))) else (if q < 40811379 then (if q < 40481527 then (if q < 40198781 then (q == 40138521) else (if q < 40262985 then (q == 40198781) else (q == 40262985))) else (if q < 40498276 then (q == 40481527) else (if q < 40794630 then (q == 40498276) else (q == 40794630)))) else (if q < 41054793 then (if q < 40812056 then (q == 40811379) else (if q < 40946316 then (q == 40812056) else (q == 40946316))) else (if q < 41094125 then (q == 41054793) else (if q < 41154385 then (q == 41094125) else (q == 41154385)))))) else (if q < 43768231 then (if q < 42693728 then (if q < 41901920 then (if q < 41245811 then (q == 41229062) else (if q < 41710902 then (q == 41245811) else (q == 41710902))) else (if q < 42256110 then (q == 41901920) else (if q < 42676979 then (q == 42256110) else (q == 42676979)))) else (if q < 43003645 then (if q < 42851959 then (q == 42693728) else (if q < 42912219 then (q == 42851959) else (q == 42912219))) else (if q < 43349837 then (q == 43003645) else (if q < 43659754 then (q == 43349837) else (q == 43659754))))) else (if q < 45407166 then (if q < 44794568 then (if q < 44451562 then (q == 43768231) else (if q < 44734308 then (q == 44451562) else (q == 44734308))) else (if q < 45107671 then (q == 44794568) else (if q < 45390417 then (q == 45107671) else (q == 45390417)))) else (if q < 47165000 then (if q < 45542103 then (q == 45407166) else (if q < 46990020 then (q == 45542103) else (q == 46990020))) else (if q < 49047349 then (q == 47165000) else (if q < 49703458 then (q == 49047349) else (q == 49703458))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 150936320 34528488 hit4) (upCost.drop 0) 4 35418516 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 20) 3 49703458 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 20) 2 35731577 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 19) 3 49703458 0 = false := by
  change scan (hit4) (13971881 :: downCost.drop 20) 3 49703458 0 = false
  exact scan_reassemble (hit4) 13971881 (downCost.drop 20) 3 49703458 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 19) 2 35753496 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 18) 3 49703458 0 = false := by
  change scan (hit4) (13949962 :: downCost.drop 19) 3 49703458 0 = false
  exact scan_reassemble (hit4) 13949962 (downCost.drop 19) 3 49703458 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 18) 2 35765940 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 17) 3 49703458 0 = false := by
  change scan (hit4) (13937518 :: downCost.drop 18) 3 49703458 0 = false
  exact scan_reassemble (hit4) 13937518 (downCost.drop 18) 3 49703458 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 17) 2 35809906 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 16) 3 49703458 0 = false := by
  change scan (hit4) (13893552 :: downCost.drop 17) 3 49703458 0 = false
  exact scan_reassemble (hit4) 13893552 (downCost.drop 17) 3 49703458 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 16) 2 35845357 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 15) 3 49703458 0 = false := by
  change scan (hit4) (13858101 :: downCost.drop 16) 3 49703458 0 = false
  exact scan_reassemble (hit4) 13858101 (downCost.drop 16) 3 49703458 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 15) 2 35909040 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 14) 3 49703458 0 = false := by
  change scan (hit4) (13794418 :: downCost.drop 15) 3 49703458 0 = false
  exact scan_reassemble (hit4) 13794418 (downCost.drop 15) 3 49703458 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 14) 2 36016486 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 13) 3 49703458 0 = false := by
  change scan (hit4) (13686972 :: downCost.drop 14) 3 49703458 0 = false
  exact scan_reassemble (hit4) 13686972 (downCost.drop 14) 3 49703458 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 13) 2 36081199 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 12) 3 49703458 0 = false := by
  change scan (hit4) (13622259 :: downCost.drop 13) 3 49703458 0 = false
  exact scan_reassemble (hit4) 13622259 (downCost.drop 13) 3 49703458 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 12) 2 36116576 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 11) 3 49703458 0 = false := by
  change scan (hit4) (13586882 :: downCost.drop 12) 3 49703458 0 = false
  exact scan_reassemble (hit4) 13586882 (downCost.drop 12) 3 49703458 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 11) 2 36193779 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 10) 3 49703458 0 = false := by
  change scan (hit4) (13509679 :: downCost.drop 11) 3 49703458 0 = false
  exact scan_reassemble (hit4) 13509679 (downCost.drop 11) 3 49703458 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 10) 2 36235773 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 9) 3 49703458 0 = false := by
  change scan (hit4) (13467685 :: downCost.drop 10) 3 49703458 0 = false
  exact scan_reassemble (hit4) 13467685 (downCost.drop 10) 3 49703458 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 9) 2 36326978 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 8) 3 49703458 0 = false := by
  change scan (hit4) (13376480 :: downCost.drop 9) 3 49703458 0 = false
  exact scan_reassemble (hit4) 13376480 (downCost.drop 9) 3 49703458 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 8) 2 36731550 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 7) 3 49703458 0 = false := by
  change scan (hit4) (12971908 :: downCost.drop 8) 3 49703458 0 = false
  exact scan_reassemble (hit4) 12971908 (downCost.drop 8) 3 49703458 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 7) 2 36874697 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 6) 3 49703458 0 = false := by
  change scan (hit4) (12828761 :: downCost.drop 7) 3 49703458 0 = false
  exact scan_reassemble (hit4) 12828761 (downCost.drop 7) 3 49703458 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 6) 2 37115428 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 5) 3 49703458 0 = false := by
  change scan (hit4) (12588030 :: downCost.drop 6) 3 49703458 0 = false
  exact scan_reassemble (hit4) 12588030 (downCost.drop 6) 3 49703458 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 5) 2 37203035 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 4) 3 49703458 0 = false := by
  change scan (hit4) (12500423 :: downCost.drop 5) 3 49703458 0 = false
  exact scan_reassemble (hit4) 12500423 (downCost.drop 5) 3 49703458 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 4) 2 37701299 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 3) 3 49703458 0 = false := by
  change scan (hit4) (12002159 :: downCost.drop 4) 3 49703458 0 = false
  exact scan_reassemble (hit4) 12002159 (downCost.drop 4) 3 49703458 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 3) 2 37813804 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 2) 3 49703458 0 = false := by
  change scan (hit4) (11889654 :: downCost.drop 3) 3 49703458 0 = false
  exact scan_reassemble (hit4) 11889654 (downCost.drop 3) 3 49703458 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 2) 2 38179169 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 1) 3 49703458 0 = false := by
  change scan (hit4) (11524289 :: downCost.drop 2) 3 49703458 0 = false
  exact scan_reassemble (hit4) 11524289 (downCost.drop 2) 3 49703458 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 1) 2 38588913 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 49703458 0 = false := by
  change scan (hit4) (11114545 :: downCost.drop 1) 3 49703458 0 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 1) 3 49703458 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 150936320 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 150936320 69947004 3 4 34528488 20243546 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([11114545,11524289,11889654] : List ℕ).toFinset downCost.toFinset 3 11889654 34528488
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950,7761299] : List ℕ).toFinset upCost.toFinset 4 7761299 20243546
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up4
  · simpa only [List.drop_zero] using down4
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := SparseExchangePoints.answer
