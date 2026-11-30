import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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


private def downCost : List ℕ := [10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
private def upCost : List ℕ := [2482181,4121116,5878950,7761299,8417408,10474737,11922654,12670189,16652701,22956131,24923122,25935510,28019319,35959209,39685480,46353853,47758671,50641668,55153790,61532184,66597817,71913893]
private def queries : List ℕ := [203558415,203755684,204189487,204214524,204726258,204770821,205531130,206271853,206357657,206365193,208123027,208281705,208467305,208477302,209077266,209337036,210005376,210661485,211546880,212989424,214166731,214914266]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 150444867+64469399 := by decide +kernel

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
private def hit4Block0 (q : ℕ) : Bool := (if q < 34082408 then (if q < 33739733 then (if q < 33617537 then (if q < 33501074 then (if q < 33482600 then (q == 33479963) else (if q < 33492597 then (q == 33482600) else (q == 33492597))) else (if q < 33526111 then (q == 33501074) else (if q < 33543869 then (q == 33526111) else (q == 33543869)))) else (if q < 33652346 then (if q < 33619451 then (q == 33617537) else (if q < 33627534 then (q == 33619451) else (q == 33627534))) else (if q < 33694839 then (q == 33652346) else (if q < 33710877 then (q == 33694839) else (q == 33710877))))) else (if q < 33929368 then (if q < 33843364 then (if q < 33751938 then (q == 33739733) else (if q < 33793066 then (q == 33751938) else (q == 33793066))) else (if q < 33848737 then (q == 33843364) else (if q < 33885857 then (q == 33848737) else (q == 33885857)))) else (if q < 34052836 then (if q < 33973641 then (q == 33929368) else (if q < 34037845 then (q == 33973641) else (q == 34037845))) else (if q < 34065067 then (q == 34052836) else (if q < 34067228 then (q == 34065067) else (q == 34067228)))))) else (if q < 34504846 then (if q < 34273136 then (if q < 34158654 then (if q < 34092561 then (q == 34082408) else (if q < 34129271 then (q == 34092561) else (q == 34129271))) else (if q < 34186608 then (q == 34158654) else (if q < 34227498 then (q == 34186608) else (q == 34227498)))) else (if q < 34408073 then (if q < 34308455 then (q == 34273136) else (if q < 34352331 then (q == 34308455) else (q == 34352331))) else (if q < 34487268 then (q == 34408073) else (if q < 34499473 then (q == 34487268) else (q == 34499473))))) else (if q < 34829653 then (if q < 34721176 then (if q < 34586239 then (q == 34504846) else (if q < 34586916 then (q == 34586239) else (q == 34586916))) else (if q < 34785380 then (q == 34721176) else (if q < 34814763 then (q == 34785380) else (q == 34814763)))) else (if q < 34879854 then (if q < 34842717 then (q == 34829653) else (if q < 34853663 then (q == 34842717) else (q == 34853663))) else (if q < 34896156 then (q == 34879854) else (if q < 34923240 then (q == 34896156) else (q == 34923240)))))))
private def hit4Block1 (q : ℕ) : Bool := (if q < 35676780 then (if q < 35333774 then (if q < 35065454 then (if q < 35020671 then (if q < 34929245 then (q == 34927331) else (if q < 35013135 then (q == 34929245) else (q == 35013135))) else (if q < 35054834 then (q == 35020671) else (if q < 35064182 then (q == 35054834) else (q == 35064182)))) else (if q < 35240434 then (if q < 35075451 then (q == 35065454) else (if q < 35155608 then (q == 35075451) else (q == 35155608))) else (if q < 35250431 then (q == 35240434) else (if q < 35291281 then (q == 35250431) else (q == 35291281))))) else (if q < 35577188 then (if q < 35468711 then (if q < 35334451 then (q == 35333774) else (if q < 35377285 then (q == 35334451) else (q == 35377285))) else (if q < 35485762 then (q == 35468711) else (if q < 35509772 then (q == 35485762) else (q == 35509772)))) else (if q < 35606571 then (if q < 35583440 then (q == 35577188) else (if q < 35601198 then (q == 35583440) else (q == 35601198))) else (if q < 35669244 then (q == 35606571) else (if q < 35675415 then (q == 35669244) else (q == 35675415)))))) else (if q < 36365784 then (if q < 35949577 then (if q < 35850395 then (if q < 35768206 then (q == 35676780) else (if q < 35811717 then (q == 35768206) else (q == 35811717))) else (if q < 35935185 then (q == 35850395) else (if q < 35947390 then (q == 35935185) else (q == 35947390)))) else (if q < 36233297 then (if q < 36030970 then (q == 35949577) else (if q < 36110165 then (q == 36030970) else (q == 36110165))) else (if q < 36257307 then (q == 36233297) else (if q < 36262680 then (q == 36257307) else (q == 36262680))))) else (if q < 36697112 then (if q < 36562175 then (if q < 36424315 then (q == 36365784) else (if q < 36468588 then (q == 36424315) else (q == 36468588))) else (if q < 36603525 then (q == 36562175) else (if q < 36687079 then (q == 36603525) else (q == 36687079)))) else (if q < 37049115 then (if q < 36778505 then (q == 36697112) else (if q < 36937183 then (q == 36778505) else (q == 36937183))) else (if q < 37122783 then (q == 37049115) else (if q < 37124697 then (q == 37122783) else (q == 37124697)))))))
private def hit4Block2 (q : ℕ) : Bool := (if q < 38648623 then (if q < 37788889 then (if q < 37526040 then (if q < 37259634 then (if q < 37216123 then (q == 37132780) else (q == 37216123)) else (if q < 37392121 then (q == 37259634) else (if q < 37434614 then (q == 37392121) else (q == 37434614)))) else (if q < 37705224 then (if q < 37543091 then (q == 37526040) else (if q < 37593292 then (q == 37543091) else (q == 37593292))) else (if q < 37732744 then (q == 37705224) else (if q < 37778892 then (q == 37732744) else (q == 37778892))))) else (if q < 38182149 then (if q < 38004719 then (if q < 37872232 then (q == 37788889) else (if q < 37992514 then (q == 37872232) else (q == 37992514))) else (if q < 38139656 then (q == 38004719) else (if q < 38145029 then (q == 38139656) else (q == 38145029)))) else (if q < 38320009 then (if q < 38226422 then (q == 38182149) else (if q < 38290626 then (q == 38226422) else (q == 38290626))) else (if q < 38388853 then (q == 38320009) else (if q < 38569428 then (q == 38388853) else (q == 38569428)))))) else (if q < 40202358 then (if q < 39587573 then (if q < 38973957 then (if q < 38660854 then (q == 38648623) else (if q < 38882531 then (q == 38660854) else (q == 38882531))) else (if q < 39182026 then (q == 38973957) else (if q < 39316963 then (q == 39182026) else (q == 39316963)))) else (if q < 39929561 then (if q < 39630066 then (q == 39587573) else (if q < 39762553 then (q == 39630066) else (q == 39762553))) else (if q < 39973072 then (q == 39929561) else (if q < 40064498 then (q == 39973072) else (q == 40064498))))) else (if q < 41687395 then (if q < 40939860 then (if q < 40764880 then (q == 40202358) else (if q < 40858467 then (q == 40764880) else (q == 40858467))) else (if q < 41512415 then (q == 40939860) else (if q < 41644902 then (q == 41512415) else (q == 41644902)))) else (if q < 43478318 then (if q < 42301011 then (q == 41687395) else (if q < 42822209 then (q == 42301011) else (q == 42822209))) else (if q < 43569744 then (q == 43478318) else (if q < 44225853 then (q == 43569744) else (q == 44225853)))))))
private def hit4 (q : ℕ) : Bool := (if q < 34927331 then hit4Block0 q else (if q < 37132780 then hit4Block1 q else hit4Block2 q))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 150444867 33453860 hit4) (upCost.drop 0) 4 31015539 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan hit4 (downCost.drop 21) 3 44225853 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan hit4 (downCost.drop 21) 2 30253972 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan hit4 (downCost.drop 20) 3 44225853 0 = false := by
  change scan hit4 (13971881 :: downCost.drop 21) 3 44225853 0 = false
  exact scan_reassemble hit4 13971881 (downCost.drop 21) 3 44225853 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan hit4 (downCost.drop 20) 2 30275891 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan hit4 (downCost.drop 19) 3 44225853 0 = false := by
  change scan hit4 (13949962 :: downCost.drop 20) 3 44225853 0 = false
  exact scan_reassemble hit4 13949962 (downCost.drop 20) 3 44225853 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan hit4 (downCost.drop 19) 2 30288335 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan hit4 (downCost.drop 18) 3 44225853 0 = false := by
  change scan hit4 (13937518 :: downCost.drop 19) 3 44225853 0 = false
  exact scan_reassemble hit4 13937518 (downCost.drop 19) 3 44225853 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan hit4 (downCost.drop 18) 2 30332301 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan hit4 (downCost.drop 17) 3 44225853 0 = false := by
  change scan hit4 (13893552 :: downCost.drop 18) 3 44225853 0 = false
  exact scan_reassemble hit4 13893552 (downCost.drop 18) 3 44225853 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan hit4 (downCost.drop 17) 2 30367752 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan hit4 (downCost.drop 16) 3 44225853 0 = false := by
  change scan hit4 (13858101 :: downCost.drop 17) 3 44225853 0 = false
  exact scan_reassemble hit4 13858101 (downCost.drop 17) 3 44225853 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan hit4 (downCost.drop 16) 2 30431435 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan hit4 (downCost.drop 15) 3 44225853 0 = false := by
  change scan hit4 (13794418 :: downCost.drop 16) 3 44225853 0 = false
  exact scan_reassemble hit4 13794418 (downCost.drop 16) 3 44225853 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan hit4 (downCost.drop 15) 2 30538881 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan hit4 (downCost.drop 14) 3 44225853 0 = false := by
  change scan hit4 (13686972 :: downCost.drop 15) 3 44225853 0 = false
  exact scan_reassemble hit4 13686972 (downCost.drop 15) 3 44225853 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan hit4 (downCost.drop 14) 2 30603594 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan hit4 (downCost.drop 13) 3 44225853 0 = false := by
  change scan hit4 (13622259 :: downCost.drop 14) 3 44225853 0 = false
  exact scan_reassemble hit4 13622259 (downCost.drop 14) 3 44225853 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan hit4 (downCost.drop 13) 2 30638971 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan hit4 (downCost.drop 12) 3 44225853 0 = false := by
  change scan hit4 (13586882 :: downCost.drop 13) 3 44225853 0 = false
  exact scan_reassemble hit4 13586882 (downCost.drop 13) 3 44225853 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan hit4 (downCost.drop 12) 2 30716174 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan hit4 (downCost.drop 11) 3 44225853 0 = false := by
  change scan hit4 (13509679 :: downCost.drop 12) 3 44225853 0 = false
  exact scan_reassemble hit4 13509679 (downCost.drop 12) 3 44225853 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan hit4 (downCost.drop 11) 2 30758168 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan hit4 (downCost.drop 10) 3 44225853 0 = false := by
  change scan hit4 (13467685 :: downCost.drop 11) 3 44225853 0 = false
  exact scan_reassemble hit4 13467685 (downCost.drop 11) 3 44225853 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan hit4 (downCost.drop 10) 2 30849373 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan hit4 (downCost.drop 9) 3 44225853 0 = false := by
  change scan hit4 (13376480 :: downCost.drop 10) 3 44225853 0 = false
  exact scan_reassemble hit4 13376480 (downCost.drop 10) 3 44225853 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan hit4 (downCost.drop 9) 2 31253945 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan hit4 (downCost.drop 8) 3 44225853 0 = false := by
  change scan hit4 (12971908 :: downCost.drop 9) 3 44225853 0 = false
  exact scan_reassemble hit4 12971908 (downCost.drop 9) 3 44225853 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan hit4 (downCost.drop 8) 2 31397092 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan hit4 (downCost.drop 7) 3 44225853 0 = false := by
  change scan hit4 (12828761 :: downCost.drop 8) 3 44225853 0 = false
  exact scan_reassemble hit4 12828761 (downCost.drop 8) 3 44225853 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan hit4 (downCost.drop 7) 2 31637823 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan hit4 (downCost.drop 6) 3 44225853 0 = false := by
  change scan hit4 (12588030 :: downCost.drop 7) 3 44225853 0 = false
  exact scan_reassemble hit4 12588030 (downCost.drop 7) 3 44225853 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan hit4 (downCost.drop 6) 2 31725430 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan hit4 (downCost.drop 5) 3 44225853 0 = false := by
  change scan hit4 (12500423 :: downCost.drop 6) 3 44225853 0 = false
  exact scan_reassemble hit4 12500423 (downCost.drop 6) 3 44225853 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan hit4 (downCost.drop 5) 2 32223694 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan hit4 (downCost.drop 4) 3 44225853 0 = false := by
  change scan hit4 (12002159 :: downCost.drop 5) 3 44225853 0 = false
  exact scan_reassemble hit4 12002159 (downCost.drop 5) 3 44225853 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan hit4 (downCost.drop 4) 2 32336199 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan hit4 (downCost.drop 3) 3 44225853 0 = false := by
  change scan hit4 (11889654 :: downCost.drop 4) 3 44225853 0 = false
  exact scan_reassemble hit4 11889654 (downCost.drop 4) 3 44225853 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan hit4 (downCost.drop 3) 2 32701564 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan hit4 (downCost.drop 2) 3 44225853 0 = false := by
  change scan hit4 (11524289 :: downCost.drop 3) 3 44225853 0 = false
  exact scan_reassemble hit4 11524289 (downCost.drop 3) 3 44225853 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan hit4 (downCost.drop 2) 2 33111308 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan hit4 (downCost.drop 1) 3 44225853 0 = false := by
  change scan hit4 (11114545 :: downCost.drop 2) 3 44225853 0 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 2) 3 44225853 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan hit4 (downCost.drop 2) 2 33410827 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan hit4 (downCost.drop 2) 1 22296282 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan hit4 (downCost.drop 1) 2 33410827 10815026 = false := by
  change scan hit4 (11114545 :: downCost.drop 2) 2 33410827 10815026 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 2) 2 33410827 10815026
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan hit4 (downCost.drop 0) 3 44225853 0 = false := by
  change scan hit4 (10815026 :: downCost.drop 1) 3 44225853 0 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 1) 3 44225853 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 150444867 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 150444867 64469399 3 4 33453860 20243546 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([10815026,11114545,11524289] : List ℕ).toFinset downCost.toFinset 3 11524289 33453860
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := SparseExchangePoints.answer
