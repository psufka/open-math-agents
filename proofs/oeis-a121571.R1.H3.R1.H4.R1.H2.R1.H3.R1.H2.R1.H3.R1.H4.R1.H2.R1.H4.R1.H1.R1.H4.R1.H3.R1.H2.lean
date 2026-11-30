import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 151394596+69488728 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 28673863 then (if q < 26655866 then (if q < 25801242 then (if q < 25252222 then (if q < 25016931 then (if q < 24599925 then (q == 24596062) else (if q < 24790943 then (q == 24599925) else (q == 24790943))) else (if q < 25033680 then (q == 25016931) else (if q < 25145133 then (q == 25033680) else (q == 25145133)))) else (if q < 25582751 then (if q < 25562139 then (q == 25252222) else (if q < 25566002 then (q == 25562139) else (q == 25566002))) else (if q < 25632942 then (q == 25582751) else (if q < 25740982 then (q == 25632942) else (q == 25740982))))) else (if q < 26218248 then (if q < 25999757 then (if q < 25892668 then (q == 25801242) else (if q < 25908331 then (q == 25892668) else (q == 25908331))) else (if q < 26043979 then (q == 25999757) else (if q < 26060017 then (q == 26043979) else (q == 26060017)))) else (if q < 26289051 then (if q < 26234997 then (q == 26218248) else (if q < 26238860 then (q == 26234997) else (q == 26238860))) else (if q < 26478411 then (if q < 26326725 then (q == 26289051) else (q == 26326725)) else (if q < 26548777 then (q == 26478411) else (q == 26548777)))))) else (if q < 27817851 then (if q < 27340585 then (if q < 27010056 then (if q < 26657254 then (q == 26655866) else (if q < 26791514 then (q == 26657254) else (q == 26791514))) else (if q < 27074260 then (q == 27010056) else (if q < 27134520 then (q == 27074260) else (q == 27134520)))) else (if q < 27682914 then (if q < 27623331 then (q == 27340585) else (if q < 27666165 then (q == 27623331) else (q == 27666165))) else (if q < 27683591 then (q == 27682914) else (if q < 27757591 then (q == 27683591) else (q == 27757591))))) else (if q < 28279440 then (if q < 27996694 then (if q < 27926328 then (q == 27817851) else (if q < 27965660 then (q == 27926328) else (q == 27965660))) else (if q < 28100597 then (q == 27996694) else (if q < 28117346 then (q == 28100597) else (q == 28117346)))) else (if q < 28430449 then (if q < 28296189 then (q == 28279440) else (if q < 28413700 then (q == 28296189) else (q == 28413700))) else (if q < 28522177 then (if q < 28431126 then (q == 28430449) else (q == 28431126)) else (if q < 28582437 then (q == 28522177) else (q == 28582437))))))) else (if q < 32261952 then (if q < 30296049 then (if q < 29723494 then (if q < 29329972 then (if q < 28713195 then (q == 28673863) else (if q < 28773455 then (q == 28713195) else (q == 28773455))) else (if q < 29548514 then (q == 29329972) else (if q < 29565263 then (q == 29548514) else (q == 29565263)))) else (if q < 30054023 then (if q < 29875180 then (q == 29723494) else (if q < 29879043 then (q == 29875180) else (q == 29879043))) else (if q < 30161112 then (q == 30054023) else (if q < 30221372 then (q == 30161112) else (q == 30221372))))) else (if q < 31323097 then (if q < 30531289 then (if q < 30312798 then (q == 30296049) else (if q < 30471029 then (q == 30312798) else (q == 30471029))) else (if q < 30639766 then (q == 30531289) else (if q < 30968907 then (q == 30639766) else (q == 30968907)))) else (if q < 31918946 then (if q < 31387301 then (q == 31323097) else (if q < 31605843 then (q == 31387301) else (q == 31605843))) else (if q < 31979206 then (if q < 31936372 then (q == 31918946) else (q == 31936372)) else (if q < 32070632 then (q == 31979206) else (q == 32070632)))))) else (if q < 34457404 then (if q < 32835218 then (if q < 32413638 then (if q < 32278701 then (q == 32261952) else (if q < 32353378 then (q == 32278701) else (q == 32353378))) else (if q < 32592481 then (q == 32413638) else (if q < 32726741 then (q == 32592481) else (q == 32726741)))) else (if q < 33801295 then (if q < 33009487 then (q == 32835218) else (if q < 33026236 then (q == 33009487) else (q == 33026236))) else (if q < 33861555 then (q == 33801295) else (if q < 34036535 then (q == 33861555) else (q == 34036535))))) else (if q < 36514733 then (if q < 34784070 then (if q < 34474153 then (q == 34457404) else (if q < 34609090 then (q == 34474153) else (q == 34609090))) else (if q < 35918884 then (q == 34784070) else (if q < 36231987 then (q == 35918884) else (q == 36231987)))) else (if q < 37322528 then (if q < 36574993 then (q == 36514733) else (if q < 36666419 then (q == 36574993) else (q == 36666419))) else (if q < 38770445 then (if q < 38114336 then (q == 37322528) else (q == 38114336)) else (if q < 40827774 then (q == 38770445) else (q == 40827774))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 151394596 24565491 hit5) (upCost.drop 0) 5 44923237 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 13) 3 40827774 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 13) 2 28239744 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 12) 3 40827774 0 = false := by
  change scan (hit5) (12588030 :: downCost.drop 13) 3 40827774 0 = false
  exact scan_reassemble (hit5) 12588030 (downCost.drop 13) 3 40827774 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 12) 2 28327351 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 11) 3 40827774 0 = false := by
  change scan (hit5) (12500423 :: downCost.drop 12) 3 40827774 0 = false
  exact scan_reassemble (hit5) 12500423 (downCost.drop 12) 3 40827774 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 11) 2 28825615 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 10) 3 40827774 0 = false := by
  change scan (hit5) (12002159 :: downCost.drop 11) 3 40827774 0 = false
  exact scan_reassemble (hit5) 12002159 (downCost.drop 11) 3 40827774 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 10) 2 28938120 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 9) 3 40827774 0 = false := by
  change scan (hit5) (11889654 :: downCost.drop 10) 3 40827774 0 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 10) 3 40827774 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 9) 2 29303485 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 8) 3 40827774 0 = false := by
  change scan (hit5) (11524289 :: downCost.drop 9) 3 40827774 0 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 9) 3 40827774 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 8) 2 29713229 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 7) 3 40827774 0 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 3 40827774 0 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 3 40827774 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 8) 2 30012748 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 8) 1 18898203 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 7) 2 30012748 10815026 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 30012748 10815026 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 30012748 10815026
    (by decide) (by decide) down5Chunk13 down5Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 6) 3 40827774 0 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 3 40827774 0 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 3 40827774 0
    (by decide) (by decide) down5Chunk12 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 8) 2 30504201 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 8) 1 19389656 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 7) 2 30504201 10323573 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 30504201 10323573 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 30504201 10323573
    (by decide) (by decide) down5Chunk17 down5Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 7) 1 19689175 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 6) 2 30504201 10323573 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 2 30504201 10323573 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 2 30504201 10323573
    (by decide) (by decide) down5Chunk19 down5Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 5) 3 40827774 0 = false := by
  change scan (hit5) (10323573 :: downCost.drop 6) 3 40827774 0 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 6) 3 40827774 0
    (by decide) (by decide) down5Chunk16 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 8) 2 31049537 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 8) 1 19934992 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 7) 2 31049537 9778237 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 31049537 9778237 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 31049537 9778237
    (by decide) (by decide) down5Chunk23 down5Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 7) 1 20234511 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 6) 2 31049537 9778237 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 2 31049537 9778237 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 2 31049537 9778237
    (by decide) (by decide) down5Chunk25 down5Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 6) 1 20725964 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 5) 2 31049537 9778237 = false := by
  change scan (hit5) (10323573 :: downCost.drop 6) 2 31049537 9778237 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 6) 2 31049537 9778237
    (by decide) (by decide) down5Chunk27 down5Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 4) 3 40827774 0 = false := by
  change scan (hit5) (9778237 :: downCost.drop 5) 3 40827774 0 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 5) 3 40827774 0
    (by decide) (by decide) down5Chunk22 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 8) 2 31243943 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 8) 1 20129398 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 7) 2 31243943 9583831 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 31243943 9583831 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 31243943 9583831
    (by decide) (by decide) down5Chunk31 down5Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 7) 1 20428917 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 6) 2 31243943 9583831 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 2 31243943 9583831 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 2 31243943 9583831
    (by decide) (by decide) down5Chunk33 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 6) 1 20920370 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 5) 2 31243943 9583831 = false := by
  change scan (hit5) (10323573 :: downCost.drop 6) 2 31243943 9583831 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 6) 2 31243943 9583831
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 5) 1 21465706 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 4) 2 31243943 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 5) 2 31243943 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 5) 2 31243943 9583831
    (by decide) (by decide) down5Chunk37 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 3) 3 40827774 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 4) 3 40827774 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 4) 3 40827774 0
    (by decide) (by decide) down5Chunk30 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 8) 2 32317194 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 8) 1 21202649 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 7) 2 32317194 8510580 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 32317194 8510580 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 32317194 8510580
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 7) 1 21502168 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 6) 2 32317194 8510580 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 2 32317194 8510580 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 2 32317194 8510580
    (by decide) (by decide) down5Chunk43 down5Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 6) 1 21993621 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 5) 2 32317194 8510580 = false := by
  change scan (hit5) (10323573 :: downCost.drop 6) 2 32317194 8510580 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 6) 2 32317194 8510580
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 5) 1 22538957 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 4) 2 32317194 8510580 = false := by
  change scan (hit5) (9778237 :: downCost.drop 5) 2 32317194 8510580 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 5) 2 32317194 8510580
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 4) 1 22733363 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 3) 2 32317194 8510580 = false := by
  change scan (hit5) (9583831 :: downCost.drop 4) 2 32317194 8510580 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 4) 2 32317194 8510580
    (by decide) (by decide) down5Chunk49 down5Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 2) 3 40827774 0 = false := by
  change scan (hit5) (8510580 :: downCost.drop 3) 3 40827774 0 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 3) 3 40827774 0
    (by decide) (by decide) down5Chunk40 down5Chunk51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 8) 2 32553130 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 8) 1 21438585 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 7) 2 32553130 8274644 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 32553130 8274644 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 32553130 8274644
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 7) 1 21738104 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 6) 2 32553130 8274644 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 2 32553130 8274644 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 2 32553130 8274644
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 6) 1 22229557 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 5) 2 32553130 8274644 = false := by
  change scan (hit5) (10323573 :: downCost.drop 6) 2 32553130 8274644 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 6) 2 32553130 8274644
    (by decide) (by decide) down5Chunk57 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 5) 1 22774893 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 4) 2 32553130 8274644 = false := by
  change scan (hit5) (9778237 :: downCost.drop 5) 2 32553130 8274644 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 5) 2 32553130 8274644
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 4) 1 22969299 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 3) 2 32553130 8274644 = false := by
  change scan (hit5) (9583831 :: downCost.drop 4) 2 32553130 8274644 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 4) 2 32553130 8274644
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 3) 1 24042550 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 2) 2 32553130 8274644 = false := by
  change scan (hit5) (8510580 :: downCost.drop 3) 2 32553130 8274644 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 3) 2 32553130 8274644
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 1) 3 40827774 0 = false := by
  change scan (hit5) (8274644 :: downCost.drop 2) 3 40827774 0 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 2) 3 40827774 0
    (by decide) (by decide) down5Chunk52 down5Chunk65

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 8) 2 33047507 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 8) 1 21932962 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 7) 2 33047507 7780267 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 33047507 7780267 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 33047507 7780267
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 7) 1 22232481 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 6) 2 33047507 7780267 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 2 33047507 7780267 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 2 33047507 7780267
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 6) 1 22723934 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 5) 2 33047507 7780267 = false := by
  change scan (hit5) (10323573 :: downCost.drop 6) 2 33047507 7780267 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 6) 2 33047507 7780267
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 5) 1 23269270 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 4) 2 33047507 7780267 = false := by
  change scan (hit5) (9778237 :: downCost.drop 5) 2 33047507 7780267 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 5) 2 33047507 7780267
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 4) 1 23463676 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 3) 2 33047507 7780267 = false := by
  change scan (hit5) (9583831 :: downCost.drop 4) 2 33047507 7780267 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 4) 2 33047507 7780267
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 3) 1 24536927 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 2) 2 33047507 7780267 = false := by
  change scan (hit5) (8510580 :: downCost.drop 3) 2 33047507 7780267 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 3) 2 33047507 7780267
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 2) 1 24772863 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 1) 2 33047507 7780267 = false := by
  change scan (hit5) (8274644 :: downCost.drop 2) 2 33047507 7780267 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 2) 2 33047507 7780267
    (by decide) (by decide) down5Chunk79 down5Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 40827774 0 = false := by
  change scan (hit5) (7780267 :: downCost.drop 1) 3 40827774 0 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 1) 3 40827774 0
    (by decide) (by decide) down5Chunk66 down5Chunk81

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 151394596 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 151394596 69488728 3 5 24565491 28660954 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := SparseExchangePoints.answer
