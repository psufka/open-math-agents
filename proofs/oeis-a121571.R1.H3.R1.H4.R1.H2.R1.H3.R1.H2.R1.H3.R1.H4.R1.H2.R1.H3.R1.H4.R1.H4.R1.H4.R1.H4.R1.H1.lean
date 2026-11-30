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



private def downCost : List ℕ := [10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 149899531+70983793 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 37552553 then (if q < 34508535 then (if q < 33525760 then (if q < 32750701 then (if q < 32408372 then (if q < 32390946 then (if q < 32273435 then (q == 32256686) else (q == 32273435)) else (if q < 32407695 then (q == 32390946) else (q == 32407695))) else (if q < 32626237 then (if q < 32566036 then (q == 32408372) else (q == 32566036)) else (if q < 32690441 then (q == 32626237) else (q == 32690441)))) else (if q < 33239512 then (if q < 32956766 then (if q < 32940017 then (q == 32750701) else (q == 32940017)) else (if q < 33006957 then (q == 32956766) else (q == 33006957))) else (if q < 33299772 then (if q < 33282346 then (q == 33239512) else (q == 33282346)) else (if q < 33373772 then (q == 33299772) else (if q < 33434032 then (q == 33373772) else (q == 33434032)))))) else (if q < 33895621 then (if q < 33663066 then (if q < 33578424 then (if q < 33542509 then (q == 33525760) else (q == 33542509)) else (if q < 33612875 then (q == 33578424) else (q == 33612875))) else (if q < 33716778 then (if q < 33700740 then (q == 33663066) else (q == 33700740)) else (if q < 33852426 then (q == 33716778) else (if q < 33856289 then (q == 33852426) else (q == 33856289))))) else (if q < 34138358 then (if q < 34031269 then (if q < 34029881 then (q == 33895621) else (q == 34029881)) else (if q < 34047307 then (q == 34031269) else (q == 34047307))) else (if q < 34273295 then (if q < 34198618 then (q == 34138358) else (q == 34198618)) else (if q < 34290044 then (q == 34273295) else (if q < 34448275 then (q == 34290044) else (q == 34448275))))))) else (if q < 35956452 then (if q < 35495224 then (if q < 35164695 then (if q < 34997346 then (if q < 34946153 then (q == 34508535) else (q == 34946153)) else (if q < 35057606 then (q == 34997346) else (q == 35057606))) else (if q < 35339675 then (if q < 35300343 then (q == 35164695) else (q == 35300343)) else (if q < 35474612 then (q == 35339675) else (if q < 35491361 then (q == 35474612) else (q == 35491361))))) else (if q < 35670204 then (if q < 35583089 then (if q < 35545415 then (q == 35495224) else (q == 35545415)) else (if q < 35653455 then (q == 35583089) else (q == 35653455))) else (if q < 35896192 then (if q < 35805141 then (q == 35670204) else (q == 35805141)) else (if q < 35912230 then (q == 35896192) else (if q < 35913618 then (q == 35912230) else (q == 35913618)))))) else (if q < 36703987 then (if q < 36239198 then (if q < 36087210 then (if q < 36047878 then (q == 35956452) else (q == 36047878)) else (if q < 36147470 then (q == 36087210) else (q == 36147470))) else (if q < 36330624 then (if q < 36255947 then (q == 36239198) else (q == 36255947)) else (if q < 36390884 then (q == 36330624) else (if q < 36569727 then (q == 36390884) else (q == 36569727))))) else (if q < 37003482 then (if q < 36939278 then (if q < 36922529 then (q == 36703987) else (q == 36922529)) else (if q < 36986733 then (q == 36939278) else (q == 36986733))) else (if q < 37253058 then (if q < 37222024 then (q == 37003482) else (q == 37222024)) else (if q < 37535127 then (q == 37253058) else (if q < 37535804 then (q == 37535127) else (q == 37535804)))))))) else (if q < 41175310 then (if q < 38979858 then (if q < 38013781 then (if q < 37778541 then (if q < 37670064 then (if q < 37595387 then (q == 37552553) else (q == 37595387)) else (if q < 37686813 then (q == 37670064) else (q == 37686813))) else (if q < 37878133 then (if q < 37838801 then (q == 37778541) else (q == 37838801)) else (if q < 37969559 then (q == 37878133) else (q == 37969559)))) else (if q < 38434650 then (if q < 38208662 then (if q < 38029819 then (q == 38013781) else (q == 38029819)) else (if q < 38342922 then (q == 38208662) else (q == 38342922))) else (if q < 38586336 then (if q < 38451399 then (q == 38434650) else (q == 38451399)) else (if q < 38625668 then (q == 38586336) else (if q < 38761316 then (q == 38625668) else (q == 38761316)))))) else (if q < 39966496 then (if q < 39635967 then (if q < 39417476 then (if q < 39310387 then (q == 38979858) else (q == 39310387)) else (if q < 39477736 then (q == 39417476) else (q == 39477736))) else (if q < 39727393 then (if q < 39652716 then (q == 39635967) else (q == 39652716)) else (if q < 39787653 then (q == 39727393) else (if q < 39896130 then (q == 39787653) else (q == 39896130))))) else (if q < 40383502 then (if q < 40209233 then (if q < 40073585 then (q == 39966496) else (q == 40073585)) else (if q < 40225271 then (q == 40209233) else (q == 40225271))) else (if q < 40491979 then (if q < 40400251 then (q == 40383502) else (q == 40400251)) else (if q < 40552239 then (q == 40491979) else (if q < 40643665 then (q == 40552239) else (q == 40643665))))))) else (if q < 43730517 then (if q < 42091582 then (if q < 41535065 then (if q < 41299774 then (if q < 41235570 then (q == 41175310) else (q == 41235570)) else (if q < 41518316 then (q == 41299774) else (q == 41518316))) else (if q < 41848168 then (if q < 41831419 then (q == 41535065) else (q == 41831419)) else (if q < 41848845 then (q == 41848168) else (if q < 41983105 then (q == 41848845) else (q == 41983105))))) else (if q < 42282600 then (if q < 42191174 then (if q < 42130914 then (q == 42091582) else (q == 42130914)) else (if q < 42265851 then (q == 42191174) else (q == 42265851))) else (if q < 42938709 then (if q < 42747691 then (q == 42282600) else (q == 42747691)) else (if q < 43292899 then (q == 42938709) else (if q < 43713768 then (q == 43292899) else (q == 43713768)))))) else (if q < 45831357 then (if q < 44386626 then (if q < 43949008 then (if q < 43888748 then (q == 43730517) else (q == 43888748)) else (if q < 44040434 then (q == 43949008) else (q == 44040434))) else (if q < 44805020 then (if q < 44696543 then (q == 44386626) else (q == 44696543)) else (if q < 45488351 then (q == 44805020) else (if q < 45771097 then (q == 45488351) else (q == 45771097))))) else (if q < 46578892 then (if q < 46427206 then (if q < 46144460 then (q == 45831357) else (q == 46144460)) else (if q < 46443955 then (q == 46427206) else (q == 46443955))) else (if q < 48201789 then (if q < 48026809 then (q == 46578892) else (q == 48026809)) else (if q < 50084138 then (q == 48201789) else (if q < 50740247 then (q == 50084138) else (q == 50740247)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 149899531 32253144 hit4) (upCost.drop 0) 4 38730649 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 22) 3 50740247 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 22) 2 36768366 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 21) 3 50740247 0 = false := by
  change scan (hit4) (13971881 :: downCost.drop 22) 3 50740247 0 = false
  exact scan_reassemble (hit4) 13971881 (downCost.drop 22) 3 50740247 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 21) 2 36790285 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 20) 3 50740247 0 = false := by
  change scan (hit4) (13949962 :: downCost.drop 21) 3 50740247 0 = false
  exact scan_reassemble (hit4) 13949962 (downCost.drop 21) 3 50740247 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 20) 2 36802729 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 19) 3 50740247 0 = false := by
  change scan (hit4) (13937518 :: downCost.drop 20) 3 50740247 0 = false
  exact scan_reassemble (hit4) 13937518 (downCost.drop 20) 3 50740247 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 19) 2 36846695 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 18) 3 50740247 0 = false := by
  change scan (hit4) (13893552 :: downCost.drop 19) 3 50740247 0 = false
  exact scan_reassemble (hit4) 13893552 (downCost.drop 19) 3 50740247 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 18) 2 36882146 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 17) 3 50740247 0 = false := by
  change scan (hit4) (13858101 :: downCost.drop 18) 3 50740247 0 = false
  exact scan_reassemble (hit4) 13858101 (downCost.drop 18) 3 50740247 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 17) 2 36945829 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 16) 3 50740247 0 = false := by
  change scan (hit4) (13794418 :: downCost.drop 17) 3 50740247 0 = false
  exact scan_reassemble (hit4) 13794418 (downCost.drop 17) 3 50740247 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 16) 2 37053275 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 15) 3 50740247 0 = false := by
  change scan (hit4) (13686972 :: downCost.drop 16) 3 50740247 0 = false
  exact scan_reassemble (hit4) 13686972 (downCost.drop 16) 3 50740247 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 15) 2 37117988 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 14) 3 50740247 0 = false := by
  change scan (hit4) (13622259 :: downCost.drop 15) 3 50740247 0 = false
  exact scan_reassemble (hit4) 13622259 (downCost.drop 15) 3 50740247 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 14) 2 37153365 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 13) 3 50740247 0 = false := by
  change scan (hit4) (13586882 :: downCost.drop 14) 3 50740247 0 = false
  exact scan_reassemble (hit4) 13586882 (downCost.drop 14) 3 50740247 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 13) 2 37230568 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 12) 3 50740247 0 = false := by
  change scan (hit4) (13509679 :: downCost.drop 13) 3 50740247 0 = false
  exact scan_reassemble (hit4) 13509679 (downCost.drop 13) 3 50740247 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 12) 2 37272562 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 11) 3 50740247 0 = false := by
  change scan (hit4) (13467685 :: downCost.drop 12) 3 50740247 0 = false
  exact scan_reassemble (hit4) 13467685 (downCost.drop 12) 3 50740247 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 11) 2 37363767 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 10) 3 50740247 0 = false := by
  change scan (hit4) (13376480 :: downCost.drop 11) 3 50740247 0 = false
  exact scan_reassemble (hit4) 13376480 (downCost.drop 11) 3 50740247 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 10) 2 37768339 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 9) 3 50740247 0 = false := by
  change scan (hit4) (12971908 :: downCost.drop 10) 3 50740247 0 = false
  exact scan_reassemble (hit4) 12971908 (downCost.drop 10) 3 50740247 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 9) 2 37911486 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 8) 3 50740247 0 = false := by
  change scan (hit4) (12828761 :: downCost.drop 9) 3 50740247 0 = false
  exact scan_reassemble (hit4) 12828761 (downCost.drop 9) 3 50740247 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 8) 2 38152217 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 7) 3 50740247 0 = false := by
  change scan (hit4) (12588030 :: downCost.drop 8) 3 50740247 0 = false
  exact scan_reassemble (hit4) 12588030 (downCost.drop 8) 3 50740247 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 7) 2 38239824 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 6) 3 50740247 0 = false := by
  change scan (hit4) (12500423 :: downCost.drop 7) 3 50740247 0 = false
  exact scan_reassemble (hit4) 12500423 (downCost.drop 7) 3 50740247 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 6) 2 38738088 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 5) 3 50740247 0 = false := by
  change scan (hit4) (12002159 :: downCost.drop 6) 3 50740247 0 = false
  exact scan_reassemble (hit4) 12002159 (downCost.drop 6) 3 50740247 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 5) 2 38850593 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 4) 3 50740247 0 = false := by
  change scan (hit4) (11889654 :: downCost.drop 5) 3 50740247 0 = false
  exact scan_reassemble (hit4) 11889654 (downCost.drop 5) 3 50740247 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 4) 2 39215958 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 3) 3 50740247 0 = false := by
  change scan (hit4) (11524289 :: downCost.drop 4) 3 50740247 0 = false
  exact scan_reassemble (hit4) 11524289 (downCost.drop 4) 3 50740247 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 3) 2 39625702 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 2) 3 50740247 0 = false := by
  change scan (hit4) (11114545 :: downCost.drop 3) 3 50740247 0 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 3) 3 50740247 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 3) 2 39925221 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 3) 1 28810676 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 2) 2 39925221 10815026 = false := by
  change scan (hit4) (11114545 :: downCost.drop 3) 2 39925221 10815026 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 3) 2 39925221 10815026
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 1) 3 50740247 0 = false := by
  change scan (hit4) (10815026 :: downCost.drop 2) 3 50740247 0 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 2) 3 50740247 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 3) 2 40416674 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 3) 1 29302129 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 2) 2 40416674 10323573 = false := by
  change scan (hit4) (11114545 :: downCost.drop 3) 2 40416674 10323573 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 3) 2 40416674 10323573
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 2) 1 29601648 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 1) 2 40416674 10323573 = false := by
  change scan (hit4) (10815026 :: downCost.drop 2) 2 40416674 10323573 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 2) 2 40416674 10323573
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 50740247 0 = false := by
  change scan (hit4) (10323573 :: downCost.drop 1) 3 50740247 0 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 1) 3 50740247 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 149899531 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 149899531 70983793 3 4 32253144 20243546 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([10323573,10815026,11114545] : List ℕ).toFinset downCost.toFinset 3 11114545 32253144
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := SparseExchangePoints.answer
