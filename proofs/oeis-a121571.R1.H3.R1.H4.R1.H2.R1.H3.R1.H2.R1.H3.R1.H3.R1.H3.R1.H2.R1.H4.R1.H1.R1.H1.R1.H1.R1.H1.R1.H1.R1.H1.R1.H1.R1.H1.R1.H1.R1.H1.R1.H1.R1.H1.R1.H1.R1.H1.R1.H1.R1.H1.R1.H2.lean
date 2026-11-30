import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 150936320+63977946 := by decide +kernel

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
private def hit4Block0 (q : ℕ) : Bool := (if q < 35358942 then (if q < 34977258 then (if q < 34748981 then (if q < 34574001 then (if q < 34563381 then (q == 34529218) else (if q < 34572729 then (q == 34563381) else (q == 34572729))) else (if q < 34583998 then (q == 34574001) else (if q < 34664155 then (q == 34583998) else (q == 34664155)))) else (if q < 34842321 then (if q < 34758978 then (q == 34748981) else (if q < 34799828 then (q == 34758978) else (q == 34799828))) else (if q < 34842998 then (q == 34842321) else (if q < 34885832 then (q == 34842998) else (q == 34885832))))) else (if q < 35115118 then (if q < 35085735 then (if q < 34994309 then (q == 34977258) else (if q < 35018319 then (q == 34994309) else (q == 35018319))) else (if q < 35091987 then (q == 35085735) else (if q < 35109745 then (q == 35091987) else (q == 35109745)))) else (if q < 35185327 then (if q < 35177791 then (q == 35115118) else (if q < 35183962 then (q == 35177791) else (q == 35183962))) else (if q < 35276753 then (q == 35185327) else (if q < 35320264 then (q == 35276753) else (q == 35320264)))))) else (if q < 36070722 then (if q < 35741844 then (if q < 35458124 then (if q < 35443732 then (q == 35358942) else (if q < 35455937 then (q == 35443732) else (q == 35455937))) else (if q < 35539517 then (q == 35458124) else (if q < 35618712 then (q == 35539517) else (q == 35618712)))) else (if q < 35874331 then (if q < 35765854 then (q == 35741844) else (if q < 35771227 then (q == 35765854) else (q == 35771227))) else (if q < 35932862 then (q == 35874331) else (if q < 35977135 then (q == 35932862) else (q == 35977135))))) else (if q < 36557662 then (if q < 36205659 then (if q < 36112072 then (q == 36070722) else (if q < 36195626 then (q == 36112072) else (q == 36195626))) else (if q < 36287052 then (q == 36205659) else (if q < 36445730 then (q == 36287052) else (q == 36445730)))) else (if q < 36641327 then (if q < 36631330 then (q == 36557662) else (if q < 36633244 then (q == 36631330) else (q == 36633244))) else (if q < 36724670 then (q == 36641327) else (if q < 36768181 then (q == 36724670) else (q == 36768181)))))))
private def hit4Block1 (q : ℕ) : Bool := (if q < 38391078 then (if q < 37513266 then (if q < 37213771 then (if q < 37034587 then (if q < 36943161 then (q == 36900668) else (q == 36943161)) else (if q < 37051638 then (q == 37034587) else (if q < 37101839 then (q == 37051638) else (q == 37101839)))) else (if q < 37297436 then (if q < 37241291 then (q == 37213771) else (if q < 37287439 then (q == 37241291) else (q == 37287439))) else (if q < 37380779 then (q == 37297436) else (if q < 37501061 then (q == 37380779) else (q == 37501061))))) else (if q < 37799173 then (if q < 37653576 then (if q < 37648203 then (q == 37513266) else (q == 37648203)) else (if q < 37690696 then (q == 37653576) else (if q < 37734969 then (q == 37690696) else (q == 37734969)))) else (if q < 38077975 then (if q < 37828556 then (q == 37799173) else (if q < 37897400 then (q == 37828556) else (q == 37897400))) else (if q < 38157170 then (q == 38077975) else (if q < 38169401 then (q == 38157170) else (q == 38169401)))))) else (if q < 40273427 then (if q < 39138613 then (if q < 38690573 then (if q < 38482504 then (q == 38391078) else (q == 38482504)) else (if q < 38825510 then (q == 38690573) else (if q < 39096120 then (q == 38825510) else (q == 39096120)))) else (if q < 39481619 then (if q < 39271100 then (q == 39138613) else (if q < 39438108 then (q == 39271100) else (q == 39438108))) else (if q < 39573045 then (q == 39481619) else (if q < 39710905 then (q == 39573045) else (q == 39710905))))) else (if q < 41195942 then (if q < 40448407 then (if q < 40367014 then (q == 40273427) else (q == 40367014)) else (if q < 41020962 then (q == 40448407) else (if q < 41153449 then (q == 41020962) else (q == 41153449)))) else (if q < 42986865 then (if q < 41809558 then (q == 41195942) else (if q < 42330756 then (q == 41809558) else (q == 42330756))) else (if q < 43078291 then (q == 42986865) else (if q < 43734400 then (q == 43078291) else (q == 43734400)))))))
private def hit4 (q : ℕ) : Bool := (if q < 36900668 then hit4Block0 q else hit4Block1 q)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 150936320 34528488 hit4) (upCost.drop 0) 4 29449458 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan hit4 (downCost.drop 20) 3 43734400 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan hit4 (downCost.drop 20) 2 29762519 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan hit4 (downCost.drop 19) 3 43734400 0 = false := by
  change scan hit4 (13971881 :: downCost.drop 20) 3 43734400 0 = false
  exact scan_reassemble hit4 13971881 (downCost.drop 20) 3 43734400 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan hit4 (downCost.drop 19) 2 29784438 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan hit4 (downCost.drop 18) 3 43734400 0 = false := by
  change scan hit4 (13949962 :: downCost.drop 19) 3 43734400 0 = false
  exact scan_reassemble hit4 13949962 (downCost.drop 19) 3 43734400 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan hit4 (downCost.drop 18) 2 29796882 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan hit4 (downCost.drop 17) 3 43734400 0 = false := by
  change scan hit4 (13937518 :: downCost.drop 18) 3 43734400 0 = false
  exact scan_reassemble hit4 13937518 (downCost.drop 18) 3 43734400 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan hit4 (downCost.drop 17) 2 29840848 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan hit4 (downCost.drop 16) 3 43734400 0 = false := by
  change scan hit4 (13893552 :: downCost.drop 17) 3 43734400 0 = false
  exact scan_reassemble hit4 13893552 (downCost.drop 17) 3 43734400 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan hit4 (downCost.drop 16) 2 29876299 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan hit4 (downCost.drop 15) 3 43734400 0 = false := by
  change scan hit4 (13858101 :: downCost.drop 16) 3 43734400 0 = false
  exact scan_reassemble hit4 13858101 (downCost.drop 16) 3 43734400 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan hit4 (downCost.drop 15) 2 29939982 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan hit4 (downCost.drop 14) 3 43734400 0 = false := by
  change scan hit4 (13794418 :: downCost.drop 15) 3 43734400 0 = false
  exact scan_reassemble hit4 13794418 (downCost.drop 15) 3 43734400 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan hit4 (downCost.drop 14) 2 30047428 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan hit4 (downCost.drop 13) 3 43734400 0 = false := by
  change scan hit4 (13686972 :: downCost.drop 14) 3 43734400 0 = false
  exact scan_reassemble hit4 13686972 (downCost.drop 14) 3 43734400 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan hit4 (downCost.drop 13) 2 30112141 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan hit4 (downCost.drop 12) 3 43734400 0 = false := by
  change scan hit4 (13622259 :: downCost.drop 13) 3 43734400 0 = false
  exact scan_reassemble hit4 13622259 (downCost.drop 13) 3 43734400 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan hit4 (downCost.drop 12) 2 30147518 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan hit4 (downCost.drop 11) 3 43734400 0 = false := by
  change scan hit4 (13586882 :: downCost.drop 12) 3 43734400 0 = false
  exact scan_reassemble hit4 13586882 (downCost.drop 12) 3 43734400 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan hit4 (downCost.drop 11) 2 30224721 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan hit4 (downCost.drop 10) 3 43734400 0 = false := by
  change scan hit4 (13509679 :: downCost.drop 11) 3 43734400 0 = false
  exact scan_reassemble hit4 13509679 (downCost.drop 11) 3 43734400 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan hit4 (downCost.drop 10) 2 30266715 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan hit4 (downCost.drop 9) 3 43734400 0 = false := by
  change scan hit4 (13467685 :: downCost.drop 10) 3 43734400 0 = false
  exact scan_reassemble hit4 13467685 (downCost.drop 10) 3 43734400 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan hit4 (downCost.drop 9) 2 30357920 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan hit4 (downCost.drop 8) 3 43734400 0 = false := by
  change scan hit4 (13376480 :: downCost.drop 9) 3 43734400 0 = false
  exact scan_reassemble hit4 13376480 (downCost.drop 9) 3 43734400 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan hit4 (downCost.drop 8) 2 30762492 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan hit4 (downCost.drop 7) 3 43734400 0 = false := by
  change scan hit4 (12971908 :: downCost.drop 8) 3 43734400 0 = false
  exact scan_reassemble hit4 12971908 (downCost.drop 8) 3 43734400 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan hit4 (downCost.drop 7) 2 30905639 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan hit4 (downCost.drop 6) 3 43734400 0 = false := by
  change scan hit4 (12828761 :: downCost.drop 7) 3 43734400 0 = false
  exact scan_reassemble hit4 12828761 (downCost.drop 7) 3 43734400 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan hit4 (downCost.drop 6) 2 31146370 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan hit4 (downCost.drop 5) 3 43734400 0 = false := by
  change scan hit4 (12588030 :: downCost.drop 6) 3 43734400 0 = false
  exact scan_reassemble hit4 12588030 (downCost.drop 6) 3 43734400 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan hit4 (downCost.drop 5) 2 31233977 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan hit4 (downCost.drop 4) 3 43734400 0 = false := by
  change scan hit4 (12500423 :: downCost.drop 5) 3 43734400 0 = false
  exact scan_reassemble hit4 12500423 (downCost.drop 5) 3 43734400 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan hit4 (downCost.drop 4) 2 31732241 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan hit4 (downCost.drop 3) 3 43734400 0 = false := by
  change scan hit4 (12002159 :: downCost.drop 4) 3 43734400 0 = false
  exact scan_reassemble hit4 12002159 (downCost.drop 4) 3 43734400 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan hit4 (downCost.drop 3) 2 31844746 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan hit4 (downCost.drop 2) 3 43734400 0 = false := by
  change scan hit4 (11889654 :: downCost.drop 3) 3 43734400 0 = false
  exact scan_reassemble hit4 11889654 (downCost.drop 3) 3 43734400 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan hit4 (downCost.drop 2) 2 32210111 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan hit4 (downCost.drop 1) 3 43734400 0 = false := by
  change scan hit4 (11524289 :: downCost.drop 2) 3 43734400 0 = false
  exact scan_reassemble hit4 11524289 (downCost.drop 2) 3 43734400 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan hit4 (downCost.drop 1) 2 32619855 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan hit4 (downCost.drop 0) 3 43734400 0 = false := by
  change scan hit4 (11114545 :: downCost.drop 1) 3 43734400 0 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 1) 3 43734400 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 150936320 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 150936320 63977946 3 4 34528488 20243546 downCost upCost queries hit4 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := SparseExchangePoints.answer
