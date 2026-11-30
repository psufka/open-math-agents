import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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


private def downCost : List ℕ := [11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 140121294+74792972 := by decide +kernel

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
private def hit4Block0 (q : ℕ) : Bool := (if q < 50525931 then (if q < 49911146 then (if q < 49297530 then (if q < 49206104 then (q == 48984427) else (q == 49206104)) else (if q < 49505599 then (q == 49297530) else (if q < 49640536 then (q == 49505599) else (q == 49640536)))) else (if q < 50253134 then (if q < 49953639 then (q == 49911146) else (if q < 50086126 then (q == 49953639) else (q == 50086126))) else (if q < 50296645 then (q == 50253134) else (if q < 50388071 then (q == 50296645) else (q == 50388071))))) else (if q < 52010968 then (if q < 51263433 then (if q < 51088453 then (q == 50525931) else (if q < 51182040 then (q == 51088453) else (q == 51182040))) else (if q < 51835988 then (q == 51263433) else (if q < 51968475 then (q == 51835988) else (q == 51968475)))) else (if q < 53801891 then (if q < 52624584 then (q == 52010968) else (if q < 53145782 then (q == 52624584) else (q == 53145782))) else (if q < 53893317 then (q == 53801891) else (if q < 54549426 then (q == 53893317) else (q == 54549426))))))
private def hit4 (q : ℕ) : Bool := hit4Block0 q

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 140121294 48980266 hit4) (upCost.drop 0) 4 25812706 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan hit4 (downCost.drop 6) 4 54549426 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan hit4 (downCost.drop 8) 3 41577518 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan hit4 (downCost.drop 8) 2 28109833 26439593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan hit4 (downCost.drop 7) 3 41577518 12971908 = false := by
  change scan hit4 (13467685 :: downCost.drop 8) 3 41577518 12971908 = false
  exact scan_reassemble hit4 13467685 (downCost.drop 8) 3 41577518 12971908
    (by decide) (by decide) down4Chunk1 down4Chunk2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan hit4 (downCost.drop 7) 2 28201038 26348388 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan hit4 (downCost.drop 6) 3 41577518 12971908 = false := by
  change scan hit4 (13376480 :: downCost.drop 7) 3 41577518 12971908 = false
  exact scan_reassemble hit4 13376480 (downCost.drop 7) 3 41577518 12971908
    (by decide) (by decide) down4Chunk3 down4Chunk4

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan hit4 (downCost.drop 5) 4 54549426 0 = false := by
  change scan hit4 (12971908 :: downCost.drop 6) 4 54549426 0 = false
  exact scan_reassemble hit4 12971908 (downCost.drop 6) 4 54549426 0
    (by decide) (by decide) down4Chunk0 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan hit4 (downCost.drop 10) 3 41720665 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan hit4 (downCost.drop 10) 2 28133783 26415643 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan hit4 (downCost.drop 9) 3 41720665 12828761 = false := by
  change scan hit4 (13586882 :: downCost.drop 10) 3 41720665 12828761 = false
  exact scan_reassemble hit4 13586882 (downCost.drop 10) 3 41720665 12828761
    (by decide) (by decide) down4Chunk7 down4Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan hit4 (downCost.drop 9) 2 28210986 26338440 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan hit4 (downCost.drop 8) 3 41720665 12828761 = false := by
  change scan hit4 (13509679 :: downCost.drop 9) 3 41720665 12828761 = false
  exact scan_reassemble hit4 13509679 (downCost.drop 9) 3 41720665 12828761
    (by decide) (by decide) down4Chunk9 down4Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan hit4 (downCost.drop 8) 2 28252980 26296446 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan hit4 (downCost.drop 7) 3 41720665 12828761 = false := by
  change scan hit4 (13467685 :: downCost.drop 8) 3 41720665 12828761 = false
  exact scan_reassemble hit4 13467685 (downCost.drop 8) 3 41720665 12828761
    (by decide) (by decide) down4Chunk11 down4Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan hit4 (downCost.drop 7) 2 28344185 26205241 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan hit4 (downCost.drop 6) 3 41720665 12828761 = false := by
  change scan hit4 (13376480 :: downCost.drop 7) 3 41720665 12828761 = false
  exact scan_reassemble hit4 13376480 (downCost.drop 7) 3 41720665 12828761
    (by decide) (by decide) down4Chunk13 down4Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan hit4 (downCost.drop 6) 2 28748757 25800669 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan hit4 (downCost.drop 5) 3 41720665 12828761 = false := by
  change scan hit4 (12971908 :: downCost.drop 6) 3 41720665 12828761 = false
  exact scan_reassemble hit4 12971908 (downCost.drop 6) 3 41720665 12828761
    (by decide) (by decide) down4Chunk15 down4Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan hit4 (downCost.drop 4) 4 54549426 0 = false := by
  change scan hit4 (12828761 :: downCost.drop 5) 4 54549426 0 = false
  exact scan_reassemble hit4 12828761 (downCost.drop 5) 4 54549426 0
    (by decide) (by decide) down4Chunk6 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan hit4 (downCost.drop 12) 3 41961396 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan hit4 (downCost.drop 12) 2 28274424 26275002 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan hit4 (downCost.drop 11) 3 41961396 12588030 = false := by
  change scan hit4 (13686972 :: downCost.drop 12) 3 41961396 12588030 = false
  exact scan_reassemble hit4 13686972 (downCost.drop 12) 3 41961396 12588030
    (by decide) (by decide) down4Chunk19 down4Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan hit4 (downCost.drop 11) 2 28339137 26210289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan hit4 (downCost.drop 10) 3 41961396 12588030 = false := by
  change scan hit4 (13622259 :: downCost.drop 11) 3 41961396 12588030 = false
  exact scan_reassemble hit4 13622259 (downCost.drop 11) 3 41961396 12588030
    (by decide) (by decide) down4Chunk21 down4Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan hit4 (downCost.drop 10) 2 28374514 26174912 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan hit4 (downCost.drop 9) 3 41961396 12588030 = false := by
  change scan hit4 (13586882 :: downCost.drop 10) 3 41961396 12588030 = false
  exact scan_reassemble hit4 13586882 (downCost.drop 10) 3 41961396 12588030
    (by decide) (by decide) down4Chunk23 down4Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan hit4 (downCost.drop 9) 2 28451717 26097709 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan hit4 (downCost.drop 8) 3 41961396 12588030 = false := by
  change scan hit4 (13509679 :: downCost.drop 9) 3 41961396 12588030 = false
  exact scan_reassemble hit4 13509679 (downCost.drop 9) 3 41961396 12588030
    (by decide) (by decide) down4Chunk25 down4Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan hit4 (downCost.drop 8) 2 28493711 26055715 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan hit4 (downCost.drop 7) 3 41961396 12588030 = false := by
  change scan hit4 (13467685 :: downCost.drop 8) 3 41961396 12588030 = false
  exact scan_reassemble hit4 13467685 (downCost.drop 8) 3 41961396 12588030
    (by decide) (by decide) down4Chunk27 down4Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan hit4 (downCost.drop 7) 2 28584916 25964510 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan hit4 (downCost.drop 6) 3 41961396 12588030 = false := by
  change scan hit4 (13376480 :: downCost.drop 7) 3 41961396 12588030 = false
  exact scan_reassemble hit4 13376480 (downCost.drop 7) 3 41961396 12588030
    (by decide) (by decide) down4Chunk29 down4Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan hit4 (downCost.drop 6) 2 28989488 25559938 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan hit4 (downCost.drop 5) 3 41961396 12588030 = false := by
  change scan hit4 (12971908 :: downCost.drop 6) 3 41961396 12588030 = false
  exact scan_reassemble hit4 12971908 (downCost.drop 6) 3 41961396 12588030
    (by decide) (by decide) down4Chunk31 down4Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan hit4 (downCost.drop 5) 2 29132635 25416791 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan hit4 (downCost.drop 4) 3 41961396 12588030 = false := by
  change scan hit4 (12828761 :: downCost.drop 5) 3 41961396 12588030 = false
  exact scan_reassemble hit4 12828761 (downCost.drop 5) 3 41961396 12588030
    (by decide) (by decide) down4Chunk33 down4Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan hit4 (downCost.drop 3) 4 54549426 0 = false := by
  change scan hit4 (12588030 :: downCost.drop 4) 4 54549426 0 = false
  exact scan_reassemble hit4 12588030 (downCost.drop 4) 4 54549426 0
    (by decide) (by decide) down4Chunk18 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan hit4 (downCost.drop 14) 3 42049003 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan hit4 (downCost.drop 14) 2 28190902 26358524 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan hit4 (downCost.drop 13) 3 42049003 12500423 = false := by
  change scan hit4 (13858101 :: downCost.drop 14) 3 42049003 12500423 = false
  exact scan_reassemble hit4 13858101 (downCost.drop 14) 3 42049003 12500423
    (by decide) (by decide) down4Chunk37 down4Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan hit4 (downCost.drop 13) 2 28254585 26294841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan hit4 (downCost.drop 12) 3 42049003 12500423 = false := by
  change scan hit4 (13794418 :: downCost.drop 13) 3 42049003 12500423 = false
  exact scan_reassemble hit4 13794418 (downCost.drop 13) 3 42049003 12500423
    (by decide) (by decide) down4Chunk39 down4Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan hit4 (downCost.drop 12) 2 28362031 26187395 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan hit4 (downCost.drop 11) 3 42049003 12500423 = false := by
  change scan hit4 (13686972 :: downCost.drop 12) 3 42049003 12500423 = false
  exact scan_reassemble hit4 13686972 (downCost.drop 12) 3 42049003 12500423
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan hit4 (downCost.drop 11) 2 28426744 26122682 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan hit4 (downCost.drop 10) 3 42049003 12500423 = false := by
  change scan hit4 (13622259 :: downCost.drop 11) 3 42049003 12500423 = false
  exact scan_reassemble hit4 13622259 (downCost.drop 11) 3 42049003 12500423
    (by decide) (by decide) down4Chunk43 down4Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan hit4 (downCost.drop 10) 2 28462121 26087305 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan hit4 (downCost.drop 9) 3 42049003 12500423 = false := by
  change scan hit4 (13586882 :: downCost.drop 10) 3 42049003 12500423 = false
  exact scan_reassemble hit4 13586882 (downCost.drop 10) 3 42049003 12500423
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan hit4 (downCost.drop 9) 2 28539324 26010102 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan hit4 (downCost.drop 8) 3 42049003 12500423 = false := by
  change scan hit4 (13509679 :: downCost.drop 9) 3 42049003 12500423 = false
  exact scan_reassemble hit4 13509679 (downCost.drop 9) 3 42049003 12500423
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan hit4 (downCost.drop 8) 2 28581318 25968108 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan hit4 (downCost.drop 7) 3 42049003 12500423 = false := by
  change scan hit4 (13467685 :: downCost.drop 8) 3 42049003 12500423 = false
  exact scan_reassemble hit4 13467685 (downCost.drop 8) 3 42049003 12500423
    (by decide) (by decide) down4Chunk49 down4Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan hit4 (downCost.drop 7) 2 28672523 25876903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan hit4 (downCost.drop 6) 3 42049003 12500423 = false := by
  change scan hit4 (13376480 :: downCost.drop 7) 3 42049003 12500423 = false
  exact scan_reassemble hit4 13376480 (downCost.drop 7) 3 42049003 12500423
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan hit4 (downCost.drop 6) 2 29077095 25472331 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan hit4 (downCost.drop 5) 3 42049003 12500423 = false := by
  change scan hit4 (12971908 :: downCost.drop 6) 3 42049003 12500423 = false
  exact scan_reassemble hit4 12971908 (downCost.drop 6) 3 42049003 12500423
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan hit4 (downCost.drop 5) 2 29220242 25329184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan hit4 (downCost.drop 4) 3 42049003 12500423 = false := by
  change scan hit4 (12828761 :: downCost.drop 5) 3 42049003 12500423 = false
  exact scan_reassemble hit4 12828761 (downCost.drop 5) 3 42049003 12500423
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan hit4 (downCost.drop 4) 2 29460973 25088453 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan hit4 (downCost.drop 3) 3 42049003 12500423 = false := by
  change scan hit4 (12588030 :: downCost.drop 4) 3 42049003 12500423 = false
  exact scan_reassemble hit4 12588030 (downCost.drop 4) 3 42049003 12500423
    (by decide) (by decide) down4Chunk57 down4Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan hit4 (downCost.drop 2) 4 54549426 0 = false := by
  change scan hit4 (12500423 :: downCost.drop 3) 4 54549426 0 = false
  exact scan_reassemble hit4 12500423 (downCost.drop 3) 4 54549426 0
    (by decide) (by decide) down4Chunk36 down4Chunk59

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan hit4 (downCost.drop 18) 3 42547267 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan hit4 (downCost.drop 18) 2 28575386 25974040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan hit4 (downCost.drop 17) 3 42547267 12002159 = false := by
  change scan hit4 (13971881 :: downCost.drop 18) 3 42547267 12002159 = false
  exact scan_reassemble hit4 13971881 (downCost.drop 18) 3 42547267 12002159
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan hit4 (downCost.drop 17) 2 28597305 25952121 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan hit4 (downCost.drop 16) 3 42547267 12002159 = false := by
  change scan hit4 (13949962 :: downCost.drop 17) 3 42547267 12002159 = false
  exact scan_reassemble hit4 13949962 (downCost.drop 17) 3 42547267 12002159
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan hit4 (downCost.drop 16) 2 28609749 25939677 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan hit4 (downCost.drop 15) 3 42547267 12002159 = false := by
  change scan hit4 (13937518 :: downCost.drop 16) 3 42547267 12002159 = false
  exact scan_reassemble hit4 13937518 (downCost.drop 16) 3 42547267 12002159
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan hit4 (downCost.drop 15) 2 28653715 25895711 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan hit4 (downCost.drop 14) 3 42547267 12002159 = false := by
  change scan hit4 (13893552 :: downCost.drop 15) 3 42547267 12002159 = false
  exact scan_reassemble hit4 13893552 (downCost.drop 15) 3 42547267 12002159
    (by decide) (by decide) down4Chunk67 down4Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan hit4 (downCost.drop 14) 2 28689166 25860260 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan hit4 (downCost.drop 13) 3 42547267 12002159 = false := by
  change scan hit4 (13858101 :: downCost.drop 14) 3 42547267 12002159 = false
  exact scan_reassemble hit4 13858101 (downCost.drop 14) 3 42547267 12002159
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan hit4 (downCost.drop 13) 2 28752849 25796577 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan hit4 (downCost.drop 12) 3 42547267 12002159 = false := by
  change scan hit4 (13794418 :: downCost.drop 13) 3 42547267 12002159 = false
  exact scan_reassemble hit4 13794418 (downCost.drop 13) 3 42547267 12002159
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan hit4 (downCost.drop 12) 2 28860295 25689131 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan hit4 (downCost.drop 11) 3 42547267 12002159 = false := by
  change scan hit4 (13686972 :: downCost.drop 12) 3 42547267 12002159 = false
  exact scan_reassemble hit4 13686972 (downCost.drop 12) 3 42547267 12002159
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan hit4 (downCost.drop 11) 2 28925008 25624418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan hit4 (downCost.drop 10) 3 42547267 12002159 = false := by
  change scan hit4 (13622259 :: downCost.drop 11) 3 42547267 12002159 = false
  exact scan_reassemble hit4 13622259 (downCost.drop 11) 3 42547267 12002159
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan hit4 (downCost.drop 10) 2 28960385 25589041 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan hit4 (downCost.drop 9) 3 42547267 12002159 = false := by
  change scan hit4 (13586882 :: downCost.drop 10) 3 42547267 12002159 = false
  exact scan_reassemble hit4 13586882 (downCost.drop 10) 3 42547267 12002159
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan hit4 (downCost.drop 9) 2 29037588 25511838 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan hit4 (downCost.drop 8) 3 42547267 12002159 = false := by
  change scan hit4 (13509679 :: downCost.drop 9) 3 42547267 12002159 = false
  exact scan_reassemble hit4 13509679 (downCost.drop 9) 3 42547267 12002159
    (by decide) (by decide) down4Chunk79 down4Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan hit4 (downCost.drop 8) 2 29079582 25469844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan hit4 (downCost.drop 7) 3 42547267 12002159 = false := by
  change scan hit4 (13467685 :: downCost.drop 8) 3 42547267 12002159 = false
  exact scan_reassemble hit4 13467685 (downCost.drop 8) 3 42547267 12002159
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan hit4 (downCost.drop 7) 2 29170787 25378639 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan hit4 (downCost.drop 6) 3 42547267 12002159 = false := by
  change scan hit4 (13376480 :: downCost.drop 7) 3 42547267 12002159 = false
  exact scan_reassemble hit4 13376480 (downCost.drop 7) 3 42547267 12002159
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan hit4 (downCost.drop 6) 2 29575359 24974067 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan hit4 (downCost.drop 5) 3 42547267 12002159 = false := by
  change scan hit4 (12971908 :: downCost.drop 6) 3 42547267 12002159 = false
  exact scan_reassemble hit4 12971908 (downCost.drop 6) 3 42547267 12002159
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan hit4 (downCost.drop 5) 2 29718506 24830920 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan hit4 (downCost.drop 4) 3 42547267 12002159 = false := by
  change scan hit4 (12828761 :: downCost.drop 5) 3 42547267 12002159 = false
  exact scan_reassemble hit4 12828761 (downCost.drop 5) 3 42547267 12002159
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan hit4 (downCost.drop 4) 2 29959237 24590189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan hit4 (downCost.drop 3) 3 42547267 12002159 = false := by
  change scan hit4 (12588030 :: downCost.drop 4) 3 42547267 12002159 = false
  exact scan_reassemble hit4 12588030 (downCost.drop 4) 3 42547267 12002159
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan hit4 (downCost.drop 3) 2 30046844 24502582 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan hit4 (downCost.drop 2) 3 42547267 12002159 = false := by
  change scan hit4 (12500423 :: downCost.drop 3) 3 42547267 12002159 = false
  exact scan_reassemble hit4 12500423 (downCost.drop 3) 3 42547267 12002159
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan hit4 (downCost.drop 1) 4 54549426 0 = false := by
  change scan hit4 (12002159 :: downCost.drop 2) 4 54549426 0 = false
  exact scan_reassemble hit4 12002159 (downCost.drop 2) 4 54549426 0
    (by decide) (by decide) down4Chunk60 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan hit4 (downCost.drop 18) 3 42659772 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan hit4 (downCost.drop 18) 2 28687891 25861535 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan hit4 (downCost.drop 17) 3 42659772 11889654 = false := by
  change scan hit4 (13971881 :: downCost.drop 18) 3 42659772 11889654 = false
  exact scan_reassemble hit4 13971881 (downCost.drop 18) 3 42659772 11889654
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan hit4 (downCost.drop 17) 2 28709810 25839616 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan hit4 (downCost.drop 16) 3 42659772 11889654 = false := by
  change scan hit4 (13949962 :: downCost.drop 17) 3 42659772 11889654 = false
  exact scan_reassemble hit4 13949962 (downCost.drop 17) 3 42659772 11889654
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan hit4 (downCost.drop 16) 2 28722254 25827172 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan hit4 (downCost.drop 15) 3 42659772 11889654 = false := by
  change scan hit4 (13937518 :: downCost.drop 16) 3 42659772 11889654 = false
  exact scan_reassemble hit4 13937518 (downCost.drop 16) 3 42659772 11889654
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan hit4 (downCost.drop 15) 2 28766220 25783206 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan hit4 (downCost.drop 14) 3 42659772 11889654 = false := by
  change scan hit4 (13893552 :: downCost.drop 15) 3 42659772 11889654 = false
  exact scan_reassemble hit4 13893552 (downCost.drop 15) 3 42659772 11889654
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan hit4 (downCost.drop 14) 2 28801671 25747755 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan hit4 (downCost.drop 13) 3 42659772 11889654 = false := by
  change scan hit4 (13858101 :: downCost.drop 14) 3 42659772 11889654 = false
  exact scan_reassemble hit4 13858101 (downCost.drop 14) 3 42659772 11889654
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan hit4 (downCost.drop 13) 2 28865354 25684072 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan hit4 (downCost.drop 12) 3 42659772 11889654 = false := by
  change scan hit4 (13794418 :: downCost.drop 13) 3 42659772 11889654 = false
  exact scan_reassemble hit4 13794418 (downCost.drop 13) 3 42659772 11889654
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan hit4 (downCost.drop 12) 2 28972800 25576626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan hit4 (downCost.drop 11) 3 42659772 11889654 = false := by
  change scan hit4 (13686972 :: downCost.drop 12) 3 42659772 11889654 = false
  exact scan_reassemble hit4 13686972 (downCost.drop 12) 3 42659772 11889654
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan hit4 (downCost.drop 11) 2 29037513 25511913 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan hit4 (downCost.drop 10) 3 42659772 11889654 = false := by
  change scan hit4 (13622259 :: downCost.drop 11) 3 42659772 11889654 = false
  exact scan_reassemble hit4 13622259 (downCost.drop 11) 3 42659772 11889654
    (by decide) (by decide) down4Chunk109 down4Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan hit4 (downCost.drop 10) 2 29072890 25476536 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan hit4 (downCost.drop 9) 3 42659772 11889654 = false := by
  change scan hit4 (13586882 :: downCost.drop 10) 3 42659772 11889654 = false
  exact scan_reassemble hit4 13586882 (downCost.drop 10) 3 42659772 11889654
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan hit4 (downCost.drop 9) 2 29150093 25399333 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan hit4 (downCost.drop 8) 3 42659772 11889654 = false := by
  change scan hit4 (13509679 :: downCost.drop 9) 3 42659772 11889654 = false
  exact scan_reassemble hit4 13509679 (downCost.drop 9) 3 42659772 11889654
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan hit4 (downCost.drop 8) 2 29192087 25357339 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan hit4 (downCost.drop 7) 3 42659772 11889654 = false := by
  change scan hit4 (13467685 :: downCost.drop 8) 3 42659772 11889654 = false
  exact scan_reassemble hit4 13467685 (downCost.drop 8) 3 42659772 11889654
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan hit4 (downCost.drop 7) 2 29283292 25266134 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan hit4 (downCost.drop 6) 3 42659772 11889654 = false := by
  change scan hit4 (13376480 :: downCost.drop 7) 3 42659772 11889654 = false
  exact scan_reassemble hit4 13376480 (downCost.drop 7) 3 42659772 11889654
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan hit4 (downCost.drop 6) 2 29687864 24861562 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan hit4 (downCost.drop 5) 3 42659772 11889654 = false := by
  change scan hit4 (12971908 :: downCost.drop 6) 3 42659772 11889654 = false
  exact scan_reassemble hit4 12971908 (downCost.drop 6) 3 42659772 11889654
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan hit4 (downCost.drop 5) 2 29831011 24718415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan hit4 (downCost.drop 4) 3 42659772 11889654 = false := by
  change scan hit4 (12828761 :: downCost.drop 5) 3 42659772 11889654 = false
  exact scan_reassemble hit4 12828761 (downCost.drop 5) 3 42659772 11889654
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan hit4 (downCost.drop 4) 2 30071742 24477684 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan hit4 (downCost.drop 3) 3 42659772 11889654 = false := by
  change scan hit4 (12588030 :: downCost.drop 4) 3 42659772 11889654 = false
  exact scan_reassemble hit4 12588030 (downCost.drop 4) 3 42659772 11889654
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan hit4 (downCost.drop 3) 2 30159349 24390077 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan hit4 (downCost.drop 2) 3 42659772 11889654 = false := by
  change scan hit4 (12500423 :: downCost.drop 3) 3 42659772 11889654 = false
  exact scan_reassemble hit4 12500423 (downCost.drop 3) 3 42659772 11889654
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk128 : scan hit4 (downCost.drop 2) 2 30657613 23891813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk129 : scan hit4 (downCost.drop 1) 3 42659772 11889654 = false := by
  change scan hit4 (12002159 :: downCost.drop 2) 3 42659772 11889654 = false
  exact scan_reassemble hit4 12002159 (downCost.drop 2) 3 42659772 11889654
    (by decide) (by decide) down4Chunk127 down4Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan hit4 (downCost.drop 0) 4 54549426 0 = false := by
  change scan hit4 (11889654 :: downCost.drop 1) 4 54549426 0 = false
  exact scan_reassemble hit4 11889654 (downCost.drop 1) 4 54549426 0
    (by decide) (by decide) down4Chunk94 down4Chunk129

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 140121294 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 140121294 74792972 4 4 48980266 20243546 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([11889654,12002159,12500423,12588030] : List ℕ).toFinset downCost.toFinset 4 12588030 48980266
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := SparseExchangePoints.answer
