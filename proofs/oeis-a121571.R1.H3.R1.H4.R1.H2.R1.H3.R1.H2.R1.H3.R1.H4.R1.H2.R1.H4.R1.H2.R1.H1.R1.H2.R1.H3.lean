import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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



private def downCost : List ℕ := [5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 145648528+75234796 := by decide +kernel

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
private def hit6 (q : ℕ) : Bool := (if q < 25325354 then (if q < 22894662 then (if q < 21650720 then (if q < 21489579 then (if q < 21372068 then (if q < 21355319 then (q == 21163999) else (q == 21355319)) else (if q < 21446745 then (q == 21372068) else (q == 21446745))) else (if q < 21507005 then (if q < 21506328 then (q == 21489579) else (q == 21506328)) else (if q < 21560382 then (q == 21507005) else (if q < 21598056 then (q == 21560382) else (q == 21598056))))) else (if q < 21928585 then (if q < 21789074 then (if q < 21749742 then (q == 21650720) else (q == 21749742)) else (if q < 21820108 then (q == 21789074) else (q == 21820108))) else (if q < 22119603 then (if q < 22102854 then (q == 21928585) else (q == 22102854)) else (if q < 22345591 then (q == 22119603) else (if q < 22405851 then (q == 22345591) else (q == 22405851)))))) else (if q < 23617711 then (if q < 23371928 then (if q < 23129902 then (if q < 22954922 then (q == 22894662) else (q == 22954922)) else (if q < 23236991 then (q == 23129902) else (q == 23236991))) else (if q < 23546908 then (if q < 23388677 then (q == 23371928) else (q == 23388677)) else (if q < 23550771 then (q == 23546908) else (if q < 23567520 then (q == 23550771) else (q == 23567520))))) else (if q < 24044786 then (if q < 23877437 then (if q < 23702457 then (q == 23617711) else (q == 23702457)) else (if q < 23984526 then (q == 23877437) else (q == 23984526))) else (if q < 24994825 then (if q < 24463180 then (q == 24044786) else (q == 24463180)) else (if q < 25012251 then (q == 24994825) else (if q < 25146511 then (q == 25012251) else (q == 25146511))))))) else (if q < 27859949 then (if q < 26102115 then (if q < 25742360 then (if q < 25608100 then (if q < 25429257 then (q == 25325354) else (q == 25429257)) else (if q < 25668360 then (q == 25608100) else (q == 25668360))) else (if q < 25802620 then (if q < 25759786 then (q == 25742360) else (q == 25759786)) else (if q < 25911097 then (q == 25802620) else (if q < 26085366 then (q == 25911097) else (q == 26085366))))) else (if q < 27207703 then (if q < 26658632 then (if q < 26415895 then (q == 26102115) else (q == 26415895)) else (if q < 26877174 then (q == 26658632) else (q == 26877174))) else (if q < 27550032 then (if q < 27533283 then (q == 27207703) else (q == 27533283)) else (if q < 27624709 then (q == 27550032) else (if q < 27684969 then (q == 27624709) else (q == 27684969)))))) else (if q < 30338147 then (if q < 29307866 then (if q < 28280818 then (if q < 27863812 then (q == 27859949) else (q == 27863812)) else (if q < 28297567 then (q == 28280818) else (q == 28297567))) else (if q < 29742298 then (if q < 29590612 then (q == 29307866) else (q == 29590612)) else (if q < 29921141 then (q == 29742298) else (if q < 30055401 then (q == 29921141) else (q == 30055401))))) else (if q < 31937750 then (if q < 31190215 then (if q < 30398407 then (q == 30338147) else (q == 30398407)) else (if q < 31786064 then (q == 31190215) else (if q < 31846324 then (q == 31786064) else (q == 31846324)))) else (if q < 33903653 then (if q < 32593859 then (q == 31937750) else (q == 32593859)) else (if q < 34651188 then (q == 33903653) else (if q < 36099105 then (q == 34651188) else (q == 36099105))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up6 : scan (rejectedDemand queries 145648528 21098794 hit6) (upCost.drop 0) 6 54136002 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk0 : scan (hit6) (downCost.drop 6) 3 36099105 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk1 : scan (hit6) (downCost.drop 6) 2 26515274 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk2 : scan (hit6) (downCost.drop 5) 3 36099105 0 = false := by
  change scan (hit6) (9583831 :: downCost.drop 6) 3 36099105 0 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 6) 3 36099105 0
    (by decide) (by decide) down6Chunk0 down6Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk3 : scan (hit6) (downCost.drop 5) 2 27588525 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk4 : scan (hit6) (downCost.drop 4) 3 36099105 0 = false := by
  change scan (hit6) (8510580 :: downCost.drop 5) 3 36099105 0 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 5) 3 36099105 0
    (by decide) (by decide) down6Chunk2 down6Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk5 : scan (hit6) (downCost.drop 4) 2 27824461 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk6 : scan (hit6) (downCost.drop 3) 3 36099105 0 = false := by
  change scan (hit6) (8274644 :: downCost.drop 4) 3 36099105 0 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 4) 3 36099105 0
    (by decide) (by decide) down6Chunk4 down6Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk7 : scan (hit6) (downCost.drop 10) 2 28318838 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk8 : scan (hit6) (downCost.drop 10) 1 17204293 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk9 : scan (hit6) (downCost.drop 9) 2 28318838 7780267 = false := by
  change scan (hit6) (11114545 :: downCost.drop 10) 2 28318838 7780267 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 10) 2 28318838 7780267
    (by decide) (by decide) down6Chunk7 down6Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk10 : scan (hit6) (downCost.drop 9) 1 17503812 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk11 : scan (hit6) (downCost.drop 8) 2 28318838 7780267 = false := by
  change scan (hit6) (10815026 :: downCost.drop 9) 2 28318838 7780267 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 9) 2 28318838 7780267
    (by decide) (by decide) down6Chunk9 down6Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk12 : scan (hit6) (downCost.drop 8) 1 17995265 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk13 : scan (hit6) (downCost.drop 7) 2 28318838 7780267 = false := by
  change scan (hit6) (10323573 :: downCost.drop 8) 2 28318838 7780267 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 8) 2 28318838 7780267
    (by decide) (by decide) down6Chunk11 down6Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk14 : scan (hit6) (downCost.drop 7) 1 18540601 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk15 : scan (hit6) (downCost.drop 6) 2 28318838 7780267 = false := by
  change scan (hit6) (9778237 :: downCost.drop 7) 2 28318838 7780267 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 7) 2 28318838 7780267
    (by decide) (by decide) down6Chunk13 down6Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk16 : scan (hit6) (downCost.drop 6) 1 18735007 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk17 : scan (hit6) (downCost.drop 5) 2 28318838 7780267 = false := by
  change scan (hit6) (9583831 :: downCost.drop 6) 2 28318838 7780267 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 6) 2 28318838 7780267
    (by decide) (by decide) down6Chunk15 down6Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk18 : scan (hit6) (downCost.drop 5) 1 19808258 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk19 : scan (hit6) (downCost.drop 4) 2 28318838 7780267 = false := by
  change scan (hit6) (8510580 :: downCost.drop 5) 2 28318838 7780267 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 5) 2 28318838 7780267
    (by decide) (by decide) down6Chunk17 down6Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk20 : scan (hit6) (downCost.drop 4) 1 20044194 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk21 : scan (hit6) (downCost.drop 3) 2 28318838 7780267 = false := by
  change scan (hit6) (8274644 :: downCost.drop 4) 2 28318838 7780267 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 4) 2 28318838 7780267
    (by decide) (by decide) down6Chunk19 down6Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk22 : scan (hit6) (downCost.drop 2) 3 36099105 0 = false := by
  change scan (hit6) (7780267 :: downCost.drop 3) 3 36099105 0 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 3) 3 36099105 0
    (by decide) (by decide) down6Chunk6 down6Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk23 : scan (hit6) (downCost.drop 10) 2 28577591 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk24 : scan (hit6) (downCost.drop 10) 1 17463046 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk25 : scan (hit6) (downCost.drop 9) 2 28577591 7521514 = false := by
  change scan (hit6) (11114545 :: downCost.drop 10) 2 28577591 7521514 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 10) 2 28577591 7521514
    (by decide) (by decide) down6Chunk23 down6Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk26 : scan (hit6) (downCost.drop 9) 1 17762565 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk27 : scan (hit6) (downCost.drop 8) 2 28577591 7521514 = false := by
  change scan (hit6) (10815026 :: downCost.drop 9) 2 28577591 7521514 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 9) 2 28577591 7521514
    (by decide) (by decide) down6Chunk25 down6Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk28 : scan (hit6) (downCost.drop 8) 1 18254018 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk29 : scan (hit6) (downCost.drop 7) 2 28577591 7521514 = false := by
  change scan (hit6) (10323573 :: downCost.drop 8) 2 28577591 7521514 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 8) 2 28577591 7521514
    (by decide) (by decide) down6Chunk27 down6Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk30 : scan (hit6) (downCost.drop 7) 1 18799354 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk31 : scan (hit6) (downCost.drop 6) 2 28577591 7521514 = false := by
  change scan (hit6) (9778237 :: downCost.drop 7) 2 28577591 7521514 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 7) 2 28577591 7521514
    (by decide) (by decide) down6Chunk29 down6Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk32 : scan (hit6) (downCost.drop 6) 1 18993760 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk33 : scan (hit6) (downCost.drop 5) 2 28577591 7521514 = false := by
  change scan (hit6) (9583831 :: downCost.drop 6) 2 28577591 7521514 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 6) 2 28577591 7521514
    (by decide) (by decide) down6Chunk31 down6Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk34 : scan (hit6) (downCost.drop 5) 1 20067011 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk35 : scan (hit6) (downCost.drop 4) 2 28577591 7521514 = false := by
  change scan (hit6) (8510580 :: downCost.drop 5) 2 28577591 7521514 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 5) 2 28577591 7521514
    (by decide) (by decide) down6Chunk33 down6Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk36 : scan (hit6) (downCost.drop 4) 1 20302947 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk37 : scan (hit6) (downCost.drop 3) 2 28577591 7521514 = false := by
  change scan (hit6) (8274644 :: downCost.drop 4) 2 28577591 7521514 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 4) 2 28577591 7521514
    (by decide) (by decide) down6Chunk35 down6Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk38 : scan (hit6) (downCost.drop 3) 1 20797324 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk39 : scan (hit6) (downCost.drop 2) 2 28577591 7521514 = false := by
  change scan (hit6) (7780267 :: downCost.drop 3) 2 28577591 7521514 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 3) 2 28577591 7521514
    (by decide) (by decide) down6Chunk37 down6Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk40 : scan (hit6) (downCost.drop 1) 3 36099105 0 = false := by
  change scan (hit6) (7521514 :: downCost.drop 2) 3 36099105 0 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 2) 3 36099105 0
    (by decide) (by decide) down6Chunk22 down6Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk41 : scan (hit6) (downCost.drop 10) 2 30302092 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk42 : scan (hit6) (downCost.drop 10) 1 19187547 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk43 : scan (hit6) (downCost.drop 9) 2 30302092 5797013 = false := by
  change scan (hit6) (11114545 :: downCost.drop 10) 2 30302092 5797013 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 10) 2 30302092 5797013
    (by decide) (by decide) down6Chunk41 down6Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk44 : scan (hit6) (downCost.drop 9) 1 19487066 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk45 : scan (hit6) (downCost.drop 8) 2 30302092 5797013 = false := by
  change scan (hit6) (10815026 :: downCost.drop 9) 2 30302092 5797013 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 9) 2 30302092 5797013
    (by decide) (by decide) down6Chunk43 down6Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk46 : scan (hit6) (downCost.drop 8) 1 19978519 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk47 : scan (hit6) (downCost.drop 7) 2 30302092 5797013 = false := by
  change scan (hit6) (10323573 :: downCost.drop 8) 2 30302092 5797013 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 8) 2 30302092 5797013
    (by decide) (by decide) down6Chunk45 down6Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk48 : scan (hit6) (downCost.drop 7) 1 20523855 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk49 : scan (hit6) (downCost.drop 6) 2 30302092 5797013 = false := by
  change scan (hit6) (9778237 :: downCost.drop 7) 2 30302092 5797013 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 7) 2 30302092 5797013
    (by decide) (by decide) down6Chunk47 down6Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk50 : scan (hit6) (downCost.drop 6) 1 20718261 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk51 : scan (hit6) (downCost.drop 5) 2 30302092 5797013 = false := by
  change scan (hit6) (9583831 :: downCost.drop 6) 2 30302092 5797013 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 6) 2 30302092 5797013
    (by decide) (by decide) down6Chunk49 down6Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk52 : scan (hit6) (downCost.drop 5) 1 21791512 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk53 : scan (hit6) (downCost.drop 4) 2 30302092 5797013 = false := by
  change scan (hit6) (8510580 :: downCost.drop 5) 2 30302092 5797013 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 5) 2 30302092 5797013
    (by decide) (by decide) down6Chunk51 down6Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk54 : scan (hit6) (downCost.drop 4) 1 22027448 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk55 : scan (hit6) (downCost.drop 3) 2 30302092 5797013 = false := by
  change scan (hit6) (8274644 :: downCost.drop 4) 2 30302092 5797013 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 4) 2 30302092 5797013
    (by decide) (by decide) down6Chunk53 down6Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk56 : scan (hit6) (downCost.drop 3) 1 22521825 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk57 : scan (hit6) (downCost.drop 2) 2 30302092 5797013 = false := by
  change scan (hit6) (7780267 :: downCost.drop 3) 2 30302092 5797013 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 3) 2 30302092 5797013
    (by decide) (by decide) down6Chunk55 down6Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk58 : scan (hit6) (downCost.drop 2) 1 22780578 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk59 : scan (hit6) (downCost.drop 1) 2 30302092 5797013 = false := by
  change scan (hit6) (7521514 :: downCost.drop 2) 2 30302092 5797013 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 2) 2 30302092 5797013
    (by decide) (by decide) down6Chunk57 down6Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6 : scan (hit6) (downCost.drop 0) 3 36099105 0 = false := by
  change scan (hit6) (5797013 :: downCost.drop 1) 3 36099105 0 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 1) 3 36099105 0
    (by decide) (by decide) down6Chunk40 down6Chunk59

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row6 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=6) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 145648528 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 145648528 75234796 3 6 21098794 39135691 downCost upCost queries hit6 downOrder upOrder qBound
  · exact floor ([5797013,7521514,7780267] : List ℕ).toFinset downCost.toFinset 3 7780267 21098794
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950,7761299,8417408,10474737] : List ℕ).toFinset upCost.toFinset 6 10474737 39135691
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=6 := by omega
  exact row6 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := SparseExchangePoints.answer
