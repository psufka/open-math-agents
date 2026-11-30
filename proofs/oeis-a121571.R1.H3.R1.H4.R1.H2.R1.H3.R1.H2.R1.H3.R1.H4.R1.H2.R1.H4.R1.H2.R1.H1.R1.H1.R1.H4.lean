import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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



private def downCost : List ℕ := [3751788,5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 140582102+80301222 := by decide +kernel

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
private def hit6 (q : ℕ) : Bool := (if q < 29050952 then (if q < 26717146 then (if q < 26078739 then (if q < 25547094 then (if q < 25178891 then (if q < 25128700 then (q == 24933819) else (q == 25128700)) else (if q < 25216565 then (q == 25178891) else (if q < 25482890 then (q == 25216565) else (q == 25482890)))) else (if q < 25765636 then (if q < 25704758 then (q == 25547094) else (q == 25704758)) else (if q < 25899896 then (q == 25765636) else (if q < 25970699 then (q == 25899896) else (q == 25970699))))) else (if q < 26513171 then (if q < 26230425 then (if q < 26138999 then (q == 26078739) else (q == 26138999)) else (if q < 26421745 then (q == 26230425) else (if q < 26438494 then (q == 26421745) else (q == 26438494)))) else (if q < 26573431 then (if q < 26556005 then (q == 26513171) else (if q < 26572754 then (q == 26556005) else (q == 26572754))) else (if q < 26626808 then (q == 26573431) else (if q < 26664482 then (q == 26626808) else (q == 26664482)))))) else (if q < 28021348 then (if q < 27169280 then (if q < 26855500 then (if q < 26816168 then (q == 26717146) else (q == 26816168)) else (if q < 26886534 then (q == 26855500) else (if q < 26995011 then (q == 26886534) else (q == 26995011)))) else (if q < 27412017 then (if q < 27186029 then (q == 27169280) else (q == 27186029)) else (if q < 27472277 then (q == 27412017) else (if q < 27961088 then (q == 27472277) else (q == 27961088))))) else (if q < 28613334 then (if q < 28303417 then (if q < 28196328 then (q == 28021348) else (q == 28196328)) else (if q < 28438354 then (q == 28303417) else (if q < 28455103 then (q == 28438354) else (q == 28455103)))) else (if q < 28684137 then (if q < 28617197 then (q == 28613334) else (if q < 28633946 then (q == 28617197) else (q == 28633946))) else (if q < 28768883 then (q == 28684137) else (if q < 28943863 then (q == 28768883) else (q == 28943863))))))) else (if q < 32616458 then (if q < 30808786 then (if q < 30212937 then (if q < 29529606 then (if q < 29111212 then (q == 29050952) else (q == 29111212)) else (if q < 30061251 then (q == 29529606) else (if q < 30078677 then (q == 30061251) else (q == 30078677)))) else (if q < 30495683 then (if q < 30391780 then (q == 30212937) else (q == 30391780)) else (if q < 30674526 then (q == 30495683) else (if q < 30734786 then (q == 30674526) else (q == 30734786))))) else (if q < 31168541 then (if q < 30869046 then (if q < 30826212 then (q == 30808786) else (q == 30826212)) else (if q < 30977523 then (q == 30869046) else (if q < 31151792 then (q == 30977523) else (q == 31151792)))) else (if q < 31943600 then (if q < 31482321 then (q == 31168541) else (if q < 31725058 then (q == 31482321) else (q == 31725058))) else (if q < 32274129 then (q == 31943600) else (if q < 32599709 then (q == 32274129) else (q == 32599709)))))) else (if q < 35121827 then (if q < 33347244 then (if q < 32751395 then (if q < 32691135 then (q == 32616458) else (q == 32691135)) else (if q < 32926375 then (q == 32751395) else (if q < 32930238 then (q == 32926375) else (q == 32930238)))) else (if q < 34657038 then (if q < 33363993 then (q == 33347244) else (if q < 34374292 then (q == 33363993) else (q == 34374292))) else (if q < 34808724 then (q == 34657038) else (if q < 34987567 then (q == 34808724) else (q == 34987567))))) else (if q < 36912750 then (if q < 35464833 then (if q < 35404573 then (q == 35121827) else (q == 35404573)) else (if q < 36256641 then (q == 35464833) else (if q < 36852490 then (q == 36256641) else (q == 36852490)))) else (if q < 38970079 then (if q < 37004176 then (q == 36912750) else (if q < 37660285 then (q == 37004176) else (q == 37660285))) else (if q < 39717614 then (q == 38970079) else (if q < 41165531 then (q == 39717614) else (q == 41165531))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up6 : scan (rejectedDemand queries 140582102 24850582 hit6) (upCost.drop 0) 6 55450640 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk0 : scan (hit6) (downCost.drop 4) 4 41165531 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk1 : scan (hit6) (downCost.drop 4) 3 33385264 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk2 : scan (hit6) (downCost.drop 3) 4 41165531 0 = false := by
  change scan (hit6) (7780267 :: downCost.drop 4) 4 41165531 0 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 4) 4 41165531 0
    (by decide) (by decide) down6Chunk0 down6Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk3 : scan (hit6) (downCost.drop 4) 3 33644017 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk4 : scan (hit6) (downCost.drop 4) 2 25863750 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk5 : scan (hit6) (downCost.drop 3) 3 33644017 7521514 = false := by
  change scan (hit6) (7780267 :: downCost.drop 4) 3 33644017 7521514 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 4) 3 33644017 7521514
    (by decide) (by decide) down6Chunk3 down6Chunk4

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk6 : scan (hit6) (downCost.drop 2) 4 41165531 0 = false := by
  change scan (hit6) (7521514 :: downCost.drop 3) 4 41165531 0 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 3) 4 41165531 0
    (by decide) (by decide) down6Chunk2 down6Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk7 : scan (hit6) (downCost.drop 6) 3 35368518 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk8 : scan (hit6) (downCost.drop 6) 2 26857938 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk9 : scan (hit6) (downCost.drop 5) 3 35368518 5797013 = false := by
  change scan (hit6) (8510580 :: downCost.drop 6) 3 35368518 5797013 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 6) 3 35368518 5797013
    (by decide) (by decide) down6Chunk7 down6Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk10 : scan (hit6) (downCost.drop 5) 2 27093874 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk11 : scan (hit6) (downCost.drop 4) 3 35368518 5797013 = false := by
  change scan (hit6) (8274644 :: downCost.drop 5) 3 35368518 5797013 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 5) 3 35368518 5797013
    (by decide) (by decide) down6Chunk9 down6Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk12 : scan (hit6) (downCost.drop 4) 2 27588251 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk13 : scan (hit6) (downCost.drop 3) 3 35368518 5797013 = false := by
  change scan (hit6) (7780267 :: downCost.drop 4) 3 35368518 5797013 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 4) 3 35368518 5797013
    (by decide) (by decide) down6Chunk11 down6Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk14 : scan (hit6) (downCost.drop 5) 2 27847004 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk15 : scan (hit6) (downCost.drop 5) 1 19572360 21593171 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk16 : scan (hit6) (downCost.drop 4) 2 27847004 13318527 = false := by
  change scan (hit6) (8274644 :: downCost.drop 5) 2 27847004 13318527 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 5) 2 27847004 13318527
    (by decide) (by decide) down6Chunk14 down6Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk17 : scan (hit6) (downCost.drop 4) 1 20066737 21098794 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk18 : scan (hit6) (downCost.drop 3) 2 27847004 13318527 = false := by
  change scan (hit6) (7780267 :: downCost.drop 4) 2 27847004 13318527 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 4) 2 27847004 13318527
    (by decide) (by decide) down6Chunk16 down6Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk19 : scan (hit6) (downCost.drop 2) 3 35368518 5797013 = false := by
  change scan (hit6) (7521514 :: downCost.drop 3) 3 35368518 5797013 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 3) 3 35368518 5797013
    (by decide) (by decide) down6Chunk13 down6Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk20 : scan (hit6) (downCost.drop 1) 4 41165531 0 = false := by
  change scan (hit6) (5797013 :: downCost.drop 2) 4 41165531 0 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 2) 4 41165531 0
    (by decide) (by decide) down6Chunk6 down6Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk21 : scan (hit6) (downCost.drop 9) 3 37413743 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk22 : scan (hit6) (downCost.drop 9) 2 27090170 14075361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk23 : scan (hit6) (downCost.drop 8) 3 37413743 3751788 = false := by
  change scan (hit6) (10323573 :: downCost.drop 9) 3 37413743 3751788 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 9) 3 37413743 3751788
    (by decide) (by decide) down6Chunk21 down6Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk24 : scan (hit6) (downCost.drop 8) 2 27635506 13530025 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk25 : scan (hit6) (downCost.drop 7) 3 37413743 3751788 = false := by
  change scan (hit6) (9778237 :: downCost.drop 8) 3 37413743 3751788 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 8) 3 37413743 3751788
    (by decide) (by decide) down6Chunk23 down6Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk26 : scan (hit6) (downCost.drop 7) 2 27829912 13335619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk27 : scan (hit6) (downCost.drop 6) 3 37413743 3751788 = false := by
  change scan (hit6) (9583831 :: downCost.drop 7) 3 37413743 3751788 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 7) 3 37413743 3751788
    (by decide) (by decide) down6Chunk25 down6Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk28 : scan (hit6) (downCost.drop 11) 2 28903163 12262368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk29 : scan (hit6) (downCost.drop 11) 1 17788618 23376913 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk30 : scan (hit6) (downCost.drop 10) 2 28903163 12262368 = false := by
  change scan (hit6) (11114545 :: downCost.drop 11) 2 28903163 12262368 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 11) 2 28903163 12262368
    (by decide) (by decide) down6Chunk28 down6Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk31 : scan (hit6) (downCost.drop 10) 1 18088137 23077394 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk32 : scan (hit6) (downCost.drop 9) 2 28903163 12262368 = false := by
  change scan (hit6) (10815026 :: downCost.drop 10) 2 28903163 12262368 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 10) 2 28903163 12262368
    (by decide) (by decide) down6Chunk30 down6Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk33 : scan (hit6) (downCost.drop 9) 1 18579590 22585941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk34 : scan (hit6) (downCost.drop 8) 2 28903163 12262368 = false := by
  change scan (hit6) (10323573 :: downCost.drop 9) 2 28903163 12262368 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 9) 2 28903163 12262368
    (by decide) (by decide) down6Chunk32 down6Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk35 : scan (hit6) (downCost.drop 8) 1 19124926 22040605 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk36 : scan (hit6) (downCost.drop 7) 2 28903163 12262368 = false := by
  change scan (hit6) (9778237 :: downCost.drop 8) 2 28903163 12262368 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 8) 2 28903163 12262368
    (by decide) (by decide) down6Chunk34 down6Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk37 : scan (hit6) (downCost.drop 7) 1 19319332 21846199 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk38 : scan (hit6) (downCost.drop 6) 2 28903163 12262368 = false := by
  change scan (hit6) (9583831 :: downCost.drop 7) 2 28903163 12262368 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 7) 2 28903163 12262368
    (by decide) (by decide) down6Chunk36 down6Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk39 : scan (hit6) (downCost.drop 5) 3 37413743 3751788 = false := by
  change scan (hit6) (8510580 :: downCost.drop 6) 3 37413743 3751788 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 6) 3 37413743 3751788
    (by decide) (by decide) down6Chunk27 down6Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk40 : scan (hit6) (downCost.drop 11) 2 29139099 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk41 : scan (hit6) (downCost.drop 11) 1 18024554 23140977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk42 : scan (hit6) (downCost.drop 10) 2 29139099 12026432 = false := by
  change scan (hit6) (11114545 :: downCost.drop 11) 2 29139099 12026432 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 11) 2 29139099 12026432
    (by decide) (by decide) down6Chunk40 down6Chunk41

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk43 : scan (hit6) (downCost.drop 10) 1 18324073 22841458 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk44 : scan (hit6) (downCost.drop 9) 2 29139099 12026432 = false := by
  change scan (hit6) (10815026 :: downCost.drop 10) 2 29139099 12026432 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 10) 2 29139099 12026432
    (by decide) (by decide) down6Chunk42 down6Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk45 : scan (hit6) (downCost.drop 9) 1 18815526 22350005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk46 : scan (hit6) (downCost.drop 8) 2 29139099 12026432 = false := by
  change scan (hit6) (10323573 :: downCost.drop 9) 2 29139099 12026432 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 9) 2 29139099 12026432
    (by decide) (by decide) down6Chunk44 down6Chunk45

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk47 : scan (hit6) (downCost.drop 8) 1 19360862 21804669 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk48 : scan (hit6) (downCost.drop 7) 2 29139099 12026432 = false := by
  change scan (hit6) (9778237 :: downCost.drop 8) 2 29139099 12026432 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 8) 2 29139099 12026432
    (by decide) (by decide) down6Chunk46 down6Chunk47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk49 : scan (hit6) (downCost.drop 7) 1 19555268 21610263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk50 : scan (hit6) (downCost.drop 6) 2 29139099 12026432 = false := by
  change scan (hit6) (9583831 :: downCost.drop 7) 2 29139099 12026432 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 7) 2 29139099 12026432
    (by decide) (by decide) down6Chunk48 down6Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk51 : scan (hit6) (downCost.drop 6) 1 20628519 20537012 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk52 : scan (hit6) (downCost.drop 5) 2 29139099 12026432 = false := by
  change scan (hit6) (8510580 :: downCost.drop 6) 2 29139099 12026432 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 6) 2 29139099 12026432
    (by decide) (by decide) down6Chunk50 down6Chunk51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk53 : scan (hit6) (downCost.drop 4) 3 37413743 3751788 = false := by
  change scan (hit6) (8274644 :: downCost.drop 5) 3 37413743 3751788 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 5) 3 37413743 3751788
    (by decide) (by decide) down6Chunk39 down6Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk54 : scan (hit6) (downCost.drop 11) 2 29633476 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk55 : scan (hit6) (downCost.drop 11) 1 18518931 22646600 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk56 : scan (hit6) (downCost.drop 10) 2 29633476 11532055 = false := by
  change scan (hit6) (11114545 :: downCost.drop 11) 2 29633476 11532055 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 11) 2 29633476 11532055
    (by decide) (by decide) down6Chunk54 down6Chunk55

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk57 : scan (hit6) (downCost.drop 10) 1 18818450 22347081 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk58 : scan (hit6) (downCost.drop 9) 2 29633476 11532055 = false := by
  change scan (hit6) (10815026 :: downCost.drop 10) 2 29633476 11532055 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 10) 2 29633476 11532055
    (by decide) (by decide) down6Chunk56 down6Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk59 : scan (hit6) (downCost.drop 9) 1 19309903 21855628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk60 : scan (hit6) (downCost.drop 8) 2 29633476 11532055 = false := by
  change scan (hit6) (10323573 :: downCost.drop 9) 2 29633476 11532055 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 9) 2 29633476 11532055
    (by decide) (by decide) down6Chunk58 down6Chunk59

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk61 : scan (hit6) (downCost.drop 8) 1 19855239 21310292 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk62 : scan (hit6) (downCost.drop 7) 2 29633476 11532055 = false := by
  change scan (hit6) (9778237 :: downCost.drop 8) 2 29633476 11532055 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 8) 2 29633476 11532055
    (by decide) (by decide) down6Chunk60 down6Chunk61

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk63 : scan (hit6) (downCost.drop 7) 1 20049645 21115886 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk64 : scan (hit6) (downCost.drop 6) 2 29633476 11532055 = false := by
  change scan (hit6) (9583831 :: downCost.drop 7) 2 29633476 11532055 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 7) 2 29633476 11532055
    (by decide) (by decide) down6Chunk62 down6Chunk63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk65 : scan (hit6) (downCost.drop 6) 1 21122896 20042635 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk66 : scan (hit6) (downCost.drop 5) 2 29633476 11532055 = false := by
  change scan (hit6) (8510580 :: downCost.drop 6) 2 29633476 11532055 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 6) 2 29633476 11532055
    (by decide) (by decide) down6Chunk64 down6Chunk65

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk67 : scan (hit6) (downCost.drop 5) 1 21358832 19806699 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk68 : scan (hit6) (downCost.drop 4) 2 29633476 11532055 = false := by
  change scan (hit6) (8274644 :: downCost.drop 5) 2 29633476 11532055 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 5) 2 29633476 11532055
    (by decide) (by decide) down6Chunk66 down6Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk69 : scan (hit6) (downCost.drop 3) 3 37413743 3751788 = false := by
  change scan (hit6) (7780267 :: downCost.drop 4) 3 37413743 3751788 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 4) 3 37413743 3751788
    (by decide) (by decide) down6Chunk53 down6Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk70 : scan (hit6) (downCost.drop 11) 2 29892229 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk71 : scan (hit6) (downCost.drop 11) 1 18777684 22387847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk72 : scan (hit6) (downCost.drop 10) 2 29892229 11273302 = false := by
  change scan (hit6) (11114545 :: downCost.drop 11) 2 29892229 11273302 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 11) 2 29892229 11273302
    (by decide) (by decide) down6Chunk70 down6Chunk71

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk73 : scan (hit6) (downCost.drop 10) 1 19077203 22088328 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk74 : scan (hit6) (downCost.drop 9) 2 29892229 11273302 = false := by
  change scan (hit6) (10815026 :: downCost.drop 10) 2 29892229 11273302 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 10) 2 29892229 11273302
    (by decide) (by decide) down6Chunk72 down6Chunk73

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk75 : scan (hit6) (downCost.drop 9) 1 19568656 21596875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk76 : scan (hit6) (downCost.drop 8) 2 29892229 11273302 = false := by
  change scan (hit6) (10323573 :: downCost.drop 9) 2 29892229 11273302 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 9) 2 29892229 11273302
    (by decide) (by decide) down6Chunk74 down6Chunk75

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk77 : scan (hit6) (downCost.drop 8) 1 20113992 21051539 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk78 : scan (hit6) (downCost.drop 7) 2 29892229 11273302 = false := by
  change scan (hit6) (9778237 :: downCost.drop 8) 2 29892229 11273302 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 8) 2 29892229 11273302
    (by decide) (by decide) down6Chunk76 down6Chunk77

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk79 : scan (hit6) (downCost.drop 7) 1 20308398 20857133 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk80 : scan (hit6) (downCost.drop 6) 2 29892229 11273302 = false := by
  change scan (hit6) (9583831 :: downCost.drop 7) 2 29892229 11273302 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 7) 2 29892229 11273302
    (by decide) (by decide) down6Chunk78 down6Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk81 : scan (hit6) (downCost.drop 6) 1 21381649 19783882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk82 : scan (hit6) (downCost.drop 5) 2 29892229 11273302 = false := by
  change scan (hit6) (8510580 :: downCost.drop 6) 2 29892229 11273302 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 6) 2 29892229 11273302
    (by decide) (by decide) down6Chunk80 down6Chunk81

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk83 : scan (hit6) (downCost.drop 5) 1 21617585 19547946 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk84 : scan (hit6) (downCost.drop 4) 2 29892229 11273302 = false := by
  change scan (hit6) (8274644 :: downCost.drop 5) 2 29892229 11273302 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 5) 2 29892229 11273302
    (by decide) (by decide) down6Chunk82 down6Chunk83

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk85 : scan (hit6) (downCost.drop 4) 1 22111962 19053569 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk86 : scan (hit6) (downCost.drop 3) 2 29892229 11273302 = false := by
  change scan (hit6) (7780267 :: downCost.drop 4) 2 29892229 11273302 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 4) 2 29892229 11273302
    (by decide) (by decide) down6Chunk84 down6Chunk85

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk87 : scan (hit6) (downCost.drop 2) 3 37413743 3751788 = false := by
  change scan (hit6) (7521514 :: downCost.drop 3) 3 37413743 3751788 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 3) 3 37413743 3751788
    (by decide) (by decide) down6Chunk69 down6Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk88 : scan (hit6) (downCost.drop 11) 2 31616730 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk89 : scan (hit6) (downCost.drop 11) 1 20502185 20663346 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk90 : scan (hit6) (downCost.drop 10) 2 31616730 9548801 = false := by
  change scan (hit6) (11114545 :: downCost.drop 11) 2 31616730 9548801 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 11) 2 31616730 9548801
    (by decide) (by decide) down6Chunk88 down6Chunk89

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk91 : scan (hit6) (downCost.drop 10) 1 20801704 20363827 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk92 : scan (hit6) (downCost.drop 9) 2 31616730 9548801 = false := by
  change scan (hit6) (10815026 :: downCost.drop 10) 2 31616730 9548801 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 10) 2 31616730 9548801
    (by decide) (by decide) down6Chunk90 down6Chunk91

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk93 : scan (hit6) (downCost.drop 9) 1 21293157 19872374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk94 : scan (hit6) (downCost.drop 8) 2 31616730 9548801 = false := by
  change scan (hit6) (10323573 :: downCost.drop 9) 2 31616730 9548801 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 9) 2 31616730 9548801
    (by decide) (by decide) down6Chunk92 down6Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk95 : scan (hit6) (downCost.drop 8) 1 21838493 19327038 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk96 : scan (hit6) (downCost.drop 7) 2 31616730 9548801 = false := by
  change scan (hit6) (9778237 :: downCost.drop 8) 2 31616730 9548801 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 8) 2 31616730 9548801
    (by decide) (by decide) down6Chunk94 down6Chunk95

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk97 : scan (hit6) (downCost.drop 7) 1 22032899 19132632 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk98 : scan (hit6) (downCost.drop 6) 2 31616730 9548801 = false := by
  change scan (hit6) (9583831 :: downCost.drop 7) 2 31616730 9548801 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 7) 2 31616730 9548801
    (by decide) (by decide) down6Chunk96 down6Chunk97

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk99 : scan (hit6) (downCost.drop 6) 1 23106150 18059381 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk100 : scan (hit6) (downCost.drop 5) 2 31616730 9548801 = false := by
  change scan (hit6) (8510580 :: downCost.drop 6) 2 31616730 9548801 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 6) 2 31616730 9548801
    (by decide) (by decide) down6Chunk98 down6Chunk99

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk101 : scan (hit6) (downCost.drop 5) 1 23342086 17823445 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk102 : scan (hit6) (downCost.drop 4) 2 31616730 9548801 = false := by
  change scan (hit6) (8274644 :: downCost.drop 5) 2 31616730 9548801 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 5) 2 31616730 9548801
    (by decide) (by decide) down6Chunk100 down6Chunk101

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk103 : scan (hit6) (downCost.drop 4) 1 23836463 17329068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk104 : scan (hit6) (downCost.drop 3) 2 31616730 9548801 = false := by
  change scan (hit6) (7780267 :: downCost.drop 4) 2 31616730 9548801 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 4) 2 31616730 9548801
    (by decide) (by decide) down6Chunk102 down6Chunk103

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk105 : scan (hit6) (downCost.drop 3) 1 24095216 17070315 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk106 : scan (hit6) (downCost.drop 2) 2 31616730 9548801 = false := by
  change scan (hit6) (7521514 :: downCost.drop 3) 2 31616730 9548801 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 3) 2 31616730 9548801
    (by decide) (by decide) down6Chunk104 down6Chunk105

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk107 : scan (hit6) (downCost.drop 1) 3 37413743 3751788 = false := by
  change scan (hit6) (5797013 :: downCost.drop 2) 3 37413743 3751788 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 2) 3 37413743 3751788
    (by decide) (by decide) down6Chunk87 down6Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6 : scan (hit6) (downCost.drop 0) 4 41165531 0 = false := by
  change scan (hit6) (3751788 :: downCost.drop 1) 4 41165531 0 = false
  exact scan_reassemble (hit6) 3751788 (downCost.drop 1) 4 41165531 0
    (by decide) (by decide) down6Chunk20 down6Chunk107

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row6 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=6) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 140582102 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 140582102 80301222 4 6 24850582 39135691 downCost upCost queries hit6 downOrder upOrder qBound
  · exact floor ([3751788,5797013,7521514,7780267] : List ℕ).toFinset downCost.toFinset 4 7780267 24850582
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=6 := by omega
  exact row6 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H4 := SparseExchangePoints.answer
