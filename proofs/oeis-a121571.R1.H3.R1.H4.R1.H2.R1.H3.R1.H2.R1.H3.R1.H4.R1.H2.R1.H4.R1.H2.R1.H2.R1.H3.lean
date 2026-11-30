import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 143574455+77308869 := by decide +kernel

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
private def hit6 (q : ℕ) : Bool := (if q < 28176188 then (if q < 26118859 then (if q < 25620981 then (if q < 25311064 then (if q < 25028995 then (q == 24968735) else (if q < 25203975 then (q == 25028995) else (q == 25203975))) else (if q < 25446001 then (q == 25311064) else (if q < 25462750 then (q == 25446001) else (q == 25462750)))) else (if q < 25691784 then (if q < 25624844 then (q == 25620981) else (if q < 25641593 then (q == 25624844) else (q == 25641593))) else (if q < 25951510 then (if q < 25776530 then (q == 25691784) else (q == 25776530)) else (if q < 26058599 then (q == 25951510) else (q == 26058599))))) else (if q < 27682173 then (if q < 27086324 then (if q < 26537253 then (q == 26118859) else (if q < 27068898 then (q == 26537253) else (q == 27068898))) else (if q < 27399427 then (if q < 27220584 then (q == 27086324) else (q == 27220584)) else (if q < 27503330 then (q == 27399427) else (q == 27503330)))) else (if q < 27833859 then (if q < 27742433 then (q == 27682173) else (if q < 27816433 then (q == 27742433) else (q == 27816433))) else (if q < 27985170 then (if q < 27876693 then (q == 27833859) else (q == 27876693)) else (if q < 28159439 then (q == 27985170) else (q == 28159439)))))) else (if q < 31664685 then (if q < 29698782 then (if q < 28951247 then (if q < 28489968 then (q == 28176188) else (if q < 28732705 then (q == 28489968) else (q == 28732705))) else (if q < 29607356 then (if q < 29281776 then (q == 28951247) else (q == 29281776)) else (if q < 29624105 then (q == 29607356) else (q == 29624105)))) else (if q < 29937885 then (if q < 29759042 then (q == 29698782) else (if q < 29934022 then (q == 29759042) else (q == 29934022))) else (if q < 30371640 then (if q < 30354891 then (q == 29937885) else (q == 30354891)) else (if q < 31381939 then (q == 30371640) else (q == 31381939))))) else (if q < 33860137 then (if q < 32129474 then (if q < 31816371 then (q == 31664685) else (if q < 31995214 then (q == 31816371) else (q == 31995214))) else (if q < 32472480 then (if q < 32412220 then (q == 32129474) else (q == 32412220)) else (if q < 33264288 then (q == 32472480) else (q == 33264288)))) else (if q < 34667932 then (if q < 33920397 then (q == 33860137) else (if q < 34011823 then (q == 33920397) else (q == 34011823))) else (if q < 36725261 then (if q < 35977726 then (q == 34667932) else (q == 35977726)) else (if q < 38173178 then (q == 36725261) else (q == 38173178)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up6 : scan (rejectedDemand queries 143574455 24850582 hit6) (upCost.drop 0) 6 52458287 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk0 : scan (hit6) (downCost.drop 2) 4 38173178 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk1 : scan (hit6) (downCost.drop 3) 3 32376165 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk2 : scan (hit6) (downCost.drop 3) 2 24854651 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk3 : scan (hit6) (downCost.drop 2) 3 32376165 5797013 = false := by
  change scan (hit6) (7521514 :: downCost.drop 3) 3 32376165 5797013 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 3) 3 32376165 5797013
    (by decide) (by decide) down6Chunk1 down6Chunk2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk4 : scan (hit6) (downCost.drop 1) 4 38173178 0 = false := by
  change scan (hit6) (5797013 :: downCost.drop 2) 4 38173178 0 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 2) 4 38173178 0
    (by decide) (by decide) down6Chunk0 down6Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk5 : scan (hit6) (downCost.drop 5) 3 34421390 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk6 : scan (hit6) (downCost.drop 5) 2 26146746 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk7 : scan (hit6) (downCost.drop 4) 3 34421390 3751788 = false := by
  change scan (hit6) (8274644 :: downCost.drop 5) 3 34421390 3751788 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 5) 3 34421390 3751788
    (by decide) (by decide) down6Chunk5 down6Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk8 : scan (hit6) (downCost.drop 4) 2 26641123 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk9 : scan (hit6) (downCost.drop 3) 3 34421390 3751788 = false := by
  change scan (hit6) (7780267 :: downCost.drop 4) 3 34421390 3751788 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 4) 3 34421390 3751788
    (by decide) (by decide) down6Chunk7 down6Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk10 : scan (hit6) (downCost.drop 3) 2 26899876 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk11 : scan (hit6) (downCost.drop 2) 3 34421390 3751788 = false := by
  change scan (hit6) (7521514 :: downCost.drop 3) 3 34421390 3751788 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 3) 3 34421390 3751788
    (by decide) (by decide) down6Chunk9 down6Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk12 : scan (hit6) (downCost.drop 11) 2 28624377 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk13 : scan (hit6) (downCost.drop 11) 1 17509832 20663346 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk14 : scan (hit6) (downCost.drop 10) 2 28624377 9548801 = false := by
  change scan (hit6) (11114545 :: downCost.drop 11) 2 28624377 9548801 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 11) 2 28624377 9548801
    (by decide) (by decide) down6Chunk12 down6Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk15 : scan (hit6) (downCost.drop 10) 1 17809351 20363827 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk16 : scan (hit6) (downCost.drop 9) 2 28624377 9548801 = false := by
  change scan (hit6) (10815026 :: downCost.drop 10) 2 28624377 9548801 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 10) 2 28624377 9548801
    (by decide) (by decide) down6Chunk14 down6Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk17 : scan (hit6) (downCost.drop 9) 1 18300804 19872374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk18 : scan (hit6) (downCost.drop 8) 2 28624377 9548801 = false := by
  change scan (hit6) (10323573 :: downCost.drop 9) 2 28624377 9548801 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 9) 2 28624377 9548801
    (by decide) (by decide) down6Chunk16 down6Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk19 : scan (hit6) (downCost.drop 8) 1 18846140 19327038 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk20 : scan (hit6) (downCost.drop 7) 2 28624377 9548801 = false := by
  change scan (hit6) (9778237 :: downCost.drop 8) 2 28624377 9548801 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 8) 2 28624377 9548801
    (by decide) (by decide) down6Chunk18 down6Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk21 : scan (hit6) (downCost.drop 7) 1 19040546 19132632 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk22 : scan (hit6) (downCost.drop 6) 2 28624377 9548801 = false := by
  change scan (hit6) (9583831 :: downCost.drop 7) 2 28624377 9548801 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 7) 2 28624377 9548801
    (by decide) (by decide) down6Chunk20 down6Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk23 : scan (hit6) (downCost.drop 6) 1 20113797 18059381 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk24 : scan (hit6) (downCost.drop 5) 2 28624377 9548801 = false := by
  change scan (hit6) (8510580 :: downCost.drop 6) 2 28624377 9548801 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 6) 2 28624377 9548801
    (by decide) (by decide) down6Chunk22 down6Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk25 : scan (hit6) (downCost.drop 5) 1 20349733 17823445 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk26 : scan (hit6) (downCost.drop 4) 2 28624377 9548801 = false := by
  change scan (hit6) (8274644 :: downCost.drop 5) 2 28624377 9548801 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 5) 2 28624377 9548801
    (by decide) (by decide) down6Chunk24 down6Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk27 : scan (hit6) (downCost.drop 4) 1 20844110 17329068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk28 : scan (hit6) (downCost.drop 3) 2 28624377 9548801 = false := by
  change scan (hit6) (7780267 :: downCost.drop 4) 2 28624377 9548801 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 4) 2 28624377 9548801
    (by decide) (by decide) down6Chunk26 down6Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk29 : scan (hit6) (downCost.drop 3) 1 21102863 17070315 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk30 : scan (hit6) (downCost.drop 2) 2 28624377 9548801 = false := by
  change scan (hit6) (7521514 :: downCost.drop 3) 2 28624377 9548801 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 3) 2 28624377 9548801
    (by decide) (by decide) down6Chunk28 down6Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk31 : scan (hit6) (downCost.drop 1) 3 34421390 3751788 = false := by
  change scan (hit6) (5797013 :: downCost.drop 2) 3 34421390 3751788 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 2) 3 34421390 3751788
    (by decide) (by decide) down6Chunk11 down6Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6 : scan (hit6) (downCost.drop 0) 4 38173178 0 = false := by
  change scan (hit6) (3751788 :: downCost.drop 1) 4 38173178 0 = false
  exact scan_reassemble (hit6) 3751788 (downCost.drop 1) 4 38173178 0
    (by decide) (by decide) down6Chunk4 down6Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row6 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=6) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 143574455 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 143574455 77308869 4 6 24850582 39135691 downCost upCost queries hit6 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=6 := by omega
  exact row6 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := SparseExchangePoints.answer
