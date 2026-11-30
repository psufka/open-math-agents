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



private def downCost : List ℕ := [8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 151653349+69229975 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 30037296 then (if q < 28020687 then (if q < 27424161 then (if q < 26815507 then (if q < 26532761 then (if q < 26398501 then (q == 26397113) else (q == 26398501)) else (if q < 26751303 then (q == 26532761) else (q == 26751303))) else (if q < 27081832 then (if q < 26875767 then (q == 26815507) else (q == 26875767)) else (if q < 27364578 then (q == 27081832) else (if q < 27407412 then (q == 27364578) else (q == 27407412))))) else (if q < 27667575 then (if q < 27498838 then (if q < 27424838 then (q == 27424161) else (q == 27424838)) else (if q < 27559098 then (q == 27498838) else (q == 27559098))) else (if q < 27737941 then (if q < 27706907 then (q == 27667575) else (q == 27706907)) else (if q < 27841844 then (q == 27737941) else (if q < 27858593 then (q == 27841844) else (q == 27858593)))))) else (if q < 28514702 then (if q < 28172373 then (if q < 28154947 then (if q < 28037436 then (q == 28020687) else (q == 28037436)) else (if q < 28171696 then (q == 28154947) else (q == 28171696))) else (if q < 28323684 then (if q < 28263424 then (q == 28172373) else (q == 28263424)) else (if q < 28415110 then (q == 28323684) else (if q < 28454442 then (q == 28415110) else (q == 28454442))))) else (if q < 29616427 then (if q < 29289761 then (if q < 29071219 then (q == 28514702) else (q == 29071219)) else (if q < 29306510 then (q == 29289761) else (if q < 29464741 then (q == 29306510) else (q == 29464741)))) else (if q < 29795270 then (if q < 29620290 then (q == 29616427) else (q == 29620290)) else (if q < 29902359 then (q == 29795270) else (if q < 29962619 then (q == 29902359) else (q == 29962619))))))) else (if q < 32576465 then (if q < 31660193 then (if q < 30381013 then (if q < 30212276 then (if q < 30054045 then (q == 30037296) else (q == 30054045)) else (if q < 30272536 then (q == 30212276) else (q == 30272536))) else (if q < 31064344 then (if q < 30710154 then (q == 30381013) else (q == 30710154)) else (if q < 31128548 then (q == 31064344) else (if q < 31347090 then (q == 31128548) else (q == 31347090))))) else (if q < 32019948 then (if q < 31720453 then (if q < 31677619 then (q == 31660193) else (q == 31677619)) else (if q < 31811879 then (q == 31720453) else (if q < 32003199 then (q == 31811879) else (q == 32003199)))) else (if q < 32154885 then (if q < 32094625 then (q == 32019948) else (q == 32094625)) else (if q < 32333728 then (q == 32154885) else (if q < 32467988 then (q == 32333728) else (q == 32467988)))))) else (if q < 34525317 then (if q < 33602802 then (if q < 32767483 then (if q < 32750734 then (q == 32576465) else (q == 32750734)) else (if q < 33542542 then (q == 32767483) else (q == 33542542))) else (if q < 34198651 then (if q < 33777782 then (q == 33602802) else (q == 33777782)) else (if q < 34215400 then (q == 34198651) else (if q < 34350337 then (q == 34215400) else (q == 34350337))))) else (if q < 36407666 then (if q < 35973234 then (if q < 35660131 then (q == 34525317) else (q == 35660131)) else (if q < 36255980 then (q == 35973234) else (if q < 36316240 then (q == 36255980) else (q == 36316240)))) else (if q < 37855583 then (if q < 37063775 then (q == 36407666) else (q == 37063775)) else (if q < 38511692 then (q == 37855583) else (if q < 40569021 then (q == 38511692) else (q == 40569021))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 151653349 26369055 hit5) (upCost.drop 0) 5 42860920 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 11) 3 40569021 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 11) 2 28068598 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 10) 3 40569021 0 = false := by
  change scan (hit5) (12500423 :: downCost.drop 11) 3 40569021 0 = false
  exact scan_reassemble (hit5) 12500423 (downCost.drop 11) 3 40569021 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 10) 2 28566862 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 9) 3 40569021 0 = false := by
  change scan (hit5) (12002159 :: downCost.drop 10) 3 40569021 0 = false
  exact scan_reassemble (hit5) 12002159 (downCost.drop 10) 3 40569021 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 9) 2 28679367 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 8) 3 40569021 0 = false := by
  change scan (hit5) (11889654 :: downCost.drop 9) 3 40569021 0 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 9) 3 40569021 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 8) 2 29044732 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 7) 3 40569021 0 = false := by
  change scan (hit5) (11524289 :: downCost.drop 8) 3 40569021 0 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 8) 3 40569021 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 7) 2 29454476 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 6) 3 40569021 0 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 3 40569021 0 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 3 40569021 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 7) 2 29753995 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 7) 1 18639450 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 6) 2 29753995 10815026 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 2 29753995 10815026 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 2 29753995 10815026
    (by decide) (by decide) down5Chunk11 down5Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 5) 3 40569021 0 = false := by
  change scan (hit5) (10815026 :: downCost.drop 6) 3 40569021 0 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 6) 3 40569021 0
    (by decide) (by decide) down5Chunk10 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 7) 2 30245448 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 7) 1 19130903 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 6) 2 30245448 10323573 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 2 30245448 10323573 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 2 30245448 10323573
    (by decide) (by decide) down5Chunk15 down5Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 6) 1 19430422 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 5) 2 30245448 10323573 = false := by
  change scan (hit5) (10815026 :: downCost.drop 6) 2 30245448 10323573 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 6) 2 30245448 10323573
    (by decide) (by decide) down5Chunk17 down5Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 4) 3 40569021 0 = false := by
  change scan (hit5) (10323573 :: downCost.drop 5) 3 40569021 0 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 5) 3 40569021 0
    (by decide) (by decide) down5Chunk14 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 7) 2 30790784 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 7) 1 19676239 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 6) 2 30790784 9778237 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 2 30790784 9778237 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 2 30790784 9778237
    (by decide) (by decide) down5Chunk21 down5Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 6) 1 19975758 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 5) 2 30790784 9778237 = false := by
  change scan (hit5) (10815026 :: downCost.drop 6) 2 30790784 9778237 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 6) 2 30790784 9778237
    (by decide) (by decide) down5Chunk23 down5Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 5) 1 20467211 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 4) 2 30790784 9778237 = false := by
  change scan (hit5) (10323573 :: downCost.drop 5) 2 30790784 9778237 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 5) 2 30790784 9778237
    (by decide) (by decide) down5Chunk25 down5Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 3) 3 40569021 0 = false := by
  change scan (hit5) (9778237 :: downCost.drop 4) 3 40569021 0 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 4) 3 40569021 0
    (by decide) (by decide) down5Chunk20 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 7) 2 30985190 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 7) 1 19870645 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 6) 2 30985190 9583831 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 2 30985190 9583831 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 2 30985190 9583831
    (by decide) (by decide) down5Chunk29 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 6) 1 20170164 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 5) 2 30985190 9583831 = false := by
  change scan (hit5) (10815026 :: downCost.drop 6) 2 30985190 9583831 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 6) 2 30985190 9583831
    (by decide) (by decide) down5Chunk31 down5Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 5) 1 20661617 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 4) 2 30985190 9583831 = false := by
  change scan (hit5) (10323573 :: downCost.drop 5) 2 30985190 9583831 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 5) 2 30985190 9583831
    (by decide) (by decide) down5Chunk33 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 4) 1 21206953 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 3) 2 30985190 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 4) 2 30985190 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 4) 2 30985190 9583831
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 2) 3 40569021 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 3) 3 40569021 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 3) 3 40569021 0
    (by decide) (by decide) down5Chunk28 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 7) 2 32058441 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 7) 1 20943896 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 6) 2 32058441 8510580 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 2 32058441 8510580 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 2 32058441 8510580
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 6) 1 21243415 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 5) 2 32058441 8510580 = false := by
  change scan (hit5) (10815026 :: downCost.drop 6) 2 32058441 8510580 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 6) 2 32058441 8510580
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 5) 1 21734868 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 4) 2 32058441 8510580 = false := by
  change scan (hit5) (10323573 :: downCost.drop 5) 2 32058441 8510580 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 5) 2 32058441 8510580
    (by decide) (by decide) down5Chunk43 down5Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 4) 1 22280204 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 3) 2 32058441 8510580 = false := by
  change scan (hit5) (9778237 :: downCost.drop 4) 2 32058441 8510580 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 4) 2 32058441 8510580
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 3) 1 22474610 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 2) 2 32058441 8510580 = false := by
  change scan (hit5) (9583831 :: downCost.drop 3) 2 32058441 8510580 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 3) 2 32058441 8510580
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 1) 3 40569021 0 = false := by
  change scan (hit5) (8510580 :: downCost.drop 2) 3 40569021 0 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 2) 3 40569021 0
    (by decide) (by decide) down5Chunk38 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 7) 2 32294377 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 7) 1 21179832 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 6) 2 32294377 8274644 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 2 32294377 8274644 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 2 32294377 8274644
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 6) 1 21479351 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 5) 2 32294377 8274644 = false := by
  change scan (hit5) (10815026 :: downCost.drop 6) 2 32294377 8274644 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 6) 2 32294377 8274644
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 5) 1 21970804 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 4) 2 32294377 8274644 = false := by
  change scan (hit5) (10323573 :: downCost.drop 5) 2 32294377 8274644 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 5) 2 32294377 8274644
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 4) 1 22516140 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 3) 2 32294377 8274644 = false := by
  change scan (hit5) (9778237 :: downCost.drop 4) 2 32294377 8274644 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 4) 2 32294377 8274644
    (by decide) (by decide) down5Chunk57 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 3) 1 22710546 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 2) 2 32294377 8274644 = false := by
  change scan (hit5) (9583831 :: downCost.drop 3) 2 32294377 8274644 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 3) 2 32294377 8274644
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 2) 1 23783797 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 1) 2 32294377 8274644 = false := by
  change scan (hit5) (8510580 :: downCost.drop 2) 2 32294377 8274644 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 2) 2 32294377 8274644
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 40569021 0 = false := by
  change scan (hit5) (8274644 :: downCost.drop 1) 3 40569021 0 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 1) 3 40569021 0
    (by decide) (by decide) down5Chunk50 down5Chunk63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 151653349 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 151653349 69229975 3 5 26369055 28660954 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([8274644,8510580,9583831] : List ℕ).toFinset downCost.toFinset 3 9583831 26369055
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1.H3 := SparseExchangePoints.answer
