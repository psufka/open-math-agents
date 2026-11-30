import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 150498828+70384496 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 30225740 then (if q < 28030288 then (if q < 27114016 then (if q < 26697010 then (if q < 26478519 then (if q < 26461770 then (q == 26457907) else (q == 26461770)) else (if q < 26528710 then (q == 26478519) else (if q < 26636750 then (q == 26528710) else (q == 26636750)))) else (if q < 26895525 then (if q < 26788436 then (q == 26697010) else (if q < 26804099 then (q == 26788436) else (q == 26804099))) else (if q < 26939747 then (q == 26895525) else (if q < 26955785 then (q == 26939747) else (q == 26955785))))) else (if q < 27444545 then (if q < 27184819 then (if q < 27130765 then (q == 27114016) else (if q < 27134628 then (q == 27130765) else (q == 27134628))) else (if q < 27222493 then (q == 27184819) else (if q < 27374179 then (q == 27222493) else (q == 27374179)))) else (if q < 27687282 then (if q < 27551634 then (q == 27444545) else (if q < 27553022 then (q == 27551634) else (q == 27553022))) else (if q < 27905824 then (q == 27687282) else (if q < 27970028 then (q == 27905824) else (q == 27970028)))))) else (if q < 28996365 then (if q < 28579359 then (if q < 28519099 then (if q < 28236353 then (q == 28030288) else (q == 28236353)) else (if q < 28561933 then (q == 28519099) else (if q < 28578682 then (q == 28561933) else (q == 28578682)))) else (if q < 28822096 then (if q < 28653359 then (q == 28579359) else (if q < 28713619 then (q == 28653359) else (q == 28713619))) else (if q < 28861428 then (q == 28822096) else (if q < 28892462 then (q == 28861428) else (q == 28892462))))) else (if q < 29326894 then (if q < 29191957 then (if q < 29013114 then (q == 28996365) else (if q < 29175208 then (q == 29013114) else (q == 29175208))) else (if q < 29309468 then (q == 29191957) else (if q < 29326217 then (q == 29309468) else (q == 29326217)))) else (if q < 29569631 then (if q < 29417945 then (q == 29326894) else (if q < 29478205 then (q == 29417945) else (q == 29478205))) else (if q < 29608963 then (q == 29569631) else (if q < 29669223 then (q == 29608963) else (q == 29669223))))))) else (if q < 33174469 then (if q < 31366797 then (if q < 30774811 then (if q < 30461031 then (if q < 30444282 then (q == 30225740) else (q == 30444282)) else (if q < 30619262 then (q == 30461031) else (if q < 30770948 then (q == 30619262) else (q == 30770948)))) else (if q < 31117140 then (if q < 30949791 then (q == 30774811) else (if q < 31056880 then (q == 30949791) else (q == 31056880))) else (if q < 31191817 then (q == 31117140) else (if q < 31208566 then (q == 31191817) else (q == 31208566))))) else (if q < 32501611 then (if q < 31864675 then (if q < 31427057 then (q == 31366797) else (if q < 31535534 then (q == 31427057) else (q == 31535534))) else (if q < 32218865 then (q == 31864675) else (if q < 32283069 then (q == 32218865) else (q == 32283069)))) else (if q < 32874974 then (if q < 32814714 then (q == 32501611) else (if q < 32832140 then (q == 32814714) else (q == 32832140))) else (if q < 32966400 then (q == 32874974) else (if q < 33157720 then (q == 32966400) else (q == 33157720)))))) else (if q < 35369921 then (if q < 33905255 then (if q < 33488249 then (if q < 33249146 then (q == 33174469) else (if q < 33309406 then (q == 33249146) else (q == 33309406))) else (if q < 33622509 then (q == 33488249) else (if q < 33730986 then (q == 33622509) else (q == 33730986)))) else (if q < 34757323 then (if q < 33922004 then (q == 33905255) else (if q < 34697063 then (q == 33922004) else (q == 34697063))) else (if q < 34932303 then (q == 34757323) else (if q < 35353172 then (q == 34932303) else (q == 35353172))))) else (if q < 37470761 then (if q < 36814652 then (if q < 35504858 then (q == 35369921) else (if q < 35679838 then (q == 35504858) else (q == 35679838))) else (if q < 37127755 then (q == 36814652) else (if q < 37410501 then (q == 37127755) else (q == 37410501)))) else (if q < 39010104 then (if q < 37562187 then (q == 37470761) else (if q < 38218296 then (q == 37562187) else (q == 38218296))) else (if q < 39666213 then (q == 39010104) else (if q < 41723542 then (q == 39666213) else (q == 41723542))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 150498828 26369055 hit5) (upCost.drop 0) 5 44015441 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 18) 3 41723542 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 18) 2 28136660 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 17) 3 41723542 0 = false := by
  change scan (hit5) (13586882 :: downCost.drop 18) 3 41723542 0 = false
  exact scan_reassemble (hit5) 13586882 (downCost.drop 18) 3 41723542 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 17) 2 28213863 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 16) 3 41723542 0 = false := by
  change scan (hit5) (13509679 :: downCost.drop 17) 3 41723542 0 = false
  exact scan_reassemble (hit5) 13509679 (downCost.drop 17) 3 41723542 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 16) 2 28255857 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 15) 3 41723542 0 = false := by
  change scan (hit5) (13467685 :: downCost.drop 16) 3 41723542 0 = false
  exact scan_reassemble (hit5) 13467685 (downCost.drop 16) 3 41723542 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 15) 2 28347062 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 14) 3 41723542 0 = false := by
  change scan (hit5) (13376480 :: downCost.drop 15) 3 41723542 0 = false
  exact scan_reassemble (hit5) 13376480 (downCost.drop 15) 3 41723542 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 14) 2 28751634 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 13) 3 41723542 0 = false := by
  change scan (hit5) (12971908 :: downCost.drop 14) 3 41723542 0 = false
  exact scan_reassemble (hit5) 12971908 (downCost.drop 14) 3 41723542 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 13) 2 28894781 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 12) 3 41723542 0 = false := by
  change scan (hit5) (12828761 :: downCost.drop 13) 3 41723542 0 = false
  exact scan_reassemble (hit5) 12828761 (downCost.drop 13) 3 41723542 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 12) 2 29135512 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 11) 3 41723542 0 = false := by
  change scan (hit5) (12588030 :: downCost.drop 12) 3 41723542 0 = false
  exact scan_reassemble (hit5) 12588030 (downCost.drop 12) 3 41723542 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 11) 2 29223119 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 10) 3 41723542 0 = false := by
  change scan (hit5) (12500423 :: downCost.drop 11) 3 41723542 0 = false
  exact scan_reassemble (hit5) 12500423 (downCost.drop 11) 3 41723542 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 10) 2 29721383 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 9) 3 41723542 0 = false := by
  change scan (hit5) (12002159 :: downCost.drop 10) 3 41723542 0 = false
  exact scan_reassemble (hit5) 12002159 (downCost.drop 10) 3 41723542 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 9) 2 29833888 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 8) 3 41723542 0 = false := by
  change scan (hit5) (11889654 :: downCost.drop 9) 3 41723542 0 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 9) 3 41723542 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 8) 2 30199253 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 7) 3 41723542 0 = false := by
  change scan (hit5) (11524289 :: downCost.drop 8) 3 41723542 0 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 8) 3 41723542 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 7) 2 30608997 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 6) 3 41723542 0 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 3 41723542 0 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 3 41723542 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 7) 2 30908516 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 7) 1 19793971 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 6) 2 30908516 10815026 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 2 30908516 10815026 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 2 30908516 10815026
    (by decide) (by decide) down5Chunk25 down5Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 5) 3 41723542 0 = false := by
  change scan (hit5) (10815026 :: downCost.drop 6) 3 41723542 0 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 6) 3 41723542 0
    (by decide) (by decide) down5Chunk24 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 7) 2 31399969 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 7) 1 20285424 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 6) 2 31399969 10323573 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 2 31399969 10323573 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 2 31399969 10323573
    (by decide) (by decide) down5Chunk29 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 6) 1 20584943 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 5) 2 31399969 10323573 = false := by
  change scan (hit5) (10815026 :: downCost.drop 6) 2 31399969 10323573 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 6) 2 31399969 10323573
    (by decide) (by decide) down5Chunk31 down5Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 4) 3 41723542 0 = false := by
  change scan (hit5) (10323573 :: downCost.drop 5) 3 41723542 0 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 5) 3 41723542 0
    (by decide) (by decide) down5Chunk28 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 7) 2 31945305 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 7) 1 20830760 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 6) 2 31945305 9778237 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 2 31945305 9778237 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 2 31945305 9778237
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 6) 1 21130279 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 5) 2 31945305 9778237 = false := by
  change scan (hit5) (10815026 :: downCost.drop 6) 2 31945305 9778237 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 6) 2 31945305 9778237
    (by decide) (by decide) down5Chunk37 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 5) 1 21621732 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 4) 2 31945305 9778237 = false := by
  change scan (hit5) (10323573 :: downCost.drop 5) 2 31945305 9778237 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 5) 2 31945305 9778237
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 3) 3 41723542 0 = false := by
  change scan (hit5) (9778237 :: downCost.drop 4) 3 41723542 0 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 4) 3 41723542 0
    (by decide) (by decide) down5Chunk34 down5Chunk41

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 7) 2 32139711 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 7) 1 21025166 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 6) 2 32139711 9583831 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 2 32139711 9583831 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 2 32139711 9583831
    (by decide) (by decide) down5Chunk43 down5Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 6) 1 21324685 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 5) 2 32139711 9583831 = false := by
  change scan (hit5) (10815026 :: downCost.drop 6) 2 32139711 9583831 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 6) 2 32139711 9583831
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 5) 1 21816138 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 4) 2 32139711 9583831 = false := by
  change scan (hit5) (10323573 :: downCost.drop 5) 2 32139711 9583831 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 5) 2 32139711 9583831
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 4) 1 22361474 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 3) 2 32139711 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 4) 2 32139711 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 4) 2 32139711 9583831
    (by decide) (by decide) down5Chunk49 down5Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 2) 3 41723542 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 3) 3 41723542 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 3) 3 41723542 0
    (by decide) (by decide) down5Chunk42 down5Chunk51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 7) 2 33212962 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 7) 1 22098417 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 6) 2 33212962 8510580 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 2 33212962 8510580 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 2 33212962 8510580
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 6) 1 22397936 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 5) 2 33212962 8510580 = false := by
  change scan (hit5) (10815026 :: downCost.drop 6) 2 33212962 8510580 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 6) 2 33212962 8510580
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 5) 1 22889389 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 4) 2 33212962 8510580 = false := by
  change scan (hit5) (10323573 :: downCost.drop 5) 2 33212962 8510580 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 5) 2 33212962 8510580
    (by decide) (by decide) down5Chunk57 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 4) 1 23434725 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 3) 2 33212962 8510580 = false := by
  change scan (hit5) (9778237 :: downCost.drop 4) 2 33212962 8510580 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 4) 2 33212962 8510580
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 3) 1 23629131 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 2) 2 33212962 8510580 = false := by
  change scan (hit5) (9583831 :: downCost.drop 3) 2 33212962 8510580 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 3) 2 33212962 8510580
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 1) 3 41723542 0 = false := by
  change scan (hit5) (8510580 :: downCost.drop 2) 3 41723542 0 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 2) 3 41723542 0
    (by decide) (by decide) down5Chunk52 down5Chunk63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 7) 2 33448898 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 7) 1 22334353 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 6) 2 33448898 8274644 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 2 33448898 8274644 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 2 33448898 8274644
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 6) 1 22633872 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 5) 2 33448898 8274644 = false := by
  change scan (hit5) (10815026 :: downCost.drop 6) 2 33448898 8274644 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 6) 2 33448898 8274644
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 5) 1 23125325 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 4) 2 33448898 8274644 = false := by
  change scan (hit5) (10323573 :: downCost.drop 5) 2 33448898 8274644 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 5) 2 33448898 8274644
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 4) 1 23670661 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 3) 2 33448898 8274644 = false := by
  change scan (hit5) (9778237 :: downCost.drop 4) 2 33448898 8274644 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 4) 2 33448898 8274644
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 3) 1 23865067 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 2) 2 33448898 8274644 = false := by
  change scan (hit5) (9583831 :: downCost.drop 3) 2 33448898 8274644 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 3) 2 33448898 8274644
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 2) 1 24938318 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 1) 2 33448898 8274644 = false := by
  change scan (hit5) (8510580 :: downCost.drop 2) 2 33448898 8274644 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 2) 2 33448898 8274644
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 41723542 0 = false := by
  change scan (hit5) (8274644 :: downCost.drop 1) 3 41723542 0 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 1) 3 41723542 0
    (by decide) (by decide) down5Chunk64 down5Chunk77

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 150498828 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 150498828 70384496 3 5 26369055 28660954 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := SparseExchangePoints.answer
