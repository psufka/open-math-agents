import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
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



private def downCost : List ℕ := [11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 151235839+69647485 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 39063943 then (if q < 37006614 then (if q < 36259079 then (if q < 35885716 then (if q < 35650425 then (if q < 35602970 then (q == 35586221) else (q == 35602970)) else (if q < 35667174 then (q == 35650425) else (q == 35667174))) else (if q < 36198819 then (if q < 35916750 then (q == 35885716) else (q == 35916750)) else (if q < 36199496 then (q == 36198819) else (if q < 36216245 then (q == 36199496) else (q == 36216245))))) else (if q < 36541825 then (if q < 36350505 then (if q < 36333756 then (q == 36259079) else (q == 36333756)) else (if q < 36442233 then (q == 36350505) else (if q < 36502493 then (q == 36442233) else (q == 36502493)))) else (if q < 36677473 then (if q < 36633251 then (q == 36541825) else (q == 36633251)) else (if q < 36693511 then (q == 36677473) else (if q < 36872354 then (q == 36693511) else (q == 36872354)))))) else (if q < 38299659 then (if q < 37425008 then (if q < 37115091 then (if q < 37098342 then (q == 37006614) else (q == 37098342)) else (if q < 37250028 then (q == 37115091) else (if q < 37289360 then (q == 37250028) else (q == 37289360)))) else (if q < 37974079 then (if q < 37643550 then (q == 37425008) else (q == 37643550)) else (if q < 38081168 then (q == 37974079) else (if q < 38141428 then (q == 38081168) else (q == 38141428))))) else (if q < 38630188 then (if q < 38391085 then (if q < 38316408 then (q == 38299659) else (q == 38316408)) else (if q < 38451345 then (q == 38391085) else (if q < 38559822 then (q == 38451345) else (q == 38559822)))) else (if q < 38872925 then (if q < 38737277 then (q == 38630188) else (q == 38737277)) else (if q < 38888963 then (q == 38872925) else (if q < 39047194 then (q == 38888963) else (q == 39047194))))))) else (if q < 41956591 then (if q < 40511860 then (if q < 39899262 then (if q < 39215931 then (if q < 39155671 then (q == 39063943) else (q == 39155671)) else (if q < 39307357 then (q == 39215931) else (if q < 39839002 then (q == 39307357) else (q == 39839002)))) else (if q < 40182008 then (if q < 39963466 then (q == 39899262) else (q == 39963466)) else (if q < 40198757 then (q == 40182008) else (if q < 40495111 then (q == 40198757) else (q == 40495111))))) else (if q < 40854866 then (if q < 40646797 then (if q < 40512537 then (q == 40511860) else (q == 40512537)) else (if q < 40755274 then (q == 40646797) else (if q < 40794606 then (q == 40755274) else (q == 40794606)))) else (if q < 40946292 then (if q < 40929543 then (q == 40854866) else (q == 40929543)) else (if q < 41411383 then (q == 40946292) else (if q < 41602401 then (q == 41411383) else (q == 41602401)))))) else (if q < 44434789 then (if q < 42704126 then (if q < 42394209 then (if q < 42377460 then (q == 41956591) else (q == 42377460)) else (if q < 42552440 then (q == 42394209) else (if q < 42612700 then (q == 42552440) else (q == 42612700)))) else (if q < 43360235 then (if q < 43050318 then (q == 42704126) else (q == 43050318)) else (if q < 43468712 then (q == 43360235) else (if q < 44152043 then (q == 43468712) else (q == 44152043))))) else (if q < 45242584 then (if q < 44808152 then (if q < 44495049 then (q == 44434789) else (q == 44495049)) else (if q < 45090898 then (q == 44808152) else (if q < 45107647 then (q == 45090898) else (q == 45107647)))) else (if q < 46865481 then (if q < 46690501 then (q == 45242584) else (q == 46690501)) else (if q < 48747830 then (q == 46865481) else (if q < 49403939 then (q == 48747830) else (q == 49403939))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 151235839 35416102 hit4) (upCost.drop 0) 4 34231383 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 19) 3 49403939 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 19) 2 35432058 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 18) 3 49403939 0 = false := by
  change scan (hit4) (13971881 :: downCost.drop 19) 3 49403939 0 = false
  exact scan_reassemble (hit4) 13971881 (downCost.drop 19) 3 49403939 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 18) 2 35453977 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 17) 3 49403939 0 = false := by
  change scan (hit4) (13949962 :: downCost.drop 18) 3 49403939 0 = false
  exact scan_reassemble (hit4) 13949962 (downCost.drop 18) 3 49403939 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 17) 2 35466421 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 16) 3 49403939 0 = false := by
  change scan (hit4) (13937518 :: downCost.drop 17) 3 49403939 0 = false
  exact scan_reassemble (hit4) 13937518 (downCost.drop 17) 3 49403939 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 16) 2 35510387 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 15) 3 49403939 0 = false := by
  change scan (hit4) (13893552 :: downCost.drop 16) 3 49403939 0 = false
  exact scan_reassemble (hit4) 13893552 (downCost.drop 16) 3 49403939 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 15) 2 35545838 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 14) 3 49403939 0 = false := by
  change scan (hit4) (13858101 :: downCost.drop 15) 3 49403939 0 = false
  exact scan_reassemble (hit4) 13858101 (downCost.drop 15) 3 49403939 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 14) 2 35609521 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 13) 3 49403939 0 = false := by
  change scan (hit4) (13794418 :: downCost.drop 14) 3 49403939 0 = false
  exact scan_reassemble (hit4) 13794418 (downCost.drop 14) 3 49403939 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 13) 2 35716967 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 12) 3 49403939 0 = false := by
  change scan (hit4) (13686972 :: downCost.drop 13) 3 49403939 0 = false
  exact scan_reassemble (hit4) 13686972 (downCost.drop 13) 3 49403939 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 12) 2 35781680 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 11) 3 49403939 0 = false := by
  change scan (hit4) (13622259 :: downCost.drop 12) 3 49403939 0 = false
  exact scan_reassemble (hit4) 13622259 (downCost.drop 12) 3 49403939 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 11) 2 35817057 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 10) 3 49403939 0 = false := by
  change scan (hit4) (13586882 :: downCost.drop 11) 3 49403939 0 = false
  exact scan_reassemble (hit4) 13586882 (downCost.drop 11) 3 49403939 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 10) 2 35894260 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 9) 3 49403939 0 = false := by
  change scan (hit4) (13509679 :: downCost.drop 10) 3 49403939 0 = false
  exact scan_reassemble (hit4) 13509679 (downCost.drop 10) 3 49403939 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 9) 2 35936254 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 8) 3 49403939 0 = false := by
  change scan (hit4) (13467685 :: downCost.drop 9) 3 49403939 0 = false
  exact scan_reassemble (hit4) 13467685 (downCost.drop 9) 3 49403939 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 8) 2 36027459 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 7) 3 49403939 0 = false := by
  change scan (hit4) (13376480 :: downCost.drop 8) 3 49403939 0 = false
  exact scan_reassemble (hit4) 13376480 (downCost.drop 8) 3 49403939 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 7) 2 36432031 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 6) 3 49403939 0 = false := by
  change scan (hit4) (12971908 :: downCost.drop 7) 3 49403939 0 = false
  exact scan_reassemble (hit4) 12971908 (downCost.drop 7) 3 49403939 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 6) 2 36575178 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 5) 3 49403939 0 = false := by
  change scan (hit4) (12828761 :: downCost.drop 6) 3 49403939 0 = false
  exact scan_reassemble (hit4) 12828761 (downCost.drop 6) 3 49403939 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 5) 2 36815909 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 4) 3 49403939 0 = false := by
  change scan (hit4) (12588030 :: downCost.drop 5) 3 49403939 0 = false
  exact scan_reassemble (hit4) 12588030 (downCost.drop 5) 3 49403939 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 4) 2 36903516 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 3) 3 49403939 0 = false := by
  change scan (hit4) (12500423 :: downCost.drop 4) 3 49403939 0 = false
  exact scan_reassemble (hit4) 12500423 (downCost.drop 4) 3 49403939 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 3) 2 37401780 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 2) 3 49403939 0 = false := by
  change scan (hit4) (12002159 :: downCost.drop 3) 3 49403939 0 = false
  exact scan_reassemble (hit4) 12002159 (downCost.drop 3) 3 49403939 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 2) 2 37514285 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 1) 3 49403939 0 = false := by
  change scan (hit4) (11889654 :: downCost.drop 2) 3 49403939 0 = false
  exact scan_reassemble (hit4) 11889654 (downCost.drop 2) 3 49403939 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 1) 2 37879650 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 49403939 0 = false := by
  change scan (hit4) (11524289 :: downCost.drop 1) 3 49403939 0 = false
  exact scan_reassemble (hit4) 11524289 (downCost.drop 1) 3 49403939 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 151235839 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 151235839 69647485 3 4 35416102 20243546 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([11524289,11889654,12002159] : List ℕ).toFinset downCost.toFinset 3 12002159 35416102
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := SparseExchangePoints.answer
