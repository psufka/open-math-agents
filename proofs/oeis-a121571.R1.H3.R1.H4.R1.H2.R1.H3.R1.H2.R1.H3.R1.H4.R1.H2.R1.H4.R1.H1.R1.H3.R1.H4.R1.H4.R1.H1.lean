import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1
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



private def downCost : List ℕ := [8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 150171384+70711940 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 31519261 then (if q < 29502652 then (if q < 28906126 then (if q < 28297472 then (if q < 28014726 then (if q < 27880466 then (q == 27879078) else (q == 27880466)) else (if q < 28233268 then (q == 28014726) else (q == 28233268))) else (if q < 28563797 then (if q < 28357732 then (q == 28297472) else (q == 28357732)) else (if q < 28846543 then (q == 28563797) else (if q < 28889377 then (q == 28846543) else (q == 28889377))))) else (if q < 29149540 then (if q < 28980803 then (if q < 28906803 then (q == 28906126) else (q == 28906803)) else (if q < 29041063 then (q == 28980803) else (q == 29041063))) else (if q < 29219906 then (if q < 29188872 then (q == 29149540) else (q == 29188872)) else (if q < 29323809 then (q == 29219906) else (if q < 29340558 then (q == 29323809) else (q == 29340558)))))) else (if q < 29996667 then (if q < 29654338 then (if q < 29636912 then (if q < 29519401 then (q == 29502652) else (q == 29519401)) else (if q < 29653661 then (q == 29636912) else (q == 29653661))) else (if q < 29805649 then (if q < 29745389 then (q == 29654338) else (q == 29745389)) else (if q < 29897075 then (q == 29805649) else (if q < 29936407 then (q == 29897075) else (q == 29936407))))) else (if q < 31098392 then (if q < 30771726 then (if q < 30553184 then (q == 29996667) else (q == 30553184)) else (if q < 30788475 then (q == 30771726) else (if q < 30946706 then (q == 30788475) else (q == 30946706)))) else (if q < 31277235 then (if q < 31102255 then (q == 31098392) else (q == 31102255)) else (if q < 31384324 then (q == 31277235) else (if q < 31444584 then (q == 31384324) else (q == 31444584))))))) else (if q < 34058430 then (if q < 33142158 then (if q < 31862978 then (if q < 31694241 then (if q < 31536010 then (q == 31519261) else (q == 31536010)) else (if q < 31754501 then (q == 31694241) else (q == 31754501))) else (if q < 32546309 then (if q < 32192119 then (q == 31862978) else (q == 32192119)) else (if q < 32610513 then (q == 32546309) else (if q < 32829055 then (q == 32610513) else (q == 32829055))))) else (if q < 33501913 then (if q < 33202418 then (if q < 33159584 then (q == 33142158) else (q == 33159584)) else (if q < 33293844 then (q == 33202418) else (if q < 33485164 then (q == 33293844) else (q == 33485164)))) else (if q < 33636850 then (if q < 33576590 then (q == 33501913) else (q == 33576590)) else (if q < 33815693 then (q == 33636850) else (if q < 33949953 then (q == 33815693) else (q == 33949953)))))) else (if q < 36007282 then (if q < 35084767 then (if q < 34249448 then (if q < 34232699 then (q == 34058430) else (q == 34232699)) else (if q < 35024507 then (q == 34249448) else (q == 35024507))) else (if q < 35680616 then (if q < 35259747 then (q == 35084767) else (q == 35259747)) else (if q < 35697365 then (q == 35680616) else (if q < 35832302 then (q == 35697365) else (q == 35832302))))) else (if q < 37889631 then (if q < 37455199 then (if q < 37142096 then (q == 36007282) else (q == 37142096)) else (if q < 37737945 then (q == 37455199) else (if q < 37798205 then (q == 37737945) else (q == 37798205)))) else (if q < 39337548 then (if q < 38545740 then (q == 37889631) else (q == 38545740)) else (if q < 39993657 then (q == 39337548) else (if q < 42050986 then (q == 39993657) else (q == 42050986))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 150171384 27872648 hit5) (upCost.drop 0) 5 42839292 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 21) 3 42050986 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 21) 2 28192885 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 20) 3 42050986 0 = false := by
  change scan (hit5) (13858101 :: downCost.drop 21) 3 42050986 0 = false
  exact scan_reassemble (hit5) 13858101 (downCost.drop 21) 3 42050986 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 20) 2 28256568 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 19) 3 42050986 0 = false := by
  change scan (hit5) (13794418 :: downCost.drop 20) 3 42050986 0 = false
  exact scan_reassemble (hit5) 13794418 (downCost.drop 20) 3 42050986 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 19) 2 28364014 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 18) 3 42050986 0 = false := by
  change scan (hit5) (13686972 :: downCost.drop 19) 3 42050986 0 = false
  exact scan_reassemble (hit5) 13686972 (downCost.drop 19) 3 42050986 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 18) 2 28428727 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 17) 3 42050986 0 = false := by
  change scan (hit5) (13622259 :: downCost.drop 18) 3 42050986 0 = false
  exact scan_reassemble (hit5) 13622259 (downCost.drop 18) 3 42050986 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 17) 2 28464104 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 16) 3 42050986 0 = false := by
  change scan (hit5) (13586882 :: downCost.drop 17) 3 42050986 0 = false
  exact scan_reassemble (hit5) 13586882 (downCost.drop 17) 3 42050986 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 16) 2 28541307 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 15) 3 42050986 0 = false := by
  change scan (hit5) (13509679 :: downCost.drop 16) 3 42050986 0 = false
  exact scan_reassemble (hit5) 13509679 (downCost.drop 16) 3 42050986 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 15) 2 28583301 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 14) 3 42050986 0 = false := by
  change scan (hit5) (13467685 :: downCost.drop 15) 3 42050986 0 = false
  exact scan_reassemble (hit5) 13467685 (downCost.drop 15) 3 42050986 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 14) 2 28674506 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 13) 3 42050986 0 = false := by
  change scan (hit5) (13376480 :: downCost.drop 14) 3 42050986 0 = false
  exact scan_reassemble (hit5) 13376480 (downCost.drop 14) 3 42050986 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 13) 2 29079078 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 12) 3 42050986 0 = false := by
  change scan (hit5) (12971908 :: downCost.drop 13) 3 42050986 0 = false
  exact scan_reassemble (hit5) 12971908 (downCost.drop 13) 3 42050986 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 12) 2 29222225 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 11) 3 42050986 0 = false := by
  change scan (hit5) (12828761 :: downCost.drop 12) 3 42050986 0 = false
  exact scan_reassemble (hit5) 12828761 (downCost.drop 12) 3 42050986 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 11) 2 29462956 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 10) 3 42050986 0 = false := by
  change scan (hit5) (12588030 :: downCost.drop 11) 3 42050986 0 = false
  exact scan_reassemble (hit5) 12588030 (downCost.drop 11) 3 42050986 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 10) 2 29550563 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 9) 3 42050986 0 = false := by
  change scan (hit5) (12500423 :: downCost.drop 10) 3 42050986 0 = false
  exact scan_reassemble (hit5) 12500423 (downCost.drop 10) 3 42050986 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 9) 2 30048827 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 8) 3 42050986 0 = false := by
  change scan (hit5) (12002159 :: downCost.drop 9) 3 42050986 0 = false
  exact scan_reassemble (hit5) 12002159 (downCost.drop 9) 3 42050986 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 8) 2 30161332 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 7) 3 42050986 0 = false := by
  change scan (hit5) (11889654 :: downCost.drop 8) 3 42050986 0 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 8) 3 42050986 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 7) 2 30526697 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 6) 3 42050986 0 = false := by
  change scan (hit5) (11524289 :: downCost.drop 7) 3 42050986 0 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 7) 3 42050986 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 6) 2 30936441 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 5) 3 42050986 0 = false := by
  change scan (hit5) (11114545 :: downCost.drop 6) 3 42050986 0 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 6) 3 42050986 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 6) 2 31235960 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 6) 1 20121415 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 5) 2 31235960 10815026 = false := by
  change scan (hit5) (11114545 :: downCost.drop 6) 2 31235960 10815026 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 6) 2 31235960 10815026
    (by decide) (by decide) down5Chunk33 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 4) 3 42050986 0 = false := by
  change scan (hit5) (10815026 :: downCost.drop 5) 3 42050986 0 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 5) 3 42050986 0
    (by decide) (by decide) down5Chunk32 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 6) 2 31727413 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 6) 1 20612868 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 5) 2 31727413 10323573 = false := by
  change scan (hit5) (11114545 :: downCost.drop 6) 2 31727413 10323573 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 6) 2 31727413 10323573
    (by decide) (by decide) down5Chunk37 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 5) 1 20912387 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 4) 2 31727413 10323573 = false := by
  change scan (hit5) (10815026 :: downCost.drop 5) 2 31727413 10323573 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 5) 2 31727413 10323573
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 3) 3 42050986 0 = false := by
  change scan (hit5) (10323573 :: downCost.drop 4) 3 42050986 0 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 4) 3 42050986 0
    (by decide) (by decide) down5Chunk36 down5Chunk41

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 6) 2 32272749 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 6) 1 21158204 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 5) 2 32272749 9778237 = false := by
  change scan (hit5) (11114545 :: downCost.drop 6) 2 32272749 9778237 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 6) 2 32272749 9778237
    (by decide) (by decide) down5Chunk43 down5Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 5) 1 21457723 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 4) 2 32272749 9778237 = false := by
  change scan (hit5) (10815026 :: downCost.drop 5) 2 32272749 9778237 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 5) 2 32272749 9778237
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 4) 1 21949176 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 3) 2 32272749 9778237 = false := by
  change scan (hit5) (10323573 :: downCost.drop 4) 2 32272749 9778237 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 4) 2 32272749 9778237
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 2) 3 42050986 0 = false := by
  change scan (hit5) (9778237 :: downCost.drop 3) 3 42050986 0 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 3) 3 42050986 0
    (by decide) (by decide) down5Chunk42 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 6) 2 32467155 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 6) 1 21352610 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 5) 2 32467155 9583831 = false := by
  change scan (hit5) (11114545 :: downCost.drop 6) 2 32467155 9583831 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 6) 2 32467155 9583831
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 5) 1 21652129 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 4) 2 32467155 9583831 = false := by
  change scan (hit5) (10815026 :: downCost.drop 5) 2 32467155 9583831 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 5) 2 32467155 9583831
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 4) 1 22143582 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 3) 2 32467155 9583831 = false := by
  change scan (hit5) (10323573 :: downCost.drop 4) 2 32467155 9583831 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 4) 2 32467155 9583831
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 3) 1 22688918 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 2) 2 32467155 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 3) 2 32467155 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 3) 2 32467155 9583831
    (by decide) (by decide) down5Chunk57 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 1) 3 42050986 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 2) 3 42050986 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 2) 3 42050986 0
    (by decide) (by decide) down5Chunk50 down5Chunk59

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 6) 2 33540406 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 6) 1 22425861 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 5) 2 33540406 8510580 = false := by
  change scan (hit5) (11114545 :: downCost.drop 6) 2 33540406 8510580 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 6) 2 33540406 8510580
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 5) 1 22725380 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 4) 2 33540406 8510580 = false := by
  change scan (hit5) (10815026 :: downCost.drop 5) 2 33540406 8510580 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 5) 2 33540406 8510580
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 4) 1 23216833 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 3) 2 33540406 8510580 = false := by
  change scan (hit5) (10323573 :: downCost.drop 4) 2 33540406 8510580 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 4) 2 33540406 8510580
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 3) 1 23762169 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 2) 2 33540406 8510580 = false := by
  change scan (hit5) (9778237 :: downCost.drop 3) 2 33540406 8510580 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 3) 2 33540406 8510580
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 2) 1 23956575 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 1) 2 33540406 8510580 = false := by
  change scan (hit5) (9583831 :: downCost.drop 2) 2 33540406 8510580 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 2) 2 33540406 8510580
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 42050986 0 = false := by
  change scan (hit5) (8510580 :: downCost.drop 1) 3 42050986 0 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 1) 3 42050986 0
    (by decide) (by decide) down5Chunk60 down5Chunk71

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 150171384 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 150171384 70711940 3 5 27872648 28660954 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([8510580,9583831,9778237] : List ℕ).toFinset downCost.toFinset 3 9778237 27872648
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := SparseExchangePoints.answer
