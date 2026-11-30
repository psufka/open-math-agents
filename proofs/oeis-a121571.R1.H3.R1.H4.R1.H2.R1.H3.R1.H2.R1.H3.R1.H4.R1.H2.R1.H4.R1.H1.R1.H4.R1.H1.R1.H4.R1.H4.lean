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
private theorem qBound : ∀ q ∈ queries, q ≤ 142718561+78164763 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 41029413 then (if q < 39207324 then (if q < 38730058 then (if q < 38399529 then (if q < 38241298 then (q == 38224549) else (q == 38241298)) else (if q < 38551215 then (q == 38399529) else (if q < 38555078 then (q == 38551215) else (q == 38555078)))) else (if q < 38972084 then (if q < 38837147 then (q == 38730058) else (if q < 38897407 then (q == 38837147) else (q == 38897407))) else (if q < 38988833 then (q == 38972084) else (if q < 39147064 then (q == 38988833) else (q == 39147064))))) else (if q < 40594981 then (if q < 39999132 then (if q < 39315801 then (q == 39207324) else (if q < 39644942 then (q == 39315801) else (q == 39644942))) else (if q < 40063336 then (q == 39999132) else (if q < 40281878 then (q == 40063336) else (q == 40281878)))) else (if q < 40746667 then (if q < 40612407 then (q == 40594981) else (if q < 40655241 then (q == 40612407) else (q == 40655241))) else (if q < 40937987 then (q == 40746667) else (if q < 40954736 then (q == 40937987) else (q == 40954736)))))) else (if q < 43150188 then (if q < 41685522 then (if q < 41268516 then (if q < 41089673 then (q == 41029413) else (q == 41089673)) else (if q < 41402776 then (q == 41268516) else (if q < 41511253 then (q == 41402776) else (q == 41511253)))) else (if q < 42537590 then (if q < 41702271 then (q == 41685522) else (if q < 42477330 then (q == 41702271) else (q == 42477330))) else (if q < 42712570 then (q == 42537590) else (if q < 43133439 then (q == 42712570) else (q == 43133439))))) else (if q < 45251028 then (if q < 44594919 then (if q < 43285125 then (q == 43150188) else (if q < 43460105 then (q == 43285125) else (q == 43460105))) else (if q < 44908022 then (q == 44594919) else (if q < 45190768 then (q == 44908022) else (q == 45190768)))) else (if q < 46790371 then (if q < 45342454 then (q == 45251028) else (if q < 45998563 then (q == 45342454) else (q == 45998563))) else (if q < 47446480 then (q == 46790371) else (if q < 49503809 then (q == 47446480) else (q == 49503809)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 142718561 38196221 hit5) (upCost.drop 0) 5 39968542 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 5) 4 49503809 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 6) 3 38688783 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 6) 2 27574238 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 5) 3 38688783 10815026 = false := by
  change scan (hit5) (11114545 :: downCost.drop 6) 3 38688783 10815026 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 6) 3 38688783 10815026
    (by decide) (by decide) down5Chunk1 down5Chunk2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 4) 4 49503809 0 = false := by
  change scan (hit5) (10815026 :: downCost.drop 5) 4 49503809 0 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 5) 4 49503809 0
    (by decide) (by decide) down5Chunk0 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 7) 3 39180236 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 7) 2 27655947 21847862 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 6) 3 39180236 10323573 = false := by
  change scan (hit5) (11524289 :: downCost.drop 7) 3 39180236 10323573 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 7) 3 39180236 10323573
    (by decide) (by decide) down5Chunk5 down5Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 6) 2 28065691 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 5) 3 39180236 10323573 = false := by
  change scan (hit5) (11114545 :: downCost.drop 6) 3 39180236 10323573 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 6) 3 39180236 10323573
    (by decide) (by decide) down5Chunk7 down5Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 6) 2 28365210 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 6) 1 17250665 32253144 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 5) 2 28365210 21138599 = false := by
  change scan (hit5) (11114545 :: downCost.drop 6) 2 28365210 21138599 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 6) 2 28365210 21138599
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 4) 3 39180236 10323573 = false := by
  change scan (hit5) (10815026 :: downCost.drop 5) 3 39180236 10323573 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 5) 3 39180236 10323573
    (by decide) (by decide) down5Chunk9 down5Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 3) 4 49503809 0 = false := by
  change scan (hit5) (10323573 :: downCost.drop 4) 4 49503809 0 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 4) 4 49503809 0
    (by decide) (by decide) down5Chunk4 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 8) 3 39725572 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 8) 2 27835918 21667891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 7) 3 39725572 9778237 = false := by
  change scan (hit5) (11889654 :: downCost.drop 8) 3 39725572 9778237 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 8) 3 39725572 9778237
    (by decide) (by decide) down5Chunk15 down5Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 7) 2 28201283 21302526 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 6) 3 39725572 9778237 = false := by
  change scan (hit5) (11524289 :: downCost.drop 7) 3 39725572 9778237 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 7) 3 39725572 9778237
    (by decide) (by decide) down5Chunk17 down5Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 6) 2 28611027 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 5) 3 39725572 9778237 = false := by
  change scan (hit5) (11114545 :: downCost.drop 6) 3 39725572 9778237 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 6) 3 39725572 9778237
    (by decide) (by decide) down5Chunk19 down5Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 6) 2 28910546 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 6) 1 17796001 31707808 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 5) 2 28910546 20593263 = false := by
  change scan (hit5) (11114545 :: downCost.drop 6) 2 28910546 20593263 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 6) 2 28910546 20593263
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 4) 3 39725572 9778237 = false := by
  change scan (hit5) (10815026 :: downCost.drop 5) 3 39725572 9778237 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 5) 3 39725572 9778237
    (by decide) (by decide) down5Chunk21 down5Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 6) 2 29401999 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 6) 1 18287454 31216355 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 5) 2 29401999 20101810 = false := by
  change scan (hit5) (11114545 :: downCost.drop 6) 2 29401999 20101810 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 6) 2 29401999 20101810
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 5) 1 18586973 30916836 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 4) 2 29401999 20101810 = false := by
  change scan (hit5) (10815026 :: downCost.drop 5) 2 29401999 20101810 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 5) 2 29401999 20101810
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 3) 3 39725572 9778237 = false := by
  change scan (hit5) (10323573 :: downCost.drop 4) 3 39725572 9778237 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 4) 3 39725572 9778237
    (by decide) (by decide) down5Chunk25 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 2) 4 49503809 0 = false := by
  change scan (hit5) (9778237 :: downCost.drop 3) 4 49503809 0 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 3) 4 49503809 0
    (by decide) (by decide) down5Chunk14 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 8) 3 39919978 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 8) 2 28030324 21473485 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 7) 3 39919978 9583831 = false := by
  change scan (hit5) (11889654 :: downCost.drop 8) 3 39919978 9583831 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 8) 3 39919978 9583831
    (by decide) (by decide) down5Chunk33 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 7) 2 28395689 21108120 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 6) 3 39919978 9583831 = false := by
  change scan (hit5) (11524289 :: downCost.drop 7) 3 39919978 9583831 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 7) 3 39919978 9583831
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 6) 2 28805433 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 5) 3 39919978 9583831 = false := by
  change scan (hit5) (11114545 :: downCost.drop 6) 3 39919978 9583831 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 6) 3 39919978 9583831
    (by decide) (by decide) down5Chunk37 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 6) 2 29104952 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 6) 1 17990407 31513402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 5) 2 29104952 20398857 = false := by
  change scan (hit5) (11114545 :: downCost.drop 6) 2 29104952 20398857 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 6) 2 29104952 20398857
    (by decide) (by decide) down5Chunk40 down5Chunk41

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 4) 3 39919978 9583831 = false := by
  change scan (hit5) (10815026 :: downCost.drop 5) 3 39919978 9583831 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 5) 3 39919978 9583831
    (by decide) (by decide) down5Chunk39 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 6) 2 29596405 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 6) 1 18481860 31021949 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 5) 2 29596405 19907404 = false := by
  change scan (hit5) (11114545 :: downCost.drop 6) 2 29596405 19907404 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 6) 2 29596405 19907404
    (by decide) (by decide) down5Chunk44 down5Chunk45

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 5) 1 18781379 30722430 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 4) 2 29596405 19907404 = false := by
  change scan (hit5) (10815026 :: downCost.drop 5) 2 29596405 19907404 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 5) 2 29596405 19907404
    (by decide) (by decide) down5Chunk46 down5Chunk47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 3) 3 39919978 9583831 = false := by
  change scan (hit5) (10323573 :: downCost.drop 4) 3 39919978 9583831 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 4) 3 39919978 9583831
    (by decide) (by decide) down5Chunk43 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 6) 2 30141741 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 6) 1 19027196 30476613 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 5) 2 30141741 19362068 = false := by
  change scan (hit5) (11114545 :: downCost.drop 6) 2 30141741 19362068 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 6) 2 30141741 19362068
    (by decide) (by decide) down5Chunk50 down5Chunk51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 5) 1 19326715 30177094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 4) 2 30141741 19362068 = false := by
  change scan (hit5) (10815026 :: downCost.drop 5) 2 30141741 19362068 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 5) 2 30141741 19362068
    (by decide) (by decide) down5Chunk52 down5Chunk53

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 4) 1 19818168 29685641 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 3) 2 30141741 19362068 = false := by
  change scan (hit5) (10323573 :: downCost.drop 4) 2 30141741 19362068 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 4) 2 30141741 19362068
    (by decide) (by decide) down5Chunk54 down5Chunk55

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 2) 3 39919978 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 3) 3 39919978 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 3) 3 39919978 9583831
    (by decide) (by decide) down5Chunk49 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 1) 4 49503809 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 2) 4 49503809 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 2) 4 49503809 0
    (by decide) (by decide) down5Chunk32 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 12) 3 40993229 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 12) 2 28164468 21339341 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 11) 3 40993229 8510580 = false := by
  change scan (hit5) (12828761 :: downCost.drop 12) 3 40993229 8510580 = false
  exact scan_reassemble (hit5) 12828761 (downCost.drop 12) 3 40993229 8510580
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 11) 2 28405199 21098610 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 10) 3 40993229 8510580 = false := by
  change scan (hit5) (12588030 :: downCost.drop 11) 3 40993229 8510580 = false
  exact scan_reassemble (hit5) 12588030 (downCost.drop 11) 3 40993229 8510580
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 10) 2 28492806 21011003 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 9) 3 40993229 8510580 = false := by
  change scan (hit5) (12500423 :: downCost.drop 10) 3 40993229 8510580 = false
  exact scan_reassemble (hit5) 12500423 (downCost.drop 10) 3 40993229 8510580
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 9) 2 28991070 20512739 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 8) 3 40993229 8510580 = false := by
  change scan (hit5) (12002159 :: downCost.drop 9) 3 40993229 8510580 = false
  exact scan_reassemble (hit5) 12002159 (downCost.drop 9) 3 40993229 8510580
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 8) 2 29103575 20400234 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 7) 3 40993229 8510580 = false := by
  change scan (hit5) (11889654 :: downCost.drop 8) 3 40993229 8510580 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 8) 3 40993229 8510580
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 7) 2 29468940 20034869 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 6) 3 40993229 8510580 = false := by
  change scan (hit5) (11524289 :: downCost.drop 7) 3 40993229 8510580 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 7) 3 40993229 8510580
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 6) 2 29878684 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 5) 3 40993229 8510580 = false := by
  change scan (hit5) (11114545 :: downCost.drop 6) 3 40993229 8510580 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 6) 3 40993229 8510580
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 6) 2 30178203 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 6) 1 19063658 30440151 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 5) 2 30178203 19325606 = false := by
  change scan (hit5) (11114545 :: downCost.drop 6) 2 30178203 19325606 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 6) 2 30178203 19325606
    (by decide) (by decide) down5Chunk74 down5Chunk75

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 4) 3 40993229 8510580 = false := by
  change scan (hit5) (10815026 :: downCost.drop 5) 3 40993229 8510580 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 5) 3 40993229 8510580
    (by decide) (by decide) down5Chunk73 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 6) 2 30669656 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 6) 1 19555111 29948698 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 5) 2 30669656 18834153 = false := by
  change scan (hit5) (11114545 :: downCost.drop 6) 2 30669656 18834153 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 6) 2 30669656 18834153
    (by decide) (by decide) down5Chunk78 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 5) 1 19854630 29649179 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 4) 2 30669656 18834153 = false := by
  change scan (hit5) (10815026 :: downCost.drop 5) 2 30669656 18834153 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 5) 2 30669656 18834153
    (by decide) (by decide) down5Chunk80 down5Chunk81

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 3) 3 40993229 8510580 = false := by
  change scan (hit5) (10323573 :: downCost.drop 4) 3 40993229 8510580 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 4) 3 40993229 8510580
    (by decide) (by decide) down5Chunk77 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 6) 2 31214992 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 6) 1 20100447 29403362 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 5) 2 31214992 18288817 = false := by
  change scan (hit5) (11114545 :: downCost.drop 6) 2 31214992 18288817 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 6) 2 31214992 18288817
    (by decide) (by decide) down5Chunk84 down5Chunk85

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 5) 1 20399966 29103843 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 4) 2 31214992 18288817 = false := by
  change scan (hit5) (10815026 :: downCost.drop 5) 2 31214992 18288817 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 5) 2 31214992 18288817
    (by decide) (by decide) down5Chunk86 down5Chunk87

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 4) 1 20891419 28612390 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 3) 2 31214992 18288817 = false := by
  change scan (hit5) (10323573 :: downCost.drop 4) 2 31214992 18288817 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 4) 2 31214992 18288817
    (by decide) (by decide) down5Chunk88 down5Chunk89

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 2) 3 40993229 8510580 = false := by
  change scan (hit5) (9778237 :: downCost.drop 3) 3 40993229 8510580 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 3) 3 40993229 8510580
    (by decide) (by decide) down5Chunk83 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 6) 2 31409398 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 6) 1 20294853 29208956 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 5) 2 31409398 18094411 = false := by
  change scan (hit5) (11114545 :: downCost.drop 6) 2 31409398 18094411 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 6) 2 31409398 18094411
    (by decide) (by decide) down5Chunk92 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 5) 1 20594372 28909437 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 4) 2 31409398 18094411 = false := by
  change scan (hit5) (10815026 :: downCost.drop 5) 2 31409398 18094411 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 5) 2 31409398 18094411
    (by decide) (by decide) down5Chunk94 down5Chunk95

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 4) 1 21085825 28417984 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 3) 2 31409398 18094411 = false := by
  change scan (hit5) (10323573 :: downCost.drop 4) 2 31409398 18094411 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 4) 2 31409398 18094411
    (by decide) (by decide) down5Chunk96 down5Chunk97

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 3) 1 21631161 27872648 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 2) 2 31409398 18094411 = false := by
  change scan (hit5) (9778237 :: downCost.drop 3) 2 31409398 18094411 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 3) 2 31409398 18094411
    (by decide) (by decide) down5Chunk98 down5Chunk99

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 1) 3 40993229 8510580 = false := by
  change scan (hit5) (9583831 :: downCost.drop 2) 3 40993229 8510580 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 2) 3 40993229 8510580
    (by decide) (by decide) down5Chunk91 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 4 49503809 0 = false := by
  change scan (hit5) (8510580 :: downCost.drop 1) 4 49503809 0 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 1) 4 49503809 0
    (by decide) (by decide) down5Chunk58 down5Chunk101

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 142718561 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 142718561 78164763 4 5 38196221 28660954 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([8510580,9583831,9778237,10323573] : List ℕ).toFinset downCost.toFinset 4 10323573 38196221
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1.H4 := SparseExchangePoints.answer
