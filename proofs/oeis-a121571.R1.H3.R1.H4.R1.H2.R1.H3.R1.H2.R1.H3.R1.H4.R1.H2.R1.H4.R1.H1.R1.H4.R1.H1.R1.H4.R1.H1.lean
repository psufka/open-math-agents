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



private def downCost : List ℕ := [7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 150240075+70643249 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 29080849 then (if q < 26716660 then (if q < 25289355 then (if q < 24905114 then (if q < 24767808 then (if q < 24676080 then (q == 24659331) else (if q < 24730134 then (q == 24676080) else (q == 24730134))) else (if q < 24838174 then (if q < 24820472 then (q == 24767808) else (q == 24820472)) else (if q < 24854923 then (q == 24838174) else (q == 24854923)))) else (if q < 25137669 then (if q < 24989860 then (if q < 24958826 then (q == 24905114) else (q == 24958826)) else (if q < 25098337 then (q == 24989860) else (q == 25098337))) else (if q < 25271929 then (if q < 25197929 then (q == 25137669) else (q == 25197929)) else (if q < 25272606 then (q == 25271929) else (q == 25272606))))) else (if q < 25614935 then (if q < 25440666 then (if q < 25332189 then (q == 25289355) else (if q < 25423917 then (q == 25332189) else (q == 25423917))) else (if q < 25515343 then (if q < 25476581 then (q == 25440666) else (q == 25476581)) else (if q < 25575603 then (q == 25515343) else (q == 25575603)))) else (if q < 26171452 then (if q < 25754446 then (if q < 25750583 then (q == 25614935) else (q == 25750583)) else (if q < 25945464 then (q == 25754446) else (q == 25945464))) else (if q < 26299654 then (if q < 26188201 then (q == 26171452) else (q == 26188201)) else (if q < 26406743 then (q == 26299654) else (q == 26406743)))))) else (if q < 27481246 then (if q < 27062852 then (if q < 26787463 then (if q < 26720523 then (q == 26716660) else (if q < 26737272 then (q == 26720523) else (q == 26737272))) else (if q < 26955763 then (if q < 26895503 then (q == 26787463) else (q == 26895503)) else (if q < 27047189 then (q == 26955763) else (q == 27047189)))) else (if q < 27372769 then (if q < 27198500 then (if q < 27154278 then (q == 27062852) else (q == 27154278)) else (if q < 27214538 then (q == 27198500) else (q == 27214538))) else (if q < 27393381 then (if q < 27389518 then (q == 27372769) else (q == 27389518)) else (if q < 27443572 then (q == 27393381) else (q == 27443572))))) else (if q < 28289041 then (if q < 27811775 then (if q < 27703298 then (if q < 27632932 then (q == 27481246) else (q == 27632932)) else (if q < 27810387 then (q == 27703298) else (q == 27810387))) else (if q < 28164577 then (if q < 27946035 then (q == 27811775) else (q == 27946035)) else (if q < 28228781 then (q == 28164577) else (q == 28228781)))) else (if q < 28837435 then (if q < 28777852 then (if q < 28495106 then (q == 28289041) else (q == 28495106)) else (if q < 28820686 then (q == 28777852) else (q == 28820686))) else (if q < 28912112 then (if q < 28838112 then (q == 28837435) else (q == 28838112)) else (if q < 28972372 then (q == 28912112) else (q == 28972372))))))) else (if q < 32541822 then (if q < 30484493 then (if q < 29568221 then (if q < 29255118 then (if q < 29120181 then (q == 29080849) else (if q < 29151215 then (q == 29120181) else (q == 29151215))) else (if q < 29433961 then (if q < 29271867 then (q == 29255118) else (q == 29271867)) else (if q < 29450710 then (q == 29433961) else (q == 29450710)))) else (if q < 29736958 then (if q < 29585647 then (if q < 29584970 then (q == 29568221) else (q == 29584970)) else (if q < 29676698 then (q == 29585647) else (q == 29676698))) else (if q < 29867716 then (if q < 29828384 then (q == 29736958) else (q == 29828384)) else (if q < 29927976 then (q == 29867716) else (q == 29927976))))) else (if q < 31375893 then (if q < 31029701 then (if q < 30719784 then (if q < 30703035 then (q == 30484493) else (q == 30703035)) else (if q < 30878015 then (q == 30719784) else (q == 30878015))) else (if q < 31208544 then (if q < 31033564 then (q == 31029701) else (q == 31033564)) else (if q < 31315633 then (q == 31208544) else (q == 31315633)))) else (if q < 31685810 then (if q < 31467319 then (if q < 31450570 then (q == 31375893) else (q == 31450570)) else (if q < 31625550 then (q == 31467319) else (q == 31625550))) else (if q < 32123428 then (if q < 31794287 then (q == 31685810) else (q == 31794287)) else (if q < 32477618 then (q == 32123428) else (q == 32477618)))))) else (if q < 34955816 then (if q < 33433222 then (if q < 33090893 then (if q < 32760364 then (q == 32541822) else (if q < 33073467 then (q == 32760364) else (q == 33073467))) else (if q < 33225153 then (if q < 33133727 then (q == 33090893) else (q == 33133727)) else (if q < 33416473 then (q == 33225153) else (q == 33416473)))) else (if q < 33881262 then (if q < 33568159 then (if q < 33507899 then (q == 33433222) else (q == 33507899)) else (if q < 33747002 then (q == 33568159) else (q == 33747002))) else (if q < 34164008 then (if q < 33989739 then (q == 33881262) else (q == 33989739)) else (if q < 34180757 then (q == 34164008) else (q == 34180757))))) else (if q < 37386508 then (if q < 35628674 then (if q < 35191056 then (if q < 35016076 then (q == 34955816) else (q == 35016076)) else (if q < 35611925 then (q == 35191056) else (q == 35611925))) else (if q < 35938591 then (if q < 35763611 then (q == 35628674) else (q == 35763611)) else (if q < 37073405 then (q == 35938591) else (q == 37073405)))) else (if q < 38477049 then (if q < 37729514 then (if q < 37669254 then (q == 37386508) else (q == 37669254)) else (if q < 37820940 then (q == 37729514) else (q == 37820940))) else (if q < 39924966 then (if q < 39268857 then (q == 38477049) else (q == 39268857)) else (if q < 41982295 then (q == 39924966) else (q == 41982295))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 150240075 24565491 hit5) (upCost.drop 0) 5 46077758 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 21) 3 41982295 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 21) 2 28295323 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 20) 3 41982295 0 = false := by
  change scan (hit5) (13686972 :: downCost.drop 21) 3 41982295 0 = false
  exact scan_reassemble (hit5) 13686972 (downCost.drop 21) 3 41982295 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 20) 2 28360036 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 19) 3 41982295 0 = false := by
  change scan (hit5) (13622259 :: downCost.drop 20) 3 41982295 0 = false
  exact scan_reassemble (hit5) 13622259 (downCost.drop 20) 3 41982295 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 19) 2 28395413 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 18) 3 41982295 0 = false := by
  change scan (hit5) (13586882 :: downCost.drop 19) 3 41982295 0 = false
  exact scan_reassemble (hit5) 13586882 (downCost.drop 19) 3 41982295 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 18) 2 28472616 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 17) 3 41982295 0 = false := by
  change scan (hit5) (13509679 :: downCost.drop 18) 3 41982295 0 = false
  exact scan_reassemble (hit5) 13509679 (downCost.drop 18) 3 41982295 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 17) 2 28514610 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 16) 3 41982295 0 = false := by
  change scan (hit5) (13467685 :: downCost.drop 17) 3 41982295 0 = false
  exact scan_reassemble (hit5) 13467685 (downCost.drop 17) 3 41982295 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 16) 2 28605815 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 15) 3 41982295 0 = false := by
  change scan (hit5) (13376480 :: downCost.drop 16) 3 41982295 0 = false
  exact scan_reassemble (hit5) 13376480 (downCost.drop 16) 3 41982295 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 15) 2 29010387 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 14) 3 41982295 0 = false := by
  change scan (hit5) (12971908 :: downCost.drop 15) 3 41982295 0 = false
  exact scan_reassemble (hit5) 12971908 (downCost.drop 15) 3 41982295 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 14) 2 29153534 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 13) 3 41982295 0 = false := by
  change scan (hit5) (12828761 :: downCost.drop 14) 3 41982295 0 = false
  exact scan_reassemble (hit5) 12828761 (downCost.drop 14) 3 41982295 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 13) 2 29394265 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 12) 3 41982295 0 = false := by
  change scan (hit5) (12588030 :: downCost.drop 13) 3 41982295 0 = false
  exact scan_reassemble (hit5) 12588030 (downCost.drop 13) 3 41982295 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 12) 2 29481872 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 11) 3 41982295 0 = false := by
  change scan (hit5) (12500423 :: downCost.drop 12) 3 41982295 0 = false
  exact scan_reassemble (hit5) 12500423 (downCost.drop 12) 3 41982295 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 11) 2 29980136 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 10) 3 41982295 0 = false := by
  change scan (hit5) (12002159 :: downCost.drop 11) 3 41982295 0 = false
  exact scan_reassemble (hit5) 12002159 (downCost.drop 11) 3 41982295 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 10) 2 30092641 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 9) 3 41982295 0 = false := by
  change scan (hit5) (11889654 :: downCost.drop 10) 3 41982295 0 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 10) 3 41982295 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 9) 2 30458006 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 8) 3 41982295 0 = false := by
  change scan (hit5) (11524289 :: downCost.drop 9) 3 41982295 0 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 9) 3 41982295 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 8) 2 30867750 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 7) 3 41982295 0 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 3 41982295 0 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 3 41982295 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 8) 2 31167269 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 8) 1 20052724 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 7) 2 31167269 10815026 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 31167269 10815026 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 31167269 10815026
    (by decide) (by decide) down5Chunk29 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 6) 3 41982295 0 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 3 41982295 0 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 3 41982295 0
    (by decide) (by decide) down5Chunk28 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 8) 2 31658722 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 8) 1 20544177 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 7) 2 31658722 10323573 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 31658722 10323573 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 31658722 10323573
    (by decide) (by decide) down5Chunk33 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 7) 1 20843696 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 6) 2 31658722 10323573 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 2 31658722 10323573 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 2 31658722 10323573
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 5) 3 41982295 0 = false := by
  change scan (hit5) (10323573 :: downCost.drop 6) 3 41982295 0 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 6) 3 41982295 0
    (by decide) (by decide) down5Chunk32 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 8) 2 32204058 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 8) 1 21089513 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 7) 2 32204058 9778237 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 32204058 9778237 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 32204058 9778237
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 7) 1 21389032 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 6) 2 32204058 9778237 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 2 32204058 9778237 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 2 32204058 9778237
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 6) 1 21880485 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 5) 2 32204058 9778237 = false := by
  change scan (hit5) (10323573 :: downCost.drop 6) 2 32204058 9778237 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 6) 2 32204058 9778237
    (by decide) (by decide) down5Chunk43 down5Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 4) 3 41982295 0 = false := by
  change scan (hit5) (9778237 :: downCost.drop 5) 3 41982295 0 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 5) 3 41982295 0
    (by decide) (by decide) down5Chunk38 down5Chunk45

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 8) 2 32398464 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 8) 1 21283919 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 7) 2 32398464 9583831 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 32398464 9583831 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 32398464 9583831
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 7) 1 21583438 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 6) 2 32398464 9583831 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 2 32398464 9583831 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 2 32398464 9583831
    (by decide) (by decide) down5Chunk49 down5Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 6) 1 22074891 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 5) 2 32398464 9583831 = false := by
  change scan (hit5) (10323573 :: downCost.drop 6) 2 32398464 9583831 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 6) 2 32398464 9583831
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 5) 1 22620227 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 4) 2 32398464 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 5) 2 32398464 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 5) 2 32398464 9583831
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 3) 3 41982295 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 4) 3 41982295 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 4) 3 41982295 0
    (by decide) (by decide) down5Chunk46 down5Chunk55

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 8) 2 33471715 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 8) 1 22357170 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 7) 2 33471715 8510580 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 33471715 8510580 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 33471715 8510580
    (by decide) (by decide) down5Chunk57 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 7) 1 22656689 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 6) 2 33471715 8510580 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 2 33471715 8510580 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 2 33471715 8510580
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 6) 1 23148142 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 5) 2 33471715 8510580 = false := by
  change scan (hit5) (10323573 :: downCost.drop 6) 2 33471715 8510580 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 6) 2 33471715 8510580
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 5) 1 23693478 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 4) 2 33471715 8510580 = false := by
  change scan (hit5) (9778237 :: downCost.drop 5) 2 33471715 8510580 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 5) 2 33471715 8510580
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 4) 1 23887884 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 3) 2 33471715 8510580 = false := by
  change scan (hit5) (9583831 :: downCost.drop 4) 2 33471715 8510580 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 4) 2 33471715 8510580
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 2) 3 41982295 0 = false := by
  change scan (hit5) (8510580 :: downCost.drop 3) 3 41982295 0 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 3) 3 41982295 0
    (by decide) (by decide) down5Chunk56 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 8) 2 33707651 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 8) 1 22593106 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 7) 2 33707651 8274644 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 33707651 8274644 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 33707651 8274644
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 7) 1 22892625 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 6) 2 33707651 8274644 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 2 33707651 8274644 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 2 33707651 8274644
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 6) 1 23384078 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 5) 2 33707651 8274644 = false := by
  change scan (hit5) (10323573 :: downCost.drop 6) 2 33707651 8274644 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 6) 2 33707651 8274644
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 5) 1 23929414 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 4) 2 33707651 8274644 = false := by
  change scan (hit5) (9778237 :: downCost.drop 5) 2 33707651 8274644 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 5) 2 33707651 8274644
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 4) 1 24123820 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 3) 2 33707651 8274644 = false := by
  change scan (hit5) (9583831 :: downCost.drop 4) 2 33707651 8274644 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 4) 2 33707651 8274644
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 3) 1 25197071 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 2) 2 33707651 8274644 = false := by
  change scan (hit5) (8510580 :: downCost.drop 3) 2 33707651 8274644 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 3) 2 33707651 8274644
    (by decide) (by decide) down5Chunk79 down5Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 1) 3 41982295 0 = false := by
  change scan (hit5) (8274644 :: downCost.drop 2) 3 41982295 0 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 2) 3 41982295 0
    (by decide) (by decide) down5Chunk68 down5Chunk81

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 8) 2 34202028 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 8) 1 23087483 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 7) 2 34202028 7780267 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 34202028 7780267 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 34202028 7780267
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 7) 1 23387002 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 6) 2 34202028 7780267 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 2 34202028 7780267 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 2 34202028 7780267
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 6) 1 23878455 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 5) 2 34202028 7780267 = false := by
  change scan (hit5) (10323573 :: downCost.drop 6) 2 34202028 7780267 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 6) 2 34202028 7780267
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 5) 1 24423791 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 4) 2 34202028 7780267 = false := by
  change scan (hit5) (9778237 :: downCost.drop 5) 2 34202028 7780267 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 5) 2 34202028 7780267
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 4) 1 24618197 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 3) 2 34202028 7780267 = false := by
  change scan (hit5) (9583831 :: downCost.drop 4) 2 34202028 7780267 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 4) 2 34202028 7780267
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 3) 1 25691448 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 2) 2 34202028 7780267 = false := by
  change scan (hit5) (8510580 :: downCost.drop 3) 2 34202028 7780267 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 3) 2 34202028 7780267
    (by decide) (by decide) down5Chunk93 down5Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 2) 1 25927384 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 1) 2 34202028 7780267 = false := by
  change scan (hit5) (8274644 :: downCost.drop 2) 2 34202028 7780267 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 2) 2 34202028 7780267
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 41982295 0 = false := by
  change scan (hit5) (7780267 :: downCost.drop 1) 3 41982295 0 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 1) 3 41982295 0
    (by decide) (by decide) down5Chunk82 down5Chunk97

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 150240075 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 150240075 70643249 3 5 24565491 28660954 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([7780267,8274644,8510580] : List ℕ).toFinset downCost.toFinset 3 8510580 24565491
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := SparseExchangePoints.answer
