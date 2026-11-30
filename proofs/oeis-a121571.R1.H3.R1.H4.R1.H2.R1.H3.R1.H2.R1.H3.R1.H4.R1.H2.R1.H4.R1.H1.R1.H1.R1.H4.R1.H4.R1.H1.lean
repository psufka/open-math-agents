import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 147642808+73240516 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 29811805 then (if q < 27122338 then (if q < 25727798 then (if q < 25360410 then (if q < 25081758 then (if q < 24977651 then (if q < 24788943 then (q == 24583880) else (q == 24788943)) else (if q < 25021498 then (q == 24977651) else (if q < 25071689 then (q == 25021498) else (q == 25071689)))) else (if q < 25239989 then (if q < 25131949 then (q == 25081758) else (q == 25131949)) else (if q < 25256738 then (q == 25239989) else (if q < 25331415 then (q == 25256738) else (q == 25331415))))) else (if q < 25500152 then (if q < 25445052 then (if q < 25391675 then (q == 25360410) else (q == 25391675)) else (if q < 25482726 then (q == 25445052) else (if q < 25498764 then (q == 25482726) else (q == 25498764)))) else (if q < 25634412 then (if q < 25535390 then (q == 25500152) else (q == 25535390)) else (if q < 25673744 then (q == 25634412) else (if q < 25677607 then (q == 25673744) else (q == 25677607)))))) else (if q < 26230261 then (if q < 25917158 then (if q < 25813255 then (if q < 25744547 then (q == 25727798) else (q == 25744547)) else (if q < 25829293 then (q == 25813255) else (if q < 25879484 then (q == 25829293) else (q == 25879484)))) else (if q < 26004273 then (if q < 25987524 then (q == 25917158) else (q == 25987524)) else (if q < 26096001 then (q == 26004273) else (if q < 26156261 then (q == 26096001) else (q == 26156261))))) else (if q < 26590016 then (if q < 26290521 then (if q < 26247687 then (q == 26230261) else (q == 26247687)) else (if q < 26405351 then (q == 26290521) else (if q < 26573267 then (q == 26405351) else (q == 26573267)))) else (if q < 26903796 then (if q < 26779332 then (q == 26590016) else (if q < 26839592 then (q == 26779332) else (q == 26839592))) else (if q < 27061460 then (q == 26903796) else (if q < 27121661 then (q == 27061460) else (q == 27121661))))))) else (if q < 28073848 then (if q < 27556093 then (if q < 27365075 then (if q < 27256598 then (if q < 27139087 then (q == 27122338) else (q == 27139087)) else (if q < 27273347 then (q == 27256598) else (if q < 27327401 then (q == 27273347) else (q == 27327401)))) else (if q < 27435441 then (if q < 27417739 then (q == 27365075) else (q == 27417739)) else (if q < 27452190 then (q == 27435441) else (if q < 27502381 then (q == 27452190) else (q == 27502381))))) else (if q < 27869196 then (if q < 27695604 then (if q < 27587127 then (q == 27556093) else (q == 27587127)) else (if q < 27734936 then (q == 27695604) else (if q < 27795196 then (q == 27734936) else (q == 27795196)))) else (if q < 27929456 then (if q < 27869873 then (q == 27869196) else (if q < 27886622 then (q == 27869873) else (q == 27886622))) else (if q < 28021184 then (q == 27929456) else (if q < 28037933 then (q == 28021184) else (q == 28037933)))))) else (if q < 29004010 then (if q < 28351713 then (if q < 28172870 then (if q < 28112610 then (q == 28073848) else (q == 28112610)) else (if q < 28212202 then (q == 28172870) else (if q < 28347850 then (q == 28212202) else (q == 28347850)))) else (if q < 28768719 then (if q < 28542731 then (q == 28351713) else (q == 28542731)) else (if q < 28785468 then (q == 28768719) else (if q < 28896921 then (q == 28785468) else (q == 28896921))))) else (if q < 29492770 then (if q < 29317790 then (if q < 29313927 then (q == 29004010) else (q == 29313927)) else (if q < 29334539 then (q == 29317790) else (if q < 29384730 then (q == 29334539) else (q == 29384730)))) else (if q < 29660119 then (if q < 29553030 then (q == 29492770) else (if q < 29644456 then (q == 29553030) else (q == 29644456))) else (if q < 29751545 then (q == 29660119) else (if q < 29795767 then (q == 29751545) else (q == 29795767)))))))) else (if q < 33630831 then (if q < 31569639 then (if q < 30543302 then (if q < 30078513 then (if q < 29986785 then (if q < 29970036 then (q == 29811805) else (q == 29970036)) else (if q < 29990648 then (q == 29986785) else (if q < 30040839 then (q == 29990648) else (q == 30040839)))) else (if q < 30300565 then (if q < 30230199 then (q == 30078513) else (q == 30230199)) else (if q < 30407654 then (q == 30300565) else (if q < 30409042 then (q == 30407654) else (q == 30409042))))) else (if q < 31375119 then (if q < 30826048 then (if q < 30761844 then (q == 30543302) else (q == 30761844)) else (if q < 30886308 then (q == 30826048) else (if q < 31092373 then (q == 30886308) else (q == 31092373)))) else (if q < 31434702 then (if q < 31417953 then (q == 31375119) else (q == 31417953)) else (if q < 31435379 then (q == 31434702) else (if q < 31509379 then (q == 31435379) else (q == 31509379)))))) else (if q < 32182914 then (if q < 31869134 then (if q < 31717448 then (if q < 31678116 then (q == 31569639) else (q == 31678116)) else (if q < 31748482 then (q == 31717448) else (if q < 31852385 then (q == 31748482) else (q == 31852385)))) else (if q < 32047977 then (if q < 32031228 then (q == 31869134) else (q == 32031228)) else (if q < 32165488 then (q == 32047977) else (if q < 32182237 then (q == 32165488) else (q == 32182237))))) else (if q < 32525243 then (if q < 32334225 then (if q < 32273965 then (q == 32182914) else (q == 32273965)) else (if q < 32425651 then (q == 32334225) else (if q < 32464983 then (q == 32425651) else (q == 32464983)))) else (if q < 33317051 then (if q < 33081760 then (q == 32525243) else (if q < 33300302 then (q == 33081760) else (q == 33300302))) else (if q < 33475282 then (q == 33317051) else (if q < 33626968 then (q == 33475282) else (q == 33626968))))))) else (if q < 36344269 then (if q < 35074885 then (if q < 34064586 then (if q < 33912900 then (if q < 33805811 then (q == 33630831) else (q == 33805811)) else (if q < 33973160 then (q == 33912900) else (if q < 34047837 then (q == 33973160) else (q == 34047837)))) else (if q < 34283077 then (if q < 34222817 then (q == 34064586) else (q == 34222817)) else (if q < 34391554 then (q == 34283077) else (if q < 34720695 then (q == 34391554) else (q == 34720695))))) else (if q < 35730994 then (if q < 35357631 then (if q < 35139089 then (q == 35074885) else (q == 35139089)) else (if q < 35670734 then (q == 35357631) else (if q < 35688160 then (q == 35670734) else (q == 35688160)))) else (if q < 36030489 then (if q < 35822420 then (q == 35730994) else (if q < 36013740 then (q == 35822420) else (q == 36013740))) else (if q < 36105166 then (q == 36030489) else (if q < 36165426 then (q == 36105166) else (q == 36165426)))))) else (if q < 38360878 then (if q < 37553083 then (if q < 36587006 then (if q < 36478529 then (q == 36344269) else (q == 36478529)) else (if q < 36761275 then (q == 36587006) else (if q < 36778024 then (q == 36761275) else (q == 36778024)))) else (if q < 37788323 then (if q < 37613343 then (q == 37553083) else (q == 37613343)) else (if q < 38209192 then (q == 37788323) else (if q < 38225941 then (q == 38209192) else (q == 38225941))))) else (if q < 40326781 then (if q < 39670672 then (if q < 38535858 then (q == 38360878) else (q == 38535858)) else (if q < 39983775 then (q == 39670672) else (if q < 40266521 then (q == 39983775) else (q == 40266521)))) else (if q < 41866124 then (if q < 40418207 then (q == 40326781) else (if q < 41074316 then (q == 40418207) else (q == 41074316))) else (if q < 42522233 then (q == 41866124) else (if q < 44579562 then (q == 42522233) else (q == 44579562)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 147642808 24565491 hit5) (upCost.drop 0) 5 48675025 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 27) 3 44579562 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 27) 2 30607681 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 26) 3 44579562 0 = false := by
  change scan (hit5) (13971881 :: downCost.drop 27) 3 44579562 0 = false
  exact scan_reassemble (hit5) 13971881 (downCost.drop 27) 3 44579562 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 26) 2 30629600 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 25) 3 44579562 0 = false := by
  change scan (hit5) (13949962 :: downCost.drop 26) 3 44579562 0 = false
  exact scan_reassemble (hit5) 13949962 (downCost.drop 26) 3 44579562 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 25) 2 30642044 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 24) 3 44579562 0 = false := by
  change scan (hit5) (13937518 :: downCost.drop 25) 3 44579562 0 = false
  exact scan_reassemble (hit5) 13937518 (downCost.drop 25) 3 44579562 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 24) 2 30686010 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 23) 3 44579562 0 = false := by
  change scan (hit5) (13893552 :: downCost.drop 24) 3 44579562 0 = false
  exact scan_reassemble (hit5) 13893552 (downCost.drop 24) 3 44579562 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 23) 2 30721461 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 22) 3 44579562 0 = false := by
  change scan (hit5) (13858101 :: downCost.drop 23) 3 44579562 0 = false
  exact scan_reassemble (hit5) 13858101 (downCost.drop 23) 3 44579562 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 22) 2 30785144 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 21) 3 44579562 0 = false := by
  change scan (hit5) (13794418 :: downCost.drop 22) 3 44579562 0 = false
  exact scan_reassemble (hit5) 13794418 (downCost.drop 22) 3 44579562 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 21) 2 30892590 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 20) 3 44579562 0 = false := by
  change scan (hit5) (13686972 :: downCost.drop 21) 3 44579562 0 = false
  exact scan_reassemble (hit5) 13686972 (downCost.drop 21) 3 44579562 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 20) 2 30957303 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 19) 3 44579562 0 = false := by
  change scan (hit5) (13622259 :: downCost.drop 20) 3 44579562 0 = false
  exact scan_reassemble (hit5) 13622259 (downCost.drop 20) 3 44579562 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 19) 2 30992680 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 18) 3 44579562 0 = false := by
  change scan (hit5) (13586882 :: downCost.drop 19) 3 44579562 0 = false
  exact scan_reassemble (hit5) 13586882 (downCost.drop 19) 3 44579562 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 18) 2 31069883 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 17) 3 44579562 0 = false := by
  change scan (hit5) (13509679 :: downCost.drop 18) 3 44579562 0 = false
  exact scan_reassemble (hit5) 13509679 (downCost.drop 18) 3 44579562 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 17) 2 31111877 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 16) 3 44579562 0 = false := by
  change scan (hit5) (13467685 :: downCost.drop 17) 3 44579562 0 = false
  exact scan_reassemble (hit5) 13467685 (downCost.drop 17) 3 44579562 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 16) 2 31203082 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 15) 3 44579562 0 = false := by
  change scan (hit5) (13376480 :: downCost.drop 16) 3 44579562 0 = false
  exact scan_reassemble (hit5) 13376480 (downCost.drop 16) 3 44579562 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 15) 2 31607654 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 14) 3 44579562 0 = false := by
  change scan (hit5) (12971908 :: downCost.drop 15) 3 44579562 0 = false
  exact scan_reassemble (hit5) 12971908 (downCost.drop 15) 3 44579562 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 14) 2 31750801 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 13) 3 44579562 0 = false := by
  change scan (hit5) (12828761 :: downCost.drop 14) 3 44579562 0 = false
  exact scan_reassemble (hit5) 12828761 (downCost.drop 14) 3 44579562 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 13) 2 31991532 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 12) 3 44579562 0 = false := by
  change scan (hit5) (12588030 :: downCost.drop 13) 3 44579562 0 = false
  exact scan_reassemble (hit5) 12588030 (downCost.drop 13) 3 44579562 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 12) 2 32079139 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 11) 3 44579562 0 = false := by
  change scan (hit5) (12500423 :: downCost.drop 12) 3 44579562 0 = false
  exact scan_reassemble (hit5) 12500423 (downCost.drop 12) 3 44579562 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 11) 2 32577403 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 10) 3 44579562 0 = false := by
  change scan (hit5) (12002159 :: downCost.drop 11) 3 44579562 0 = false
  exact scan_reassemble (hit5) 12002159 (downCost.drop 11) 3 44579562 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 10) 2 32689908 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 9) 3 44579562 0 = false := by
  change scan (hit5) (11889654 :: downCost.drop 10) 3 44579562 0 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 10) 3 44579562 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 9) 2 33055273 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 8) 3 44579562 0 = false := by
  change scan (hit5) (11524289 :: downCost.drop 9) 3 44579562 0 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 9) 3 44579562 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 8) 2 33465017 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 7) 3 44579562 0 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 3 44579562 0 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 3 44579562 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 8) 2 33764536 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 8) 1 22649991 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 7) 2 33764536 10815026 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 33764536 10815026 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 33764536 10815026
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 6) 3 44579562 0 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 3 44579562 0 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 3 44579562 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 8) 2 34255989 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 8) 1 23141444 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 7) 2 34255989 10323573 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 34255989 10323573 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 34255989 10323573
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 7) 1 23440963 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 6) 2 34255989 10323573 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 2 34255989 10323573 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 2 34255989 10323573
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 5) 3 44579562 0 = false := by
  change scan (hit5) (10323573 :: downCost.drop 6) 3 44579562 0 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 6) 3 44579562 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 8) 2 34801325 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 8) 1 23686780 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 7) 2 34801325 9778237 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 34801325 9778237 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 34801325 9778237
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 7) 1 23986299 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 6) 2 34801325 9778237 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 2 34801325 9778237 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 2 34801325 9778237
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 6) 1 24477752 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 5) 2 34801325 9778237 = false := by
  change scan (hit5) (10323573 :: downCost.drop 6) 2 34801325 9778237 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 6) 2 34801325 9778237
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 4) 3 44579562 0 = false := by
  change scan (hit5) (9778237 :: downCost.drop 5) 3 44579562 0 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 5) 3 44579562 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 8) 2 34995731 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 8) 1 23881186 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 7) 2 34995731 9583831 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 34995731 9583831 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 34995731 9583831
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 7) 1 24180705 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 6) 2 34995731 9583831 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 2 34995731 9583831 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 2 34995731 9583831
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 6) 1 24672158 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 5) 2 34995731 9583831 = false := by
  change scan (hit5) (10323573 :: downCost.drop 6) 2 34995731 9583831 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 6) 2 34995731 9583831
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 5) 1 25217494 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 4) 2 34995731 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 5) 2 34995731 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 5) 2 34995731 9583831
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 3) 3 44579562 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 4) 3 44579562 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 4) 3 44579562 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 8) 2 36068982 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 8) 1 24954437 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 7) 2 36068982 8510580 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 36068982 8510580 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 36068982 8510580
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 7) 1 25253956 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 6) 2 36068982 8510580 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 2 36068982 8510580 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 2 36068982 8510580
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 6) 1 25745409 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 5) 2 36068982 8510580 = false := by
  change scan (hit5) (10323573 :: downCost.drop 6) 2 36068982 8510580 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 6) 2 36068982 8510580
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 5) 1 26290745 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 4) 2 36068982 8510580 = false := by
  change scan (hit5) (9778237 :: downCost.drop 5) 2 36068982 8510580 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 5) 2 36068982 8510580
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 4) 1 26485151 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 3) 2 36068982 8510580 = false := by
  change scan (hit5) (9583831 :: downCost.drop 4) 2 36068982 8510580 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 4) 2 36068982 8510580
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 2) 3 44579562 0 = false := by
  change scan (hit5) (8510580 :: downCost.drop 3) 3 44579562 0 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 3) 3 44579562 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 8) 2 36304918 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 8) 1 25190373 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 7) 2 36304918 8274644 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 36304918 8274644 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 36304918 8274644
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 7) 1 25489892 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 6) 2 36304918 8274644 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 2 36304918 8274644 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 2 36304918 8274644
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 6) 1 25981345 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 5) 2 36304918 8274644 = false := by
  change scan (hit5) (10323573 :: downCost.drop 6) 2 36304918 8274644 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 6) 2 36304918 8274644
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 5) 1 26526681 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 4) 2 36304918 8274644 = false := by
  change scan (hit5) (9778237 :: downCost.drop 5) 2 36304918 8274644 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 5) 2 36304918 8274644
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 4) 1 26721087 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 3) 2 36304918 8274644 = false := by
  change scan (hit5) (9583831 :: downCost.drop 4) 2 36304918 8274644 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 4) 2 36304918 8274644
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 3) 1 27794338 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 2) 2 36304918 8274644 = false := by
  change scan (hit5) (8510580 :: downCost.drop 3) 2 36304918 8274644 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 3) 2 36304918 8274644
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 1) 3 44579562 0 = false := by
  change scan (hit5) (8274644 :: downCost.drop 2) 3 44579562 0 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 2) 3 44579562 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 8) 2 36799295 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 8) 1 25684750 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 7) 2 36799295 7780267 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 36799295 7780267 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 36799295 7780267
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 7) 1 25984269 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 6) 2 36799295 7780267 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 2 36799295 7780267 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 2 36799295 7780267
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 6) 1 26475722 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 5) 2 36799295 7780267 = false := by
  change scan (hit5) (10323573 :: downCost.drop 6) 2 36799295 7780267 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 6) 2 36799295 7780267
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 5) 1 27021058 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 4) 2 36799295 7780267 = false := by
  change scan (hit5) (9778237 :: downCost.drop 5) 2 36799295 7780267 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 5) 2 36799295 7780267
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 4) 1 27215464 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 3) 2 36799295 7780267 = false := by
  change scan (hit5) (9583831 :: downCost.drop 4) 2 36799295 7780267 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 4) 2 36799295 7780267
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 3) 1 28288715 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 2) 2 36799295 7780267 = false := by
  change scan (hit5) (8510580 :: downCost.drop 3) 2 36799295 7780267 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 3) 2 36799295 7780267
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 2) 1 28524651 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 1) 2 36799295 7780267 = false := by
  change scan (hit5) (8274644 :: downCost.drop 2) 2 36799295 7780267 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 2) 2 36799295 7780267
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 44579562 0 = false := by
  change scan (hit5) (7780267 :: downCost.drop 1) 3 44579562 0 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 1) 3 44579562 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 147642808 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 147642808 73240516 3 5 24565491 28660954 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := SparseExchangePoints.answer
