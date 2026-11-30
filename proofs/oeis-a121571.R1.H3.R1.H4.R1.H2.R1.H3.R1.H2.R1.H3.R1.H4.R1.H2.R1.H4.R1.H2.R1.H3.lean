import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1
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



private def downCost : List ℕ := [2597267,2992353,3751788,5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 141896740+78986584 := by decide +kernel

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
private def hit6 (q : ℕ) : Bool := (if q < 27123716 then (if q < 24656061 then (if q < 23345179 then (if q < 23066527 then (if q < 22827424 then (if q < 22720335 then (q == 22689070) else (if q < 22773712 then (q == 22720335) else (q == 22773712))) else (if q < 23006267 then (q == 22827424) else (if q < 23056458 then (q == 23006267) else (q == 23056458)))) else (if q < 23157953 then (if q < 23116718 then (q == 23066527) else (if q < 23141204 then (q == 23116718) else (q == 23141204))) else (if q < 23208144 then (q == 23157953) else (if q < 23316184 then (q == 23208144) else (q == 23316184))))) else (if q < 23864253 then (if q < 23484921 then (if q < 23376444 then (q == 23345179) else (if q < 23483533 then (q == 23376444) else (q == 23483533))) else (if q < 23619181 then (q == 23484921) else (if q < 23814062 then (q == 23619181) else (q == 23814062)))) else (if q < 24232456 then (if q < 23901927 then (q == 23864253) else (if q < 24168252 then (q == 23901927) else (q == 24168252))) else (if q < 24450998 then (if q < 24390120 then (q == 24232456) else (q == 24390120)) else (if q < 24585258 then (q == 24450998) else (q == 24585258)))))) else (if q < 25402508 then (if q < 25198533 then (if q < 24915787 then (if q < 24764101 then (q == 24656061) else (if q < 24824361 then (q == 24764101) else (q == 24824361))) else (if q < 25107107 then (q == 24915787) else (if q < 25123856 then (q == 25107107) else (q == 25123856)))) else (if q < 25258793 then (if q < 25241367 then (q == 25198533) else (if q < 25258116 then (q == 25241367) else (q == 25258116))) else (if q < 25312170 then (q == 25258793) else (if q < 25349844 then (q == 25312170) else (q == 25349844))))) else (if q < 25871391 then (if q < 25571896 then (if q < 25501530 then (q == 25402508) else (if q < 25540862 then (q == 25501530) else (q == 25540862))) else (if q < 25680373 then (q == 25571896) else (if q < 25854642 then (q == 25680373) else (q == 25854642)))) else (if q < 26646450 then (if q < 26097379 then (q == 25871391) else (if q < 26157639 then (q == 26097379) else (q == 26157639))) else (if q < 26881690 then (if q < 26706710 then (q == 26646450) else (q == 26706710)) else (if q < 26988779 then (q == 26881690) else (q == 26988779))))))) else (if q < 30410420 then (if q < 28764039 then (if q < 27454245 then (if q < 27302559 then (if q < 27140465 then (q == 27123716) else (if q < 27298696 then (q == 27140465) else (q == 27298696))) else (if q < 27319308 then (q == 27302559) else (if q < 27369499 then (q == 27319308) else (q == 27369499)))) else (if q < 27796574 then (if q < 27629225 then (q == 27454245) else (if q < 27736314 then (q == 27629225) else (q == 27736314))) else (if q < 28214968 then (q == 27796574) else (if q < 28746613 then (q == 28214968) else (q == 28746613))))) else (if q < 29494148 then (if q < 29181045 then (if q < 28898299 then (q == 28764039) else (if q < 29077142 then (q == 28898299) else (q == 29077142))) else (if q < 29359888 then (q == 29181045) else (if q < 29420148 then (q == 29359888) else (q == 29420148)))) else (if q < 29662885 then (if q < 29511574 then (q == 29494148) else (if q < 29554408 then (q == 29511574) else (q == 29554408))) else (if q < 29853903 then (if q < 29837154 then (q == 29662885) else (q == 29837154)) else (if q < 30167683 then (q == 29853903) else (q == 30167683)))))) else (if q < 33494086 then (if q < 31436757 then (if q < 31285071 then (if q < 30628962 then (q == 30410420) else (if q < 30959491 then (q == 30628962) else (q == 30959491))) else (if q < 31301820 then (q == 31285071) else (if q < 31376497 then (q == 31301820) else (q == 31376497)))) else (if q < 32032606 then (if q < 31611737 then (q == 31436757) else (if q < 31615600 then (q == 31611737) else (q == 31615600))) else (if q < 33059654 then (if q < 32049355 then (q == 32032606) else (q == 32049355)) else (if q < 33342400 then (q == 33059654) else (q == 33342400))))) else (if q < 35537852 then (if q < 34089935 then (if q < 33672929 then (q == 33494086) else (if q < 33807189 then (q == 33672929) else (q == 33807189))) else (if q < 34150195 then (q == 34089935) else (if q < 34942003 then (q == 34150195) else (q == 34942003)))) else (if q < 36345647 then (if q < 35598112 then (q == 35537852) else (if q < 35689538 then (q == 35598112) else (q == 35689538))) else (if q < 38402976 then (if q < 37655441 then (q == 36345647) else (q == 37655441)) else (if q < 39850893 then (q == 38402976) else (q == 39850893))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up6 : scan (rejectedDemand queries 141896740 22659935 hit6) (upCost.drop 0) 6 56326649 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk0 : scan (hit6) (downCost.drop 2) 5 39850893 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk1 : scan (hit6) (downCost.drop 3) 4 36858540 2992353 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk2 : scan (hit6) (downCost.drop 6) 3 33106752 6744141 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk3 : scan (hit6) (downCost.drop 6) 2 25326485 14524408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk4 : scan (hit6) (downCost.drop 5) 3 33106752 6744141 = false := by
  change scan (hit6) (7780267 :: downCost.drop 6) 3 33106752 6744141 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 6) 3 33106752 6744141
    (by decide) (by decide) down6Chunk2 down6Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk5 : scan (hit6) (downCost.drop 5) 2 25585238 14265655 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk6 : scan (hit6) (downCost.drop 4) 3 33106752 6744141 = false := by
  change scan (hit6) (7521514 :: downCost.drop 5) 3 33106752 6744141 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 5) 3 33106752 6744141
    (by decide) (by decide) down6Chunk4 down6Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk7 : scan (hit6) (downCost.drop 4) 2 27309739 12541154 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk8 : scan (hit6) (downCost.drop 3) 3 33106752 6744141 = false := by
  change scan (hit6) (5797013 :: downCost.drop 4) 3 33106752 6744141 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 4) 3 33106752 6744141
    (by decide) (by decide) down6Chunk6 down6Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk9 : scan (hit6) (downCost.drop 2) 4 36858540 2992353 = false := by
  change scan (hit6) (3751788 :: downCost.drop 3) 4 36858540 2992353 = false
  exact scan_reassemble (hit6) 3751788 (downCost.drop 3) 4 36858540 2992353
    (by decide) (by decide) down6Chunk1 down6Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk10 : scan (hit6) (downCost.drop 1) 5 39850893 0 = false := by
  change scan (hit6) (2992353 :: downCost.drop 2) 5 39850893 0 = false
  exact scan_reassemble (hit6) 2992353 (downCost.drop 2) 5 39850893 0
    (by decide) (by decide) down6Chunk0 down6Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk11 : scan (hit6) (downCost.drop 4) 4 37253626 2597267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk12 : scan (hit6) (downCost.drop 4) 3 31456613 8394280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk13 : scan (hit6) (downCost.drop 3) 4 37253626 2597267 = false := by
  change scan (hit6) (5797013 :: downCost.drop 4) 4 37253626 2597267 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 4) 4 37253626 2597267
    (by decide) (by decide) down6Chunk11 down6Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk14 : scan (hit6) (downCost.drop 6) 3 33501838 6349055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk15 : scan (hit6) (downCost.drop 6) 2 25721571 14129322 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk16 : scan (hit6) (downCost.drop 5) 3 33501838 6349055 = false := by
  change scan (hit6) (7780267 :: downCost.drop 6) 3 33501838 6349055 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 6) 3 33501838 6349055
    (by decide) (by decide) down6Chunk14 down6Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk17 : scan (hit6) (downCost.drop 5) 2 25980324 13870569 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk18 : scan (hit6) (downCost.drop 4) 3 33501838 6349055 = false := by
  change scan (hit6) (7521514 :: downCost.drop 5) 3 33501838 6349055 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 5) 3 33501838 6349055
    (by decide) (by decide) down6Chunk16 down6Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk19 : scan (hit6) (downCost.drop 6) 2 27704825 12146068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk20 : scan (hit6) (downCost.drop 6) 1 19924558 19926335 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk21 : scan (hit6) (downCost.drop 5) 2 27704825 12146068 = false := by
  change scan (hit6) (7780267 :: downCost.drop 6) 2 27704825 12146068 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 6) 2 27704825 12146068
    (by decide) (by decide) down6Chunk19 down6Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk22 : scan (hit6) (downCost.drop 5) 1 20183311 19667582 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk23 : scan (hit6) (downCost.drop 4) 2 27704825 12146068 = false := by
  change scan (hit6) (7521514 :: downCost.drop 5) 2 27704825 12146068 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 5) 2 27704825 12146068
    (by decide) (by decide) down6Chunk21 down6Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk24 : scan (hit6) (downCost.drop 3) 3 33501838 6349055 = false := by
  change scan (hit6) (5797013 :: downCost.drop 4) 3 33501838 6349055 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 4) 3 33501838 6349055
    (by decide) (by decide) down6Chunk18 down6Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk25 : scan (hit6) (downCost.drop 2) 4 37253626 2597267 = false := by
  change scan (hit6) (3751788 :: downCost.drop 3) 4 37253626 2597267 = false
  exact scan_reassemble (hit6) 3751788 (downCost.drop 3) 4 37253626 2597267
    (by decide) (by decide) down6Chunk13 down6Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk26 : scan (hit6) (downCost.drop 7) 3 34261273 5589620 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk27 : scan (hit6) (downCost.drop 7) 2 25986629 13864264 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk28 : scan (hit6) (downCost.drop 6) 3 34261273 5589620 = false := by
  change scan (hit6) (8274644 :: downCost.drop 7) 3 34261273 5589620 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 7) 3 34261273 5589620
    (by decide) (by decide) down6Chunk26 down6Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk29 : scan (hit6) (downCost.drop 6) 2 26481006 13369887 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk30 : scan (hit6) (downCost.drop 5) 3 34261273 5589620 = false := by
  change scan (hit6) (7780267 :: downCost.drop 6) 3 34261273 5589620 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 6) 3 34261273 5589620
    (by decide) (by decide) down6Chunk28 down6Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk31 : scan (hit6) (downCost.drop 5) 2 26739759 13111134 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk32 : scan (hit6) (downCost.drop 4) 3 34261273 5589620 = false := by
  change scan (hit6) (7521514 :: downCost.drop 5) 3 34261273 5589620 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 5) 3 34261273 5589620
    (by decide) (by decide) down6Chunk30 down6Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk33 : scan (hit6) (downCost.drop 13) 2 28464260 11386633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk34 : scan (hit6) (downCost.drop 13) 1 17349715 22501178 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk35 : scan (hit6) (downCost.drop 12) 2 28464260 11386633 = false := by
  change scan (hit6) (11114545 :: downCost.drop 13) 2 28464260 11386633 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 13) 2 28464260 11386633
    (by decide) (by decide) down6Chunk33 down6Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk36 : scan (hit6) (downCost.drop 12) 1 17649234 22201659 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk37 : scan (hit6) (downCost.drop 11) 2 28464260 11386633 = false := by
  change scan (hit6) (10815026 :: downCost.drop 12) 2 28464260 11386633 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 12) 2 28464260 11386633
    (by decide) (by decide) down6Chunk35 down6Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk38 : scan (hit6) (downCost.drop 11) 1 18140687 21710206 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk39 : scan (hit6) (downCost.drop 10) 2 28464260 11386633 = false := by
  change scan (hit6) (10323573 :: downCost.drop 11) 2 28464260 11386633 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 11) 2 28464260 11386633
    (by decide) (by decide) down6Chunk37 down6Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk40 : scan (hit6) (downCost.drop 10) 1 18686023 21164870 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk41 : scan (hit6) (downCost.drop 9) 2 28464260 11386633 = false := by
  change scan (hit6) (9778237 :: downCost.drop 10) 2 28464260 11386633 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 10) 2 28464260 11386633
    (by decide) (by decide) down6Chunk39 down6Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk42 : scan (hit6) (downCost.drop 9) 1 18880429 20970464 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk43 : scan (hit6) (downCost.drop 8) 2 28464260 11386633 = false := by
  change scan (hit6) (9583831 :: downCost.drop 9) 2 28464260 11386633 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 9) 2 28464260 11386633
    (by decide) (by decide) down6Chunk41 down6Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk44 : scan (hit6) (downCost.drop 8) 1 19953680 19897213 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk45 : scan (hit6) (downCost.drop 7) 2 28464260 11386633 = false := by
  change scan (hit6) (8510580 :: downCost.drop 8) 2 28464260 11386633 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 8) 2 28464260 11386633
    (by decide) (by decide) down6Chunk43 down6Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk46 : scan (hit6) (downCost.drop 7) 1 20189616 19661277 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk47 : scan (hit6) (downCost.drop 6) 2 28464260 11386633 = false := by
  change scan (hit6) (8274644 :: downCost.drop 7) 2 28464260 11386633 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 7) 2 28464260 11386633
    (by decide) (by decide) down6Chunk45 down6Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk48 : scan (hit6) (downCost.drop 6) 1 20683993 19166900 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk49 : scan (hit6) (downCost.drop 5) 2 28464260 11386633 = false := by
  change scan (hit6) (7780267 :: downCost.drop 6) 2 28464260 11386633 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 6) 2 28464260 11386633
    (by decide) (by decide) down6Chunk47 down6Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk50 : scan (hit6) (downCost.drop 5) 1 20942746 18908147 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk51 : scan (hit6) (downCost.drop 4) 2 28464260 11386633 = false := by
  change scan (hit6) (7521514 :: downCost.drop 5) 2 28464260 11386633 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 5) 2 28464260 11386633
    (by decide) (by decide) down6Chunk49 down6Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk52 : scan (hit6) (downCost.drop 3) 3 34261273 5589620 = false := by
  change scan (hit6) (5797013 :: downCost.drop 4) 3 34261273 5589620 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 4) 3 34261273 5589620
    (by decide) (by decide) down6Chunk32 down6Chunk51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk53 : scan (hit6) (downCost.drop 13) 2 30509485 9341408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk54 : scan (hit6) (downCost.drop 13) 1 19394940 20455953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk55 : scan (hit6) (downCost.drop 12) 2 30509485 9341408 = false := by
  change scan (hit6) (11114545 :: downCost.drop 13) 2 30509485 9341408 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 13) 2 30509485 9341408
    (by decide) (by decide) down6Chunk53 down6Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk56 : scan (hit6) (downCost.drop 12) 1 19694459 20156434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk57 : scan (hit6) (downCost.drop 11) 2 30509485 9341408 = false := by
  change scan (hit6) (10815026 :: downCost.drop 12) 2 30509485 9341408 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 12) 2 30509485 9341408
    (by decide) (by decide) down6Chunk55 down6Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk58 : scan (hit6) (downCost.drop 11) 1 20185912 19664981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk59 : scan (hit6) (downCost.drop 10) 2 30509485 9341408 = false := by
  change scan (hit6) (10323573 :: downCost.drop 11) 2 30509485 9341408 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 11) 2 30509485 9341408
    (by decide) (by decide) down6Chunk57 down6Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk60 : scan (hit6) (downCost.drop 10) 1 20731248 19119645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk61 : scan (hit6) (downCost.drop 9) 2 30509485 9341408 = false := by
  change scan (hit6) (9778237 :: downCost.drop 10) 2 30509485 9341408 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 10) 2 30509485 9341408
    (by decide) (by decide) down6Chunk59 down6Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk62 : scan (hit6) (downCost.drop 9) 1 20925654 18925239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk63 : scan (hit6) (downCost.drop 8) 2 30509485 9341408 = false := by
  change scan (hit6) (9583831 :: downCost.drop 9) 2 30509485 9341408 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 9) 2 30509485 9341408
    (by decide) (by decide) down6Chunk61 down6Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk64 : scan (hit6) (downCost.drop 8) 1 21998905 17851988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk65 : scan (hit6) (downCost.drop 7) 2 30509485 9341408 = false := by
  change scan (hit6) (8510580 :: downCost.drop 8) 2 30509485 9341408 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 8) 2 30509485 9341408
    (by decide) (by decide) down6Chunk63 down6Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk66 : scan (hit6) (downCost.drop 7) 1 22234841 17616052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk67 : scan (hit6) (downCost.drop 6) 2 30509485 9341408 = false := by
  change scan (hit6) (8274644 :: downCost.drop 7) 2 30509485 9341408 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 7) 2 30509485 9341408
    (by decide) (by decide) down6Chunk65 down6Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk68 : scan (hit6) (downCost.drop 6) 1 22729218 17121675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk69 : scan (hit6) (downCost.drop 5) 2 30509485 9341408 = false := by
  change scan (hit6) (7780267 :: downCost.drop 6) 2 30509485 9341408 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 6) 2 30509485 9341408
    (by decide) (by decide) down6Chunk67 down6Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk70 : scan (hit6) (downCost.drop 5) 1 22987971 16862922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk71 : scan (hit6) (downCost.drop 4) 2 30509485 9341408 = false := by
  change scan (hit6) (7521514 :: downCost.drop 5) 2 30509485 9341408 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 5) 2 30509485 9341408
    (by decide) (by decide) down6Chunk69 down6Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk72 : scan (hit6) (downCost.drop 4) 1 24712472 15138421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk73 : scan (hit6) (downCost.drop 3) 2 30509485 9341408 = false := by
  change scan (hit6) (5797013 :: downCost.drop 4) 2 30509485 9341408 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 4) 2 30509485 9341408
    (by decide) (by decide) down6Chunk71 down6Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk74 : scan (hit6) (downCost.drop 2) 3 34261273 5589620 = false := by
  change scan (hit6) (3751788 :: downCost.drop 3) 3 34261273 5589620 = false
  exact scan_reassemble (hit6) 3751788 (downCost.drop 3) 3 34261273 5589620
    (by decide) (by decide) down6Chunk52 down6Chunk73

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk75 : scan (hit6) (downCost.drop 1) 4 37253626 2597267 = false := by
  change scan (hit6) (2992353 :: downCost.drop 2) 4 37253626 2597267 = false
  exact scan_reassemble (hit6) 2992353 (downCost.drop 2) 4 37253626 2597267
    (by decide) (by decide) down6Chunk25 down6Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6 : scan (hit6) (downCost.drop 0) 5 39850893 0 = false := by
  change scan (hit6) (2597267 :: downCost.drop 1) 5 39850893 0 = false
  exact scan_reassemble (hit6) 2597267 (downCost.drop 1) 5 39850893 0
    (by decide) (by decide) down6Chunk10 down6Chunk75

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row6 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=5) (cy : y.card=6) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 141896740 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 141896740 78986584 5 6 22659935 39135691 downCost upCost queries hit6 downOrder upOrder qBound
  · exact floor ([2597267,2992353,3751788,5797013,7521514] : List ℕ).toFinset downCost.toFinset 5 7521514 22659935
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=6 := by omega
  exact row6 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1.H3 := SparseExchangePoints.answer
