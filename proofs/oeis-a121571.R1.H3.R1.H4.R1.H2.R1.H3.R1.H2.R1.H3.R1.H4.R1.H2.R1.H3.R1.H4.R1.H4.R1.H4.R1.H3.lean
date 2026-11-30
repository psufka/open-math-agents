import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1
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



private def downCost : List ℕ := [9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 149705125+71178199 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 36433604 then (if q < 33494178 then (if q < 32028835 then (if q < 31551569 then (if q < 31372726 then (if q < 31144034 then (if q < 30955720 then (q == 30938971) else (q == 30955720)) else (if q < 31181708 then (q == 31144034) else (if q < 31234372 then (q == 31181708) else (q == 31234372)))) else (if q < 31426780 then (if q < 31376589 then (q == 31372726) else (q == 31376589)) else (if q < 31443529 then (q == 31426780) else (if q < 31512237 then (q == 31443529) else (q == 31512237))))) else (if q < 31837817 then (if q < 31686506 then (if q < 31611829 then (q == 31551569) else (q == 31611829)) else (if q < 31703255 then (q == 31686506) else (if q < 31794983 then (q == 31703255) else (q == 31794983)))) else (if q < 31890481 then (if q < 31854566 then (q == 31837817) else (if q < 31855243 then (q == 31854566) else (q == 31855243))) else (if q < 31929243 then (q == 31890481) else (if q < 31989503 then (q == 31929243) else (q == 31989503)))))) else (if q < 32602101 then (if q < 32288998 then (if q < 32137312 then (if q < 32099638 then (q == 32028835) else (q == 32099638)) else (if q < 32168346 then (q == 32137312) else (if q < 32272249 then (q == 32168346) else (q == 32272249)))) else (if q < 32451092 then (if q < 32359364 then (q == 32288998) else (q == 32359364)) else (if q < 32467841 then (q == 32451092) else (if q < 32585352 then (q == 32467841) else (q == 32585352))))) else (if q < 32945107 then (if q < 32760442 then (if q < 32602778 then (q == 32602101) else (q == 32602778)) else (if q < 32820643 then (q == 32760442) else (if q < 32884847 then (q == 32820643) else (q == 32884847)))) else (if q < 33201363 then (if q < 33134423 then (q == 32945107) else (if q < 33151172 then (q == 33134423) else (q == 33151172))) else (if q < 33433918 then (q == 33201363) else (if q < 33476752 then (q == 33433918) else (q == 33476752))))))) else (if q < 34702941 then (if q < 34046832 then (if q < 33772830 then (if q < 33628438 then (if q < 33568178 then (q == 33494178) else (q == 33568178)) else (if q < 33720166 then (q == 33628438) else (if q < 33736915 then (q == 33720166) else (q == 33736915)))) else (if q < 33857472 then (if q < 33807281 then (q == 33772830) else (q == 33807281)) else (if q < 33895146 then (q == 33857472) else (if q < 33911184 then (q == 33895146) else (q == 33911184))))) else (if q < 34241713 then (if q < 34090027 then (if q < 34050695 then (q == 34046832) else (q == 34050695)) else (if q < 34224287 then (q == 34090027) else (if q < 34225675 then (q == 34224287) else (q == 34225675)))) else (if q < 34467701 then (if q < 34332764 then (q == 34241713) else (if q < 34393024 then (q == 34332764) else (q == 34393024))) else (if q < 34484450 then (q == 34467701) else (if q < 34642681 then (q == 34484450) else (q == 34642681)))))) else (if q < 35777495 then (if q < 35494749 then (if q < 35191752 then (if q < 35140559 then (q == 34702941) else (q == 35140559)) else (if q < 35252012 then (q == 35191752) else (if q < 35359101 then (q == 35252012) else (q == 35359101)))) else (if q < 35685767 then (if q < 35534081 then (q == 35494749) else (if q < 35669018 then (q == 35534081) else (q == 35669018))) else (if q < 35689630 then (q == 35685767) else (if q < 35739821 then (q == 35689630) else (q == 35739821))))) else (if q < 36106636 then (if q < 35864610 then (if q < 35847861 then (q == 35777495) else (q == 35847861)) else (if q < 35999547 then (q == 35864610) else (if q < 36090598 then (q == 35999547) else (q == 36090598)))) else (if q < 36242284 then (if q < 36108024 then (q == 36106636) else (if q < 36150858 then (q == 36108024) else (q == 36150858))) else (if q < 36281616 then (q == 36242284) else (if q < 36341876 then (q == 36281616) else (q == 36341876)))))))) else (if q < 40403639 then (if q < 38163965 then (if q < 37416430 then (if q < 36898393 then (if q < 36525030 then (if q < 36450353 then (q == 36433604) else (q == 36450353)) else (if q < 36585290 then (q == 36525030) else (if q < 36764133 then (q == 36585290) else (q == 36764133)))) else (if q < 37133684 then (if q < 37116935 then (q == 36898393) else (q == 37116935)) else (if q < 37181139 then (q == 37133684) else (if q < 37197888 then (q == 37181139) else (q == 37197888))))) else (if q < 37789793 then (if q < 37729533 then (if q < 37447464 then (q == 37416430) else (q == 37447464)) else (if q < 37730210 then (q == 37729533) else (if q < 37746959 then (q == 37730210) else (q == 37746959)))) else (if q < 37972947 then (if q < 37864470 then (q == 37789793) else (if q < 37881219 then (q == 37864470) else (q == 37881219))) else (if q < 38033207 then (q == 37972947) else (if q < 38072539 then (q == 38033207) else (q == 38072539)))))) else (if q < 39174264 then (if q < 38629056 then (if q < 38224225 then (if q < 38208187 then (q == 38163965) else (q == 38208187)) else (if q < 38403068 then (q == 38224225) else (if q < 38537328 then (q == 38403068) else (q == 38537328)))) else (if q < 38780742 then (if q < 38645805 then (q == 38629056) else (q == 38645805)) else (if q < 38820074 then (q == 38780742) else (if q < 38955722 then (q == 38820074) else (q == 38955722))))) else (if q < 39847122 then (if q < 39611882 then (if q < 39504793 then (q == 39174264) else (q == 39504793)) else (if q < 39672142 then (q == 39611882) else (if q < 39830373 then (q == 39672142) else (q == 39830373)))) else (if q < 40090536 then (if q < 39921799 then (q == 39847122) else (if q < 39982059 then (q == 39921799) else (q == 39982059))) else (if q < 40160902 then (q == 40090536) else (if q < 40267991 then (q == 40160902) else (q == 40267991))))))) else (if q < 42942097 then (if q < 41712722 then (if q < 40746645 then (if q < 40577908 then (if q < 40419677 then (q == 40403639) else (q == 40419677)) else (if q < 40594657 then (q == 40577908) else (if q < 40686385 then (q == 40594657) else (q == 40686385)))) else (if q < 41369716 then (if q < 40838071 then (q == 40746645) else (q == 40838071)) else (if q < 41429976 then (q == 41369716) else (if q < 41494180 then (q == 41429976) else (q == 41494180))))) else (if q < 42177511 then (if q < 42025825 then (if q < 41729471 then (q == 41712722) else (q == 41729471)) else (if q < 42042574 then (q == 42025825) else (if q < 42043251 then (q == 42042574) else (q == 42043251)))) else (if q < 42385580 then (if q < 42285988 then (q == 42177511) else (if q < 42325320 then (q == 42285988) else (q == 42325320))) else (if q < 42460257 then (q == 42385580) else (if q < 42477006 then (q == 42460257) else (q == 42477006)))))) else (if q < 45682757 then (if q < 44083154 then (if q < 43487305 then (if q < 43133115 then (q == 42942097) else (q == 43133115)) else (if q < 43908174 then (q == 43487305) else (if q < 43924923 then (q == 43908174) else (q == 43924923)))) else (if q < 44581032 then (if q < 44143414 then (q == 44083154) else (if q < 44234840 then (q == 44143414) else (q == 44234840))) else (if q < 44890949 then (q == 44581032) else (if q < 44999426 then (q == 44890949) else (q == 44999426))))) else (if q < 46638361 then (if q < 46025763 then (if q < 45965503 then (q == 45682757) else (q == 45965503)) else (if q < 46338866 then (q == 46025763) else (if q < 46621612 then (q == 46338866) else (q == 46621612)))) else (if q < 48396195 then (if q < 46773298 then (q == 46638361) else (if q < 48221215 then (q == 46773298) else (q == 48221215))) else (if q < 50278544 then (q == 48396195) else (if q < 50934653 then (q == 50278544) else (q == 50934653)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 149705125 30916836 hit4) (upCost.drop 0) 4 40261363 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 23) 3 50934653 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 23) 2 36962772 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 22) 3 50934653 0 = false := by
  change scan (hit4) (13971881 :: downCost.drop 23) 3 50934653 0 = false
  exact scan_reassemble (hit4) 13971881 (downCost.drop 23) 3 50934653 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 22) 2 36984691 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 21) 3 50934653 0 = false := by
  change scan (hit4) (13949962 :: downCost.drop 22) 3 50934653 0 = false
  exact scan_reassemble (hit4) 13949962 (downCost.drop 22) 3 50934653 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 21) 2 36997135 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 20) 3 50934653 0 = false := by
  change scan (hit4) (13937518 :: downCost.drop 21) 3 50934653 0 = false
  exact scan_reassemble (hit4) 13937518 (downCost.drop 21) 3 50934653 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 20) 2 37041101 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 19) 3 50934653 0 = false := by
  change scan (hit4) (13893552 :: downCost.drop 20) 3 50934653 0 = false
  exact scan_reassemble (hit4) 13893552 (downCost.drop 20) 3 50934653 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 19) 2 37076552 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 18) 3 50934653 0 = false := by
  change scan (hit4) (13858101 :: downCost.drop 19) 3 50934653 0 = false
  exact scan_reassemble (hit4) 13858101 (downCost.drop 19) 3 50934653 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 18) 2 37140235 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 17) 3 50934653 0 = false := by
  change scan (hit4) (13794418 :: downCost.drop 18) 3 50934653 0 = false
  exact scan_reassemble (hit4) 13794418 (downCost.drop 18) 3 50934653 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 17) 2 37247681 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 16) 3 50934653 0 = false := by
  change scan (hit4) (13686972 :: downCost.drop 17) 3 50934653 0 = false
  exact scan_reassemble (hit4) 13686972 (downCost.drop 17) 3 50934653 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 16) 2 37312394 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 15) 3 50934653 0 = false := by
  change scan (hit4) (13622259 :: downCost.drop 16) 3 50934653 0 = false
  exact scan_reassemble (hit4) 13622259 (downCost.drop 16) 3 50934653 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 15) 2 37347771 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 14) 3 50934653 0 = false := by
  change scan (hit4) (13586882 :: downCost.drop 15) 3 50934653 0 = false
  exact scan_reassemble (hit4) 13586882 (downCost.drop 15) 3 50934653 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 14) 2 37424974 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 13) 3 50934653 0 = false := by
  change scan (hit4) (13509679 :: downCost.drop 14) 3 50934653 0 = false
  exact scan_reassemble (hit4) 13509679 (downCost.drop 14) 3 50934653 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 13) 2 37466968 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 12) 3 50934653 0 = false := by
  change scan (hit4) (13467685 :: downCost.drop 13) 3 50934653 0 = false
  exact scan_reassemble (hit4) 13467685 (downCost.drop 13) 3 50934653 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 12) 2 37558173 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 11) 3 50934653 0 = false := by
  change scan (hit4) (13376480 :: downCost.drop 12) 3 50934653 0 = false
  exact scan_reassemble (hit4) 13376480 (downCost.drop 12) 3 50934653 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 11) 2 37962745 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 10) 3 50934653 0 = false := by
  change scan (hit4) (12971908 :: downCost.drop 11) 3 50934653 0 = false
  exact scan_reassemble (hit4) 12971908 (downCost.drop 11) 3 50934653 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 10) 2 38105892 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 9) 3 50934653 0 = false := by
  change scan (hit4) (12828761 :: downCost.drop 10) 3 50934653 0 = false
  exact scan_reassemble (hit4) 12828761 (downCost.drop 10) 3 50934653 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 9) 2 38346623 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 8) 3 50934653 0 = false := by
  change scan (hit4) (12588030 :: downCost.drop 9) 3 50934653 0 = false
  exact scan_reassemble (hit4) 12588030 (downCost.drop 9) 3 50934653 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 8) 2 38434230 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 7) 3 50934653 0 = false := by
  change scan (hit4) (12500423 :: downCost.drop 8) 3 50934653 0 = false
  exact scan_reassemble (hit4) 12500423 (downCost.drop 8) 3 50934653 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 7) 2 38932494 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 6) 3 50934653 0 = false := by
  change scan (hit4) (12002159 :: downCost.drop 7) 3 50934653 0 = false
  exact scan_reassemble (hit4) 12002159 (downCost.drop 7) 3 50934653 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 6) 2 39044999 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 5) 3 50934653 0 = false := by
  change scan (hit4) (11889654 :: downCost.drop 6) 3 50934653 0 = false
  exact scan_reassemble (hit4) 11889654 (downCost.drop 6) 3 50934653 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 5) 2 39410364 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 4) 3 50934653 0 = false := by
  change scan (hit4) (11524289 :: downCost.drop 5) 3 50934653 0 = false
  exact scan_reassemble (hit4) 11524289 (downCost.drop 5) 3 50934653 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 4) 2 39820108 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 3) 3 50934653 0 = false := by
  change scan (hit4) (11114545 :: downCost.drop 4) 3 50934653 0 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 4) 3 50934653 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 4) 2 40119627 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 4) 1 29005082 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 3) 2 40119627 10815026 = false := by
  change scan (hit4) (11114545 :: downCost.drop 4) 2 40119627 10815026 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 4) 2 40119627 10815026
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 2) 3 50934653 0 = false := by
  change scan (hit4) (10815026 :: downCost.drop 3) 3 50934653 0 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 3) 3 50934653 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 4) 2 40611080 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 4) 1 29496535 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 3) 2 40611080 10323573 = false := by
  change scan (hit4) (11114545 :: downCost.drop 4) 2 40611080 10323573 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 4) 2 40611080 10323573
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 3) 1 29796054 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 2) 2 40611080 10323573 = false := by
  change scan (hit4) (10815026 :: downCost.drop 3) 2 40611080 10323573 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 3) 2 40611080 10323573
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 1) 3 50934653 0 = false := by
  change scan (hit4) (10323573 :: downCost.drop 2) 3 50934653 0 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 2) 3 50934653 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 4) 2 41156416 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 4) 1 30041871 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 3) 2 41156416 9778237 = false := by
  change scan (hit4) (11114545 :: downCost.drop 4) 2 41156416 9778237 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 4) 2 41156416 9778237
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 3) 1 30341390 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 2) 2 41156416 9778237 = false := by
  change scan (hit4) (10815026 :: downCost.drop 3) 2 41156416 9778237 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 3) 2 41156416 9778237
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 2) 1 30832843 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 1) 2 41156416 9778237 = false := by
  change scan (hit4) (10323573 :: downCost.drop 2) 2 41156416 9778237 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 2) 2 41156416 9778237
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 50934653 0 = false := by
  change scan (hit4) (9778237 :: downCost.drop 1) 3 50934653 0 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 1) 3 50934653 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 149705125 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 149705125 71178199 3 4 30916836 20243546 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([9778237,10323573,10815026] : List ℕ).toFinset downCost.toFinset 3 10815026 30916836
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H3 := SparseExchangePoints.answer
