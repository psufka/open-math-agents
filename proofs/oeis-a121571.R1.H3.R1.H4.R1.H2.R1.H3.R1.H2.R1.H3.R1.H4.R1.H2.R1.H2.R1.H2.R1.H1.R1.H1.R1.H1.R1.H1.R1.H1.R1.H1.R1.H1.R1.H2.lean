import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

import Mathlib.Tactic.Eval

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
private def hit3 (q : ℕ) : Bool := (if q < 30068827 then (if q < 22891006 then (if q < 19258678 then (if q < 17599964 then (if q < 16789559 then (if q < 16507490 then (if q < 16315313 then (if q < 16193710 then (if q < 16176961 then (q == 16176959) else (q == 16176961)) else (if q < 16285077 then (q == 16193710) else (q == 16285077))) else (if q < 16494156 then (if q < 16386116 then (q == 16315313) else (q == 16386116)) else (if q < 16502934 then (q == 16494156) else (q == 16502934)))) else (if q < 16645842 then (if q < 16614579 then (if q < 16587576 then (q == 16507490) else (q == 16587576)) else (if q < 16643183 then (q == 16614579) else (q == 16643183))) else (if q < 16703471 then (if q < 16648454 then (q == 16645842) else (q == 16648454)) else (if q < 16763731 then (q == 16703471) else (q == 16763731))))) else (if q < 16943855 then (if q < 16886597 then (if q < 16849819 then (if q < 16803506 then (q == 16789559) else (q == 16803506)) else (if q < 16876915 then (q == 16849819) else (q == 16876915))) else (if q < 16927106 then (if q < 16924496 then (q == 16886597) else (q == 16924496)) else (if q < 16941245 then (q == 16927106) else (q == 16941245)))) else (if q < 17376329 then (if q < 17201349 then (if q < 17120714 then (q == 16943855) else (q == 17120714)) else (if q < 17359580 then (q == 17201349) else (q == 17359580))) else (if q < 17511266 then (if q < 17395989 then (q == 17376329) else (q == 17395989)) else (if q < 17553653 then (q == 17511266) else (if q < 17597354 then (q == 17553653) else (q == 17597354))))))) else (if q < 18510765 then (if q < 18146425 then (if q < 17921856 then (if q < 17815894 then (if q < 17763230 then (q == 17599964) else (q == 17763230)) else (if q < 17815896 then (q == 17815894) else (q == 17815896))) else (if q < 18093759 then (if q < 17982116 then (q == 17921856) else (q == 17982116)) else (if q < 18143950 then (q == 18093759) else (q == 18143950)))) else (if q < 18376505 then (if q < 18342406 then (if q < 18260768 then (q == 18146425) else (q == 18260768)) else (if q < 18372413 then (q == 18342406) else (q == 18372413))) else (if q < 18399122 then (if q < 18389162 then (q == 18376505) else (q == 18389162)) else (if q < 18402666 then (q == 18399122) else (if q < 18469925 then (q == 18402666) else (q == 18469925)))))) else (if q < 18843906 then (if q < 18577965 then (if q < 18563431 then (if q < 18525532 then (q == 18510765) else (q == 18525532)) else (if q < 18566041 then (q == 18563431) else (q == 18566041))) else (if q < 18729651 then (if q < 18671908 then (q == 18577965) else (q == 18671908)) else (if q < 18732168 then (q == 18729651) else (q == 18732168)))) else (if q < 18994504 then (if q < 18934244 then (if q < 18878548 then (q == 18843906) else (q == 18878548)) else (if q < 18959183 then (q == 18934244) else (q == 18959183))) else (if q < 19045271 then (if q < 18998515 then (q == 18994504) else (q == 18998515)) else (if q < 19150201 then (q == 19045271) else (if q < 19241929 then (q == 19150201) else (q == 19241929)))))))) else (if q < 21102600 then (if q < 20283366 then (if q < 19820559 then (if q < 19482313 then (if q < 19411510 then (if q < 19328017 then (q == 19258678) else (q == 19328017)) else (if q < 19479703 then (q == 19411510) else (q == 19479703))) else (if q < 19742039 then (if q < 19590353 then (q == 19482313) else (q == 19590353)) else (if q < 19782885 then (q == 19742039) else (q == 19782885)))) else (if q < 20011348 then (if q < 19899703 then (if q < 19847039 then (q == 19820559) else (q == 19847039)) else (if q < 19914787 then (q == 19899703) else (q == 19914787))) else (if q < 20151088 then (if q < 20134339 then (q == 20011348) else (q == 20134339)) else (if q < 20177568 then (q == 20151088) else (if q < 20227759 then (q == 20177568) else (q == 20227759)))))) else (if q < 20628354 then (if q < 20490002 then (if q < 20460314 then (if q < 20429742 then (q == 20283366) else (q == 20429742)) else (if q < 20476668 then (q == 20460314) else (q == 20476668))) else (if q < 20594574 then (if q < 20568094 then (q == 20490002) else (q == 20568094)) else (if q < 20598118 then (q == 20594574) else (q == 20598118)))) else (if q < 20901235 then (if q < 20859427 then (if q < 20807197 then (q == 20628354) else (q == 20807197)) else (if q < 20880864 then (q == 20859427) else (q == 20880864))) else (if q < 20961495 then (if q < 20927620 then (q == 20901235) else (q == 20927620)) else (if q < 21016512 then (q == 20961495) else (if q < 21085851 then (q == 21016512) else (q == 21085851))))))) else (if q < 22128937 then (if q < 21606962 then (if q < 21240147 then (if q < 21224203 then (if q < 21189956 then (q == 21102600) else (q == 21189956)) else (if q < 21237537 then (q == 21224203) else (q == 21237537))) else (if q < 21472702 then (if q < 21378501 then (q == 21240147) else (q == 21378501)) else (if q < 21557344 then (q == 21472702) else (q == 21557344)))) else (if q < 21866694 then (if q < 21709030 then (if q < 21672621 then (q == 21606962) else (q == 21672621)) else (if q < 21773274 then (q == 21709030) else (q == 21773274))) else (if q < 22016011 then (if q < 21904368 then (q == 21866694) else (q == 21904368)) else (if q < 22068677 then (q == 22016011) else (if q < 22076271 then (q == 22068677) else (q == 22076271)))))) else (if q < 22672120 then (if q < 22560477 then (if q < 22234897 then (if q < 22218148 then (q == 22128937) else (q == 22218148)) else (if q < 22359017 then (q == 22234897) else (q == 22359017))) else (if q < 22651903 then (if q < 22638698 then (q == 22560477) else (q == 22638698)) else (if q < 22655447 then (q == 22651903) else (q == 22655447)))) else (if q < 22724786 then (if q < 22689546 then (if q < 22685454 then (q == 22672120) else (q == 22685454)) else (if q < 22712163 then (q == 22689546) else (q == 22712163))) else (if q < 22826418 then (if q < 22823806 then (q == 22724786) else (q == 22823806)) else (if q < 22876472 then (q == 22826418) else (if q < 22879082 then (q == 22876472) else (q == 22879082))))))))) else (if q < 26638278 then (if q < 24864386 then (if q < 23857083 then (if q < 23308012 then (if q < 23106552 then (if q < 22968200 then (if q < 22916756 then (q == 22891006) else (q == 22916756)) else (if q < 22984949 then (q == 22968200) else (q == 22984949))) else (if q < 23230536 then (if q < 23156947 then (q == 23106552) else (q == 23156947)) else (if q < 23247285 then (q == 23230536) else (q == 23247285)))) else (if q < 23572865 then (if q < 23439693 then (if q < 23311556 then (q == 23308012) else (q == 23311556)) else (if q < 23554970 then (q == 23439693) else (q == 23554970))) else (if q < 23641058 then (if q < 23573953 then (q == 23572865) else (q == 23573953)) else (if q < 23664291 then (q == 23641058) else (if q < 23724551 then (q == 23664291) else (q == 23724551)))))) else (if q < 24442826 then (if q < 24133600 then (if q < 24099820 then (if q < 23903394 then (q == 23857083) else (q == 23903394)) else (if q < 24116851 then (q == 24099820) else (q == 24116851))) else (if q < 24320400 then (if q < 24160080 then (q == 24133600) else (q == 24160080)) else (if q < 24324389 then (q == 24320400) else (q == 24324389)))) else (if q < 24729449 then (if q < 24554469 then (if q < 24447380 then (q == 24442826) else (q == 24447380)) else (if q < 24607135 then (q == 24554469) else (q == 24607135))) else (if q < 24755929 then (if q < 24742783 then (q == 24729449) else (q == 24742783)) else (if q < 24773355 then (q == 24755929) else (if q < 24789709 then (q == 24773355) else (q == 24789709))))))) else (if q < 25755786 then (if q < 25193905 then (if q < 24907615 then (if q < 24881135 then (if q < 24869471 then (q == 24864386) else (q == 24869471)) else (if q < 24883747 then (q == 24881135) else (q == 24883747))) else (if q < 25172468 then (if q < 25112208 then (q == 24907615) else (q == 25112208)) else (if q < 25190361 then (q == 25172468) else (q == 25190361)))) else (if q < 25455214 then (if q < 25214276 then (if q < 25197527 then (q == 25193905) else (q == 25197527)) else (if q < 25398892 then (q == 25214276) else (q == 25398892))) else (if q < 25539856 then (if q < 25537244 then (q == 25455214) else (q == 25537244)) else (if q < 25631282 then (q == 25539856) else (if q < 25691542 then (q == 25631282) else (q == 25691542)))))) else (if q < 26217409 then (if q < 25920003 then (if q < 25785743 then (if q < 25768317 then (q == 25755786) else (q == 25768317)) else (if q < 25870385 then (q == 25785743) else (q == 25870385))) else (if q < 26200660 then (if q < 26086315 then (q == 25920003) else (q == 26086315)) else (if q < 26202749 then (q == 26200660) else (q == 26202749)))) else (if q < 26364969 then (if q < 26312303 then (if q < 26287391 then (q == 26217409) else (q == 26287391)) else (if q < 26329052 then (q == 26312303) else (q == 26329052))) else (if q < 26503321 then (if q < 26381718 then (q == 26364969) else (q == 26381718)) else (if q < 26531189 then (q == 26503321) else (if q < 26611798 then (q == 26531189) else (q == 26611798)))))))) else (if q < 28396112 then (if q < 27422205 then (if q < 26985161 then (if q < 26873518 then (if q < 26813258 then (if q < 26672058 then (q == 26638278) else (q == 26672058)) else (if q < 26836462 then (q == 26813258) else (q == 26836462))) else (if q < 26951739 then (if q < 26948195 then (q == 26873518) else (q == 26948195)) else (if q < 26964944 then (q == 26951739) else (q == 26964944)))) else (if q < 27213048 then (if q < 27079199 then (if q < 27037827 then (q == 26985161) else (q == 27037827)) else (if q < 27139459 then (q == 27079199) else (q == 27139459))) else (if q < 27267907 then (if q < 27229797 then (q == 27213048) else (q == 27229797)) else (if q < 27281241 then (q == 27267907) else (if q < 27419593 then (q == 27281241) else (q == 27419593)))))) else (if q < 27839595 then (if q < 27681931 then (if q < 27621053 then (if q < 27543577 then (q == 27422205) else (q == 27543577)) else (if q < 27650666 then (q == 27621053) else (q == 27650666))) else (if q < 27752734 then (if q < 27735308 then (q == 27681931) else (q == 27735308)) else (if q < 27825646 then (q == 27752734) else (q == 27825646)))) else (if q < 27960583 then (if q < 27886994 then (if q < 27885906 then (q == 27839595) else (q == 27885906)) else (if q < 27951238 then (q == 27886994) else (q == 27951238))) else (if q < 28169740 then (if q < 27977332 then (q == 27960583) else (q == 27977332)) else (if q < 28170124 then (q == 28169740) else (if q < 28369632 then (q == 28170124) else (q == 28369632))))))) else (if q < 29196788 then (if q < 28867510 then (if q < 28633441 then (if q < 28429892 then (if q < 28412861 then (q == 28396112) else (q == 28412861)) else (if q < 28587130 then (q == 28429892) else (q == 28587130))) else (if q < 28755867 then (if q < 28695607 then (q == 28633441) else (q == 28695607)) else (if q < 28851983 then (q == 28755867) else (q == 28851983)))) else (if q < 29068970 then (if q < 29025741 then (if q < 28920176 then (q == 28867510) else (q == 28920176)) else (if q < 29042490 then (q == 29025741) else (q == 29042490))) else (if q < 29177427 then (if q < 29129848 then (q == 29068970) else (q == 29129848)) else (if q < 29180039 then (q == 29177427) else (if q < 29182512 then (q == 29180039) else (q == 29182512)))))) else (if q < 29707995 then (if q < 29503402 then (if q < 29408500 then (if q < 29351716 then (q == 29196788) else (q == 29351716)) else (if q < 29425249 then (q == 29408500) else (q == 29425249))) else (if q < 29599518 then (if q < 29510568 then (q == 29503402) else (q == 29510568)) else (if q < 29617657 then (q == 29599518) else (q == 29617657)))) else (if q < 29877383 then (if q < 29792637 then (if q < 29768255 then (q == 29707995) else (q == 29768255)) else (if q < 29852897 then (q == 29792637) else (q == 29852897))) else (if q < 29944323 then (if q < 29927574 then (q == 29877383) else (q == 29927574)) else (if q < 30008567 then (q == 29944323) else (if q < 30035047 then (q == 30008567) else (q == 30035047)))))))))) else (if q < 39368047 then (if q < 34038738 then (if q < 32048349 then (if q < 31109550 then (if q < 30664676 then (if q < 30513701 then (if q < 30364104 then (if q < 30081358 then (q == 30068827) else (q == 30081358)) else (if q < 30453441 then (q == 30364104) else (q == 30453441))) else (if q < 30600432 then (if q < 30515790 then (q == 30513701) else (q == 30515790)) else (if q < 30625344 then (q == 30600432) else (q == 30625344)))) else (if q < 30908090 then (if q < 30816362 then (if q < 30678010 then (q == 30664676) else (q == 30678010)) else (if q < 30818974 then (q == 30816362) else (q == 30818974))) else (if q < 30951319 then (if q < 30924839 then (q == 30908090) else (q == 30924839)) else (if q < 31047435 then (q == 30951319) else (q == 31047435))))) else (if q < 31526089 then (if q < 31261236 then (if q < 31149503 then (if q < 31126299 then (q == 31109550) else (q == 31126299)) else (if q < 31187177 then (q == 31149503) else (q == 31187177))) else (if q < 31392240 then (if q < 31375491 then (q == 31261236) else (q == 31375491)) else (if q < 31465829 then (q == 31392240) else (q == 31465829)))) else (if q < 31735246 then (if q < 31580948 then (if q < 31566509 then (q == 31526089) else (q == 31566509)) else (if q < 31674986 then (q == 31580948) else (q == 31674986))) else (if q < 31934712 then (if q < 31843286 then (q == 31735246) else (q == 31843286)) else (if q < 31963707 then (q == 31934712) else (if q < 31994972 then (q == 31963707) else (q == 31994972))))))) else (if q < 33014426 then (if q < 32482781 then (if q < 32152636 then (if q < 32121938 then (if q < 32092376 then (q == 32048349) else (q == 32092376)) else (if q < 32138687 then (q == 32121938) else (q == 32138687))) else (if q < 32273624 then (if q < 32264279 then (q == 32152636) else (q == 32264279)) else (if q < 32331095 then (q == 32273624) else (q == 32331095)))) else (if q < 32709153 then (if q < 32590821 then (if q < 32547025 then (q == 32482781) else (q == 32547025)) else (if q < 32682673 then (q == 32590821) else (q == 32682673))) else (if q < 32900171 then (if q < 32748485 then (q == 32709153) else (q == 32748485)) else (if q < 32991899 then (q == 32900171) else (if q < 33008648 then (q == 32991899) else (q == 33008648)))))) else (if q < 33664757 then (if q < 33382629 then (if q < 33165024 then (if q < 33104764 then (q == 33014426) else (q == 33104764)) else (if q < 33338782 then (q == 33165024) else (q == 33338782))) else (if q < 33442889 then (if q < 33432820 then (q == 33382629) else (q == 33432820)) else (if q < 33493080 then (q == 33442889) else (q == 33493080)))) else (if q < 33859895 then (if q < 33725635 then (if q < 33721541 then (q == 33664757) else (q == 33721541)) else (if q < 33760873 then (q == 33725635) else (q == 33760873))) else (if q < 33930698 then (if q < 33912559 then (q == 33859895) else (q == 33912559)) else (if q < 34004287 then (q == 33930698) else (if q < 34021036 then (q == 34004287) else (q == 34021036)))))))) else (if q < 36405417 then (if q < 35422591 then (if q < 34473170 then (if q < 34240615 then (if q < 34105678 then (if q < 34088929 then (q == 34038738) else (q == 34088929)) else (if q < 34190424 then (q == 34105678) else (q == 34190424))) else (if q < 34321608 then (if q < 34304859 then (q == 34240615) else (q == 34304859)) else (if q < 34348088 then (q == 34321608) else (q == 34348088)))) else (if q < 34977717 then (if q < 34677145 then (if q < 34630834 then (q == 34473170) else (q == 34630834)) else (if q < 34766482 then (q == 34677145) else (q == 34766482))) else (if q < 35132015 then (if q < 35071755 then (q == 34977717) else (q == 35071755)) else (if q < 35221131 then (q == 35132015) else (if q < 35360476 then (q == 35221131) else (q == 35360476)))))) else (if q < 35917224 then (if q < 35688532 then (if q < 35500218 then (if q < 35483469 then (q == 35422591) else (q == 35483469)) else (if q < 35643222 then (q == 35500218) else (q == 35643222))) else (if q < 35778870 then (if q < 35727864 then (q == 35688532) else (q == 35727864)) else (if q < 35879550 then (q == 35778870) else (q == 35879550)))) else (if q < 36096067 then (if q < 35971278 then (if q < 35921087 then (q == 35917224) else (q == 35921087)) else (if q < 35988027 then (q == 35971278) else (q == 35988027))) else (if q < 36231004 then (if q < 36156327 then (q == 36096067) else (q == 36156327)) else (if q < 36247753 then (q == 36231004) else (if q < 36388668 then (q == 36247753) else (q == 36388668))))))) else (if q < 37869939 then (if q < 37304940 then (if q < 36860066 then (if q < 36573333 then (if q < 36434979 then (q == 36405417) else (q == 36434979)) else (if q < 36644136 then (q == 36573333) else (q == 36644136))) else (if q < 37061526 then (if q < 36903862 then (q == 36860066) else (q == 36903862)) else (if q < 37122404 then (q == 37061526) else (q == 37122404)))) else (if q < 37417805 then (if q < 37365141 then (if q < 37327467 then (q == 37304940) else (q == 37327467)) else (if q < 37401056 then (q == 37365141) else (q == 37401056))) else (if q < 37678921 then (if q < 37610213 then (q == 37417805) else (q == 37610213)) else (if q < 37695670 then (q == 37678921) else (if q < 37745861 then (q == 37695670) else (q == 37745861)))))) else (if q < 38351779 then (if q < 38073914 then (if q < 38021250 then (if q < 37978416 then (q == 37869939) else (q == 37978416)) else (if q < 38038676 then (q == 38021250) else (q == 38038676))) else (if q < 38172936 then (if q < 38112676 then (q == 38073914) else (q == 38112676)) else (if q < 38317328 then (q == 38172936) else (q == 38317328)))) else (if q < 38634525 then (if q < 38455682 then (if q < 38401970 then (q == 38351779) else (q == 38401970)) else (if q < 38617900 then (q == 38455682) else (q == 38617900))) else (if q < 38786211 then (if q < 38768785 then (q == 38634525) else (q == 38768785)) else (if q < 38943875 then (q == 38786211) else (if q < 39317856 then (q == 38943875) else (q == 39317856))))))))) else (if q < 46257220 then (if q < 42408968 then (if q < 40826114 then (if q < 40213516 then (if q < 39903599 then (if q < 39736250 then (if q < 39384796 then (q == 39368047) else (q == 39384796)) else (if q < 39796510 then (q == 39736250) else (q == 39796510))) else (if q < 40040905 then (if q < 39956263 then (q == 39903599) else (q == 39956263)) else (if q < 40078579 then (q == 40040905) else (q == 40078579)))) else (if q < 40392359 then (if q < 40234128 then (if q < 40230265 then (q == 40213516) else (q == 40230265)) else (if q < 40284319 then (q == 40234128) else (q == 40284319))) else (if q < 40544045 then (if q < 40409108 then (q == 40392359) else (q == 40409108)) else (if q < 40651134 then (q == 40544045) else (if q < 40701709 then (q == 40651134) else (q == 40701709)))))) else (if q < 41923254 then (if q < 41661433 then (if q < 41375185 then (if q < 40886374 then (q == 40826114) else (q == 40886374)) else (if q < 41435445 then (q == 41375185) else (q == 41435445))) else (if q < 41714097 then (if q < 41678182 then (q == 41661433) else (q == 41678182)) else (if q < 41852451 then (q == 41714097) else (q == 41852451)))) else (if q < 42182980 then (if q < 41991962 then (if q < 41960928 then (q == 41923254) else (q == 41960928)) else (if q < 42031294 then (q == 41991962) else (q == 42031294))) else (if q < 42274708 then (if q < 42274031 then (q == 42182980) else (q == 42274031)) else (if q < 42291457 then (q == 42274708) else (if q < 42334291 then (q == 42291457) else (q == 42334291))))))) else (if q < 44374871 then (if q < 43364572 then (if q < 42768723 then (if q < 42617037 then (if q < 42425717 then (q == 42408968) else (q == 42425717)) else (if q < 42708463 then (q == 42617037) else (q == 42708463))) else (if q < 43081826 then (if q < 42947566 then (q == 42768723) else (q == 42947566)) else (if q < 43300368 then (q == 43081826) else (q == 43300368)))) else (if q < 43913643 then (if q < 43681088 then (if q < 43630897 then (q == 43364572) else (q == 43630897)) else (if q < 43718762 then (q == 43681088) else (q == 43718762))) else (if q < 44049291 then (if q < 44047903 then (q == 43913643) else (q == 44047903)) else (if q < 44156380 then (q == 44049291) else (if q < 44216640 then (q == 44156380) else (q == 44216640)))))) else (if q < 45139155 then (if q < 44705400 then (if q < 44466297 then (if q < 44391620 then (q == 44374871) else (q == 44391620)) else (if q < 44526557 then (q == 44466297) else (q == 44526557))) else (if q < 44964175 then (if q < 44812489 then (q == 44705400) else (q == 44812489)) else (if q < 45122406 then (q == 44964175) else (q == 45122406)))) else (if q < 45914214 then (if q < 45671477 then (if q < 45357697 then (q == 45139155) else (q == 45357697)) else (if q < 45688226 then (q == 45671477) else (q == 45688226))) else (if q < 46013806 then (if q < 45974474 then (q == 45914214) else (q == 45974474)) else (if q < 46105232 then (q == 46013806) else (if q < 46165492 then (q == 46105232) else (q == 46165492)))))))) else (if q < 50326847 then (if q < 48209258 then (if q < 46869818 then (if q < 46587072 then (if q < 46344335 then (if q < 46273969 then (q == 46257220) else (q == 46273969)) else (if q < 46570323 then (q == 46344335) else (q == 46570323))) else (if q < 46722009 then (if q < 46587749 then (q == 46587072) else (q == 46587749)) else (if q < 46761341 then (q == 46722009) else (q == 46761341)))) else (if q < 47553149 then (if q < 47004755 then (if q < 46930078 then (q == 46869818) else (q == 46930078)) else (if q < 47021504 then (q == 47004755) else (q == 47021504))) else (if q < 47677613 then (if q < 47613409 then (q == 47553149) else (q == 47613409)) else (if q < 47896155 then (q == 47677613) else (if q < 48031803 then (q == 47896155) else (q == 48031803)))))) else (if q < 48779338 then (if q < 48469421 then (if q < 48360944 then (if q < 48226684 then (q == 48209258) else (q == 48226684)) else (if q < 48452672 then (q == 48360944) else (q == 48452672))) else (if q < 48643690 then (if q < 48627652 then (q == 48469421) else (q == 48627652)) else (if q < 48687912 then (q == 48643690) else (q == 48687912)))) else (if q < 49670738 then (if q < 49435447 then (if q < 49125530 then (q == 48779338) else (q == 49125530)) else (if q < 49653989 then (q == 49435447) else (q == 49653989))) else (if q < 50091607 then (if q < 49984518 then (q == 49670738) else (q == 49984518)) else (if q < 50227255 then (q == 50091607) else (if q < 50266587 then (q == 50227255) else (q == 50266587))))))) else (if q < 52940693 then (if q < 51182859 then (if q < 50570261 then (if q < 50418273 then (if q < 50401524 then (q == 50326847) else (q == 50401524)) else (if q < 50510001 then (q == 50418273) else (q == 50510001))) else (if q < 51074382 then (if q < 50883364 then (q == 50570261) else (q == 50883364)) else (if q < 51166110 then (q == 51074382) else (q == 51166110)))) else (if q < 52148936 then (if q < 51849441 then (if q < 51317796 then (q == 51182859) else (q == 51317796)) else (if q < 51866190 then (q == 51849441) else (q == 51866190))) else (if q < 52522299 then (if q < 52209196 then (q == 52148936) else (q == 52209196)) else (if q < 52765713 then (q == 52522299) else (if q < 52805045 then (q == 52765713) else (q == 52805045)))))) else (if q < 54823042 then (if q < 54404648 then (if q < 53906770 then (if q < 52956731 then (q == 52940693) else (q == 52956731)) else (if q < 53967030 then (q == 53906770) else (q == 53967030))) else (if q < 54579628 then (if q < 54562879 then (q == 54404648) else (q == 54562879)) else (if q < 54714565 then (q == 54579628) else (q == 54714565)))) else (if q < 56461977 then (if q < 56162482 then (if q < 55479151 then (q == 54823042) else (q == 55479151)) else (if q < 56445228 then (q == 56162482) else (q == 56445228))) else (if q < 58219811 then (if q < 57118086 then (q == 56461977) else (q == 57118086)) else (if q < 58875920 then (q == 58219811) else (if q < 60758269 then (q == 58875920) else (q == 60758269)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up3 : scan (rejectedDemand queries 147642808 16054911 hit3) (upCost.drop 0) 3 57185605 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk0 : scan hit3 (downCost.drop 8) 2 60758269 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk1 : scan hit3 (downCost.drop 8) 1 49643724 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk2 : scan hit3 (downCost.drop 7) 2 60758269 0 = false := by
  change scan hit3 (11114545 :: downCost.drop 8) 2 60758269 0 = false
  exact scan_reassemble hit3 11114545 (downCost.drop 8) 2 60758269 0
    (by decide) (by decide) down3Chunk0 down3Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk3 : scan hit3 (downCost.drop 7) 1 49943243 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk4 : scan hit3 (downCost.drop 6) 2 60758269 0 = false := by
  change scan hit3 (10815026 :: downCost.drop 7) 2 60758269 0 = false
  exact scan_reassemble hit3 10815026 (downCost.drop 7) 2 60758269 0
    (by decide) (by decide) down3Chunk2 down3Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk5 : scan hit3 (downCost.drop 6) 1 50434696 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk6 : scan hit3 (downCost.drop 5) 2 60758269 0 = false := by
  change scan hit3 (10323573 :: downCost.drop 6) 2 60758269 0 = false
  exact scan_reassemble hit3 10323573 (downCost.drop 6) 2 60758269 0
    (by decide) (by decide) down3Chunk4 down3Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk7 : scan hit3 (downCost.drop 5) 1 50980032 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk8 : scan hit3 (downCost.drop 4) 2 60758269 0 = false := by
  change scan hit3 (9778237 :: downCost.drop 5) 2 60758269 0 = false
  exact scan_reassemble hit3 9778237 (downCost.drop 5) 2 60758269 0
    (by decide) (by decide) down3Chunk6 down3Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk9 : scan hit3 (downCost.drop 4) 1 51174438 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk10 : scan hit3 (downCost.drop 3) 2 60758269 0 = false := by
  change scan hit3 (9583831 :: downCost.drop 4) 2 60758269 0 = false
  exact scan_reassemble hit3 9583831 (downCost.drop 4) 2 60758269 0
    (by decide) (by decide) down3Chunk8 down3Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk11 : scan hit3 (downCost.drop 3) 1 52247689 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk12 : scan hit3 (downCost.drop 2) 2 60758269 0 = false := by
  change scan hit3 (8510580 :: downCost.drop 3) 2 60758269 0 = false
  exact scan_reassemble hit3 8510580 (downCost.drop 3) 2 60758269 0
    (by decide) (by decide) down3Chunk10 down3Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk13 : scan hit3 (downCost.drop 2) 1 52483625 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk14 : scan hit3 (downCost.drop 1) 2 60758269 0 = false := by
  change scan hit3 (8274644 :: downCost.drop 2) 2 60758269 0 = false
  exact scan_reassemble hit3 8274644 (downCost.drop 2) 2 60758269 0
    (by decide) (by decide) down3Chunk12 down3Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk15 : scan hit3 (downCost.drop 1) 1 52978002 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3 : scan hit3 (downCost.drop 0) 2 60758269 0 = false := by
  change scan hit3 (7780267 :: downCost.drop 1) 2 60758269 0 = false
  exact scan_reassemble hit3 7780267 (downCost.drop 1) 2 60758269 0
    (by decide) (by decide) down3Chunk14 down3Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=3) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 147642808 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 147642808 73240516 2 3 16054911 12482247 downCost upCost queries hit3 downOrder upOrder qBound
  · exact floor ([7780267,8274644] : List ℕ).toFinset downCost.toFinset 2 8274644 16054911
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950] : List ℕ).toFinset upCost.toFinset 3 5878950 12482247
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up3
  · simpa only [List.drop_zero] using down3
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=3 := by omega
  exact row3 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := SparseExchangePoints.answer
