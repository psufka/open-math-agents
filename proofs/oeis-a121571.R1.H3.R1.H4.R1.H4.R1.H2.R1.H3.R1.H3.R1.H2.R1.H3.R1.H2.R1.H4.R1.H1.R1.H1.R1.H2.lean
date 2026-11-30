import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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



private def downCost : List ℕ := [4296292,5935227,8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
private def upCost : List ℕ := [2057329,3505246,4252781,8235293,14538723,16505714,17518102,19601911,27541801,31268072,37936445,39341263,42224260,46736382,53114776,58180409,63496485,67183676,72935269,81029235,85264088,94122302,105950351,108419965,121306536,123993936,132282514,138000373,146872428,159268018,165714979,169002032,175705131,196873300,211898142,219693617,235866323,244249890,257205767,284527650,289268889,334452447,350551855,378586923,396149027,414281686,420454805,439367244,472225897,492764328,513935738,521135758,543171188,565869837,581377226,589244881,638077506,680956732,689777063,707666310,735129395,763360027,772943249,832296244,852799549,884243361,927477187,983672343,1030394197,1091062896,1141455514,1180357871,1220227359,1247352158,1302931448,1345798233,1374948134]
private def queries : List ℕ := [322421973,323544330,326724050,326833484,326864294,327126751,329594216,329747681]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 241599926+88147755 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 26829183 then (if q < 22392403 then (if q < 20454064 then (if q < 19557517 then (if q < 19115430 then (if q < 18852104 then (if q < 18779859 then (if q < 18686029 then (if q < 18663522 then (q == 18655219) else (if q < 18670646 then (q == 18663522) else (q == 18670646))) else (if q < 18707293 then (q == 18686029) else (if q < 18741875 then (q == 18707293) else (q == 18741875)))) else (if q < 18809982 then (if q < 18782289 then (q == 18779859) else (if q < 18807372 then (q == 18782289) else (q == 18807372))) else (if q < 18824111 then (q == 18809982) else (if q < 18851088 then (q == 18824111) else (q == 18851088))))) else (if q < 18948486 then (if q < 18895340 then (if q < 18870689 then (q == 18852104) else (if q < 18889293 then (q == 18870689) else (q == 18889293))) else (if q < 18920103 then (q == 18895340) else (if q < 18935754 then (q == 18920103) else (q == 18935754)))) else (if q < 19006728 then (if q < 18960522 then (q == 18948486) else (if q < 18991332 then (q == 18960522) else (q == 18991332))) else (if q < 19021932 then (if q < 19010323 then (q == 19006728) else (q == 19010323)) else (if q < 19106818 then (q == 19021932) else (q == 19106818)))))) else (if q < 19324822 then (if q < 19215388 then (if q < 19150567 then (if q < 19119757 then (q == 19115430) else (if q < 19132932 then (q == 19119757) else (q == 19132932))) else (if q < 19160193 then (q == 19150567) else (if q < 19182560 then (q == 19160193) else (q == 19182560)))) else (if q < 19253789 then (if q < 19235760 then (q == 19215388) else (if q < 19250393 then (q == 19235760) else (q == 19250393))) else (if q < 19260283 then (q == 19253789) else (if q < 19268895 then (q == 19260283) else (q == 19268895))))) else (if q < 19413024 then (if q < 19369061 then (if q < 19355632 then (q == 19324822) else (if q < 19360362 then (q == 19355632) else (q == 19360362))) else (if q < 19371671 then (q == 19369061) else (if q < 19389225 then (q == 19371671) else (q == 19389225)))) else (if q < 19461791 then (if q < 19438293 then (q == 19413024) else (if q < 19448960 then (q == 19438293) else (q == 19448960))) else (if q < 19525136 then (if q < 19522526 then (q == 19461791) else (q == 19522526)) else (if q < 19525802 then (q == 19525136) else (q == 19525802))))))) else (if q < 19963655 then (if q < 19757858 then (if q < 19625215 then (if q < 19602035 then (if q < 19568901 then (q == 19557517) else (if q < 19571225 then (q == 19568901) else (q == 19571225))) else (if q < 19602425 then (q == 19602035) else (if q < 19618089 then (q == 19602425) else (q == 19618089)))) else (if q < 19708738 then (if q < 19653880 then (q == 19625215) else (if q < 19679267 then (q == 19653880) else (q == 19679267))) else (if q < 19722366 then (q == 19708738) else (if q < 19754263 then (q == 19722366) else (q == 19754263))))) else (if q < 19864492 then (if q < 19818172 then (if q < 19768824 then (q == 19757858) else (if q < 19771434 then (q == 19768824) else (q == 19771434))) else (if q < 19848982 then (q == 19818172) else (if q < 19854221 then (q == 19848982) else (q == 19854221)))) else (if q < 19883077 then (if q < 19867292 then (q == 19864492) else (if q < 19880467 then (q == 19867292) else (q == 19880467))) else (if q < 19907728 then (if q < 19898102 then (q == 19883077) else (q == 19898102)) else (if q < 19962923 then (q == 19907728) else (q == 19962923)))))) else (if q < 20227776 then (if q < 20111439 then (if q < 20001745 then (if q < 19993046 then (q == 19963655) else (if q < 19994465 then (q == 19993046) else (q == 19994465))) else (if q < 20072357 then (q == 20001745) else (if q < 20103167 then (q == 20072357) else (q == 20103167)))) else (if q < 20136708 then (if q < 20118563 then (q == 20111439) else (if q < 20119206 then (q == 20118563) else (q == 20119206))) else (if q < 20155210 then (if q < 20144289 then (q == 20136708) else (q == 20144289)) else (if q < 20160559 then (q == 20155210) else (q == 20160559))))) else (if q < 20337093 then (if q < 20272028 then (if q < 20255289 then (q == 20227776) else (if q < 20256922 then (q == 20255289) else (q == 20256922))) else (if q < 20272671 then (q == 20272028) else (if q < 20316436 then (q == 20272671) else (q == 20316436)))) else (if q < 20365624 then (if q < 20337210 then (q == 20337093) else (if q < 20344630 then (q == 20337210) else (q == 20344630))) else (if q < 20372750 then (if q < 20368020 then (q == 20365624) else (q == 20368020)) else (if q < 20446527 then (q == 20372750) else (q == 20446527)))))))) else (if q < 21357018 then (if q < 20893791 then (if q < 20637637 then (if q < 20518969 then (if q < 20469901 then (if q < 20456273 then (q == 20454064) else (if q < 20469849 then (q == 20456273) else (q == 20469849))) else (if q < 20477337 then (q == 20469901) else (if q < 20484874 then (q == 20477337) else (q == 20484874)))) else (if q < 20565707 then (if q < 20547138 then (q == 20518969) else (if q < 20560650 then (q == 20547138) else (q == 20560650))) else (if q < 20596517 then (q == 20565707) else (if q < 20630477 then (q == 20596517) else (q == 20630477))))) else (if q < 20791102 then (if q < 20747331 then (if q < 20640578 then (q == 20637637) else (if q < 20739794 then (q == 20640578) else (q == 20739794))) else (if q < 20749280 then (q == 20747331) else (if q < 20781212 then (q == 20749280) else (q == 20781212)))) else (if q < 20866098 then (if q < 20794043 then (q == 20791102) else (if q < 20858974 then (q == 20794043) else (q == 20858974))) else (if q < 20886210 then (if q < 20866609 then (q == 20866098) else (q == 20866609)) else (if q < 20891181 then (q == 20886210) else (q == 20891181)))))) else (if q < 21115555 then (if q < 21002824 then (if q < 20975311 then (if q < 20902745 then (q == 20893791) else (if q < 20973719 then (q == 20902745) else (q == 20973719))) else (if q < 20976043 then (q == 20975311) else (if q < 20977314 then (q == 20976043) else (q == 20977314)))) else (if q < 21019563 then (if q < 21005434 then (q == 21002824) else (if q < 21006853 then (q == 21005434) else (q == 21006853))) else (if q < 21084745 then (q == 21019563) else (if q < 21086748 then (q == 21084745) else (q == 21086748))))) else (if q < 21217384 then (if q < 21130987 then (if q < 21117558 then (q == 21115555) else (if q < 21127184 then (q == 21117558) else (q == 21127184))) else (if q < 21205775 then (q == 21130987) else (if q < 21216741 then (q == 21205775) else (q == 21216741)))) else (if q < 21284452 then (if q < 21259065 then (q == 21217384) else (if q < 21269310 then (q == 21259065) else (q == 21269310))) else (if q < 21319569 then (if q < 21315209 then (q == 21284452) else (q == 21315209)) else (if q < 21346019 then (q == 21319569) else (q == 21346019))))))) else (if q < 21865093 then (if q < 21592206 then (if q < 21466452 then (if q < 21405284 then (if q < 21378012 then (q == 21357018) else (if q < 21380015 then (q == 21378012) else (q == 21380015))) else (if q < 21415951 then (q == 21405284) else (if q < 21428782 then (q == 21415951) else (q == 21428782)))) else (if q < 21538216 then (if q < 21473034 then (q == 21466452) else (if q < 21497262 then (q == 21473034) else (q == 21497262))) else (if q < 21569026 then (q == 21538216) else (if q < 21569416 then (q == 21569026) else (q == 21569416))))) else (if q < 21721254 then (if q < 21641326 then (if q < 21608476 then (q == 21592206) else (if q < 21633745 then (q == 21608476) else (q == 21633745))) else (if q < 21650025 then (q == 21641326) else (if q < 21669495 then (q == 21650025) else (q == 21669495)))) else (if q < 21792547 then (if q < 21724849 then (q == 21721254) else (if q < 21759719 then (q == 21724849) else (q == 21759719))) else (if q < 21831483 then (if q < 21803490 then (q == 21792547) else (q == 21803490)) else (if q < 21834283 then (q == 21831483) else (q == 21834283)))))) else (if q < 22096526 then (if q < 21964276 then (if q < 21901981 then (if q < 21874719 then (q == 21865093) else (if q < 21880489 then (q == 21874719) else (q == 21880489))) else (if q < 21903569 then (q == 21901981) else (if q < 21932791 then (q == 21903569) else (q == 21932791)))) else (if q < 21989702 then (if q < 21966886 then (q == 21964276) else (if q < 21987092 then (q == 21966886) else (q == 21987092))) else (if q < 22033954 then (if q < 22008567 then (q == 21989702) else (q == 22008567)) else (if q < 22085554 then (q == 22033954) else (q == 22085554))))) else (if q < 22220517 then (if q < 22127550 then (if q < 22099136 then (q == 22096526) else (if q < 22127336 then (q == 22099136) else (q == 22127336))) else (if q < 22129946 then (q == 22127550) else (if q < 22195248 then (q == 22129946) else (q == 22195248)))) else (if q < 22331957 then (if q < 22229129 then (q == 22220517) else (if q < 22239019 then (q == 22229129) else (q == 22239019))) else (if q < 22339741 then (if q < 22339098 then (q == 22331957) else (q == 22339098)) else (if q < 22389793 then (q == 22339741) else (q == 22389793))))))))) else (if q < 24476212 then (if q < 23435009 then (if q < 22945179 then (if q < 22748203 then (if q < 22628024 then (if q < 22527641 then (if q < 22417672 then (q == 22392403) else (if q < 22485422 then (q == 22417672) else (q == 22485422))) else (if q < 22540082 then (q == 22527641) else (if q < 22578904 then (q == 22540082) else (q == 22578904)))) else (if q < 22724387 then (if q < 22649516 then (q == 22628024) else (if q < 22680326 then (q == 22649516) else (q == 22680326))) else (if q < 22732369 then (q == 22724387) else (if q < 22737237 then (q == 22732369) else (q == 22737237))))) else (if q < 22846671 then (if q < 22804935 then (if q < 22756102 then (q == 22748203) else (if q < 22781489 then (q == 22756102) else (q == 22781489))) else (if q < 22833089 then (q == 22804935) else (if q < 22833600 then (q == 22833089) else (q == 22833600)))) else (if q < 22877852 then (if q < 22853201 then (q == 22846671) else (if q < 22877481 then (q == 22853201) else (q == 22877481))) else (if q < 22942783 then (if q < 22914369 then (q == 22877852) else (q == 22914369)) else (if q < 22943034 then (q == 22942783) else (q == 22943034)))))) else (if q < 23232905 then (if q < 23097942 then (if q < 22986554 then (if q < 22973844 then (q == 22945179) else (if q < 22976664 then (q == 22973844) else (q == 22976664))) else (if q < 23086633 then (q == 22986554) else (if q < 23089243 then (q == 23086633) else (q == 23089243)))) else (if q < 23207259 then (if q < 23139938 then (q == 23097942) else (if q < 23172766 then (q == 23139938) else (q == 23172766))) else (if q < 23207636 then (q == 23207259) else (if q < 23214796 then (q == 23207636) else (q == 23214796))))) else (if q < 23326439 then (if q < 23282200 then (if q < 23236301 then (q == 23232905) else (if q < 23251407 then (q == 23236301) else (q == 23251407))) else (if q < 23313010 then (q == 23282200) else (if q < 23324009 then (q == 23313010) else (q == 23324009)))) else (if q < 23360724 then (if q < 23342874 then (q == 23326439) else (if q < 23351486 then (q == 23342874) else (q == 23351486))) else (if q < 23430135 then (if q < 23368261 then (q == 23360724) else (q == 23368261)) else (if q < 23433443 then (q == 23430135) else (q == 23433443))))))) else (if q < 23998942 then (if q < 23736775 then (if q < 23575253 then (if q < 23540029 then (if q < 23464253 then (q == 23435009) else (if q < 23479904 then (q == 23464253) else (q == 23479904))) else (if q < 23544443 then (q == 23540029) else (if q < 23552470 then (q == 23544443) else (q == 23552470)))) else (if q < 23661904 then (if q < 23575467 then (q == 23575253) else (if q < 23600736 then (q == 23575467) else (q == 23600736))) else (if q < 23692714 then (q == 23661904) else (if q < 23726710 then (q == 23692714) else (q == 23726710))))) else (if q < 23862979 then (if q < 23845477 then (if q < 23740370 then (q == 23736775) else (if q < 23837710 then (q == 23740370) else (q == 23837710))) else (if q < 23847480 then (q == 23845477) else (if q < 23849804 then (q == 23847480) else (q == 23849804)))) else (if q < 23880614 then (if q < 23865589 then (q == 23862979) else (if q < 23870560 then (q == 23865589) else (q == 23870560))) else (if q < 23955171 then (if q < 23890240 then (q == 23880614) else (q == 23890240)) else (if q < 23975558 then (q == 23955171) else (q == 23975558)))))) else (if q < 24213755 then (if q < 24143071 then (if q < 24073511 then (if q < 24000945 then (q == 23998942) else (if q < 24070901 then (q == 24000945) else (q == 24070901))) else (if q < 24075941 then (q == 24073511) else (if q < 24099021 then (q == 24075941) else (q == 24099021)))) else (if q < 24182945 then (if q < 24180335 then (q == 24143071) else (if q < 24182544 then (q == 24180335) else (q == 24182544))) else (if q < 24196120 then (if q < 24185154 then (q == 24182945) else (q == 24185154)) else (if q < 24211145 then (q == 24196120) else (q == 24211145))))) else (if q < 24322788 then (if q < 24291978 then (if q < 24227184 then (q == 24213755) else (if q < 24229406 then (q == 24227184) else (q == 24229406))) else (if q < 24294588 then (q == 24291978) else (if q < 24298948 then (q == 24294588) else (q == 24298948)))) else (if q < 24380649 then (if q < 24325398 then (q == 24322788) else (if q < 24355262 then (q == 24325398) else (q == 24355262))) else (if q < 24452413 then (if q < 24438785 then (q == 24380649) else (q == 24438785)) else (if q < 24473602 then (q == 24452413) else (q == 24473602)))))))) else (if q < 25628252 then (if q < 24961290 then (if q < 24771926 then (if q < 24587855 then (if q < 24552492 then (if q < 24501481 then (q == 24476212) else (if q < 24548219 then (q == 24501481) else (q == 24548219))) else (if q < 24579029 then (q == 24552492) else (if q < 24585245 then (q == 24579029) else (q == 24585245)))) else (if q < 24662713 then (if q < 24595015 then (q == 24587855) else (if q < 24613124 then (q == 24595015) else (q == 24613124))) else (if q < 24723093 then (q == 24662713) else (if q < 24748480 then (q == 24723093) else (q == 24748480))))) else (if q < 24857258 then (if q < 24834953 then (if q < 24816178 then (q == 24771926) else (if q < 24821046 then (q == 24816178) else (q == 24821046))) else (if q < 24841486 then (q == 24834953) else (if q < 24849215 then (q == 24841486) else (q == 24849215)))) else (if q < 24912170 then (if q < 24859868 then (q == 24857258) else (if q < 24881360 then (q == 24859868) else (q == 24881360))) else (if q < 24943655 then (if q < 24930480 then (q == 24912170) else (q == 24930480)) else (if q < 24958649 then (q == 24943655) else (q == 24958649)))))) else (if q < 25223747 then (if q < 25083289 then (if q < 24989459 then (if q < 24985336 then (q == 24961290) else (if q < 24987946 then (q == 24985336) else (q == 24987946))) else (if q < 25010723 then (q == 24989459) else (if q < 25013333 then (q == 25010723) else (q == 25013333)))) else (if q < 25192723 then (if q < 25174627 then (q == 25083289) else (if q < 25188287 then (q == 25174627) else (q == 25188287))) else (if q < 25199896 then (q == 25192723) else (if q < 25223533 then (q == 25199896) else (q == 25223533))))) else (if q < 25485990 then (if q < 25318477 then (if q < 25251916 then (q == 25223747) else (if q < 25297721 then (q == 25251916) else (q == 25297721))) else (if q < 25328531 then (q == 25318477) else (if q < 25410248 then (q == 25328531) else (q == 25410248)))) else (if q < 25563713 then (if q < 25518818 then (q == 25485990) else (if q < 25519461 then (q == 25518818) else (q == 25519461))) else (if q < 25607403 then (if q < 25590988 then (q == 25563713) else (q == 25590988)) else (if q < 25623838 then (q == 25607403) else (q == 25623838))))))) else (if q < 26196397 then (if q < 25857231 then (if q < 25707361 then (if q < 25659705 then (if q < 25628895 then (q == 25628252) else (if q < 25659062 then (q == 25628895) else (q == 25659062))) else (if q < 25675101 then (q == 25659705) else (if q < 25703766 then (q == 25675101) else (q == 25703766)))) else (if q < 25816795 then (if q < 25735481 then (q == 25707361) else (if q < 25760868 then (q == 25735481) else (q == 25760868))) else (if q < 25828566 then (q == 25816795) else (if q < 25847605 then (q == 25828566) else (q == 25847605))))) else (if q < 25957310 then (if q < 25935822 then (if q < 25921519 then (q == 25857231) else (if q < 25922162 then (q == 25921519) else (q == 25922162))) else (if q < 25946788 then (q == 25935822) else (if q < 25949398 then (q == 25946788) else (q == 25949398)))) else (if q < 26066012 then (if q < 26042932 then (q == 25957310) else (if q < 26045256 then (q == 26042932) else (q == 26045256))) else (if q < 26110062 then (if q < 26076066 then (q == 26066012) else (q == 26076066)) else (if q < 26194175 then (q == 26110062) else (q == 26194175)))))) else (if q < 26522594 then (if q < 26347640 then (if q < 26305175 then (if q < 26266353 then (q == 26196397) else (if q < 26268963 then (q == 26266353) else (q == 26268963))) else (if q < 26322253 then (q == 26305175) else (if q < 26338523 then (q == 26322253) else (q == 26338523)))) else (if q < 26406597 then (if q < 26375787 then (q == 26347640) else (if q < 26378397 then (q == 26375787) else (q == 26378397))) else (if q < 26422636 then (if q < 26409207 then (q == 26406597) else (q == 26409207)) else (if q < 26458640 then (q == 26422636) else (q == 26458640))))) else (if q < 26662838 then (if q < 26610536 then (if q < 26531206 then (q == 26522594) else (if q < 26576101 then (q == 26531206) else (q == 26576101))) else (if q < 26632028 then (q == 26610536) else (if q < 26640640 then (q == 26632028) else (q == 26640640)))) else (if q < 26671664 then (if q < 26669054 then (q == 26662838) else (if q < 26671450 then (q == 26669054) else (q == 26671450))) else (if q < 26719749 then (if q < 26696933 then (q == 26671664) else (q == 26696933)) else (if q < 26764001 then (q == 26719749) else (q == 26764001)))))))))) else (if q < 34131419 then (if q < 29546225 then (if q < 28081533 then (if q < 27418985 then (if q < 27094532 then (if q < 26959176 then (if q < 26933907 then (if q < 26859993 then (q == 26829183) else (if q < 26925295 then (q == 26859993) else (q == 26925295))) else (if q < 26941067 then (q == 26933907) else (if q < 26943677 then (q == 26941067) else (q == 26943677)))) else (if q < 27055320 then (if q < 27050280 then (q == 26959176) else (if q < 27052710 then (q == 27050280) else (q == 27052710))) else (if q < 27069145 then (q == 27055320) else (if q < 27071755 then (q == 27069145) else (q == 27071755))))) else (if q < 27206175 then (if q < 27155278 then (if q < 27097142 then (q == 27094532) else (if q < 27122450 then (q == 27097142) else (q == 27122450))) else (if q < 27159714 then (q == 27155278) else (if q < 27190524 then (q == 27159714) else (q == 27190524)))) else (if q < 27278741 then (if q < 27208785 then (q == 27206175) else (if q < 27264712 then (q == 27208785) else (q == 27264712))) else (if q < 27308951 then (if q < 27295522 then (q == 27278741) else (q == 27295522)) else (if q < 27388175 then (q == 27308951) else (q == 27388175)))))) else (if q < 27732212 then (if q < 27644416 then (if q < 27534982 then (if q < 27452981 then (q == 27418985) else (if q < 27462416 then (q == 27452981) else (q == 27462416))) else (if q < 27557979 then (q == 27534982) else (if q < 27642092 then (q == 27557979) else (q == 27642092)))) else (if q < 27691212 then (if q < 27675226 then (q == 27644416) else (if q < 27681442 then (q == 27675226) else (q == 27681442))) else (if q < 27708714 then (q == 27691212) else (if q < 27719381 then (q == 27708714) else (q == 27719381))))) else (if q < 27872846 then (if q < 27841646 then (if q < 27795557 then (q == 27732212) else (if q < 27819290 then (q == 27795557) else (q == 27819290))) else (if q < 27844677 then (q == 27841646) else (if q < 27872456 then (q == 27844677) else (q == 27872456)))) else (if q < 27953455 then (if q < 27902813 then (q == 27872846) else (if q < 27937683 then (q == 27902813) else (q == 27937683))) else (if q < 28043057 then (if q < 28012247 then (q == 27953455) else (q == 28012247)) else (if q < 28058453 then (q == 28043057) else (q == 28058453))))))) else (if q < 28831071 then (if q < 28389627 then (if q < 28274490 then (if q < 28165056 then (if q < 28106920 then (q == 28081533) else (if q < 28134913 then (q == 28106920) else (q == 28134913))) else (if q < 28167666 then (q == 28165056) else (if q < 28211918 then (q == 28167666) else (q == 28211918)))) else (if q < 28305514 then (if q < 28277100 then (q == 28274490) else (if q < 28305300 then (q == 28277100) else (q == 28305300))) else (if q < 28307910 then (q == 28305514) else (if q < 28388984 then (q == 28307910) else (q == 28388984))))) else (if q < 28577527 then (if q < 28543092 then (if q < 28498197 then (q == 28389627) else (if q < 28542449 then (q == 28498197) else (q == 28542449))) else (if q < 28567757 then (q == 28543092) else (if q < 28570367 then (q == 28567757) else (q == 28570367)))) else (if q < 28721102 then (if q < 28607631 then (q == 28577527) else (if q < 28638441 then (q == 28607631) else (q == 28638441))) else (if q < 28803558 then (if q < 28730992 then (q == 28721102) else (q == 28730992)) else (if q < 28805988 then (q == 28803558) else (q == 28805988)))))) else (if q < 29206259 then (if q < 28959453 then (if q < 28915201 then (if q < 28900898 then (q == 28831071) else (if q < 28912992 then (q == 28900898) else (q == 28912992))) else (if q < 28926167 then (q == 28915201) else (if q < 28943802 then (q == 28926167) else (q == 28943802)))) else (if q < 29136519 then (if q < 29024635 then (q == 28959453) else (if q < 29055445 then (q == 29024635) else (q == 29055445))) else (if q < 29139129 then (if q < 29137030 then (q == 29136519) else (q == 29137030)) else (if q < 29156631 then (q == 29139129) else (q == 29156631))))) else (if q < 29317902 then (if q < 29277274 then (if q < 29245732 then (q == 29206259) else (if q < 29246464 then (q == 29245732) else (q == 29246464))) else (if q < 29289984 then (q == 29277274) else (if q < 29292594 then (q == 29289984) else (q == 29292594)))) else (if q < 29392760 then (if q < 29355166 then (q == 29317902) else (if q < 29385976 then (q == 29355166) else (q == 29385976))) else (if q < 29501973 then (if q < 29401372 then (q == 29392760) else (q == 29401372)) else (if q < 29539731 then (q == 29501973) else (q == 29539731)))))))) else (if q < 31503326 then (if q < 30405148 then (if q < 30048524 then (if q < 29743380 then (if q < 29611407 then (if q < 29554837 then (q == 29546225) else (if q < 29589915 then (q == 29554837) else (q == 29589915))) else (if q < 29642217 then (q == 29611407) else (if q < 29648433 then (q == 29642217) else (q == 29648433)))) else (if q < 29904674 then (if q < 29843459 then (q == 29743380) else (if q < 29904166 then (q == 29843459) else (q == 29904166))) else (if q < 29920446 then (q == 29904674) else (if q < 30025444 then (q == 29920446) else (q == 30025444))))) else (if q < 30251475 then (if q < 30169019 then (if q < 30073911 then (q == 30048524) else (if q < 30148907 then (q == 30073911) else (q == 30148907))) else (if q < 30178909 then (q == 30169019) else (if q < 30248865 then (q == 30178909) else (q == 30248865)))) else (if q < 30358299 then (if q < 30278988 then (q == 30251475) else (if q < 30302372 then (q == 30278988) else (q == 30302372))) else (if q < 30389109 then (if q < 30360909 then (q == 30358299) else (q == 30360909)) else (if q < 30391719 then (q == 30389109) else (q == 30391719)))))) else (if q < 31026523 then (if q < 30755843 then (if q < 30651566 then (if q < 30558613 then (q == 30405148) else (if q < 30602378 then (q == 30558613) else (q == 30602378))) else (if q < 30654176 then (q == 30651566) else (if q < 30688093 then (q == 30654176) else (q == 30688093)))) else (if q < 30916554 then (if q < 30772979 then (q == 30755843) else (if q < 30804911 then (q == 30772979) else (q == 30804911))) else (if q < 30926444 then (q == 30916554) else (if q < 30999010 then (q == 30926444) else (q == 30999010))))) else (if q < 31191297 then (if q < 31108444 then (if q < 31035222 then (q == 31026523) else (if q < 31037832 then (q == 31035222) else (q == 31037832))) else (if q < 31139254 then (q == 31108444) else (if q < 31188687 then (q == 31139254) else (q == 31188687)))) else (if q < 31368363 then (if q < 31261253 then (q == 31191297) else (if q < 31291376 then (q == 31261253) else (q == 31291376))) else (if q < 31401497 then (if q < 31370687 then (q == 31368363) else (q == 31370687)) else (if q < 31401711 then (q == 31401497) else (q == 31401711))))))) else (if q < 33000363 then (if q < 32115898 then (if q < 31827189 then (if q < 31673724 then (if q < 31521828 then (q == 31503326) else (if q < 31663954 then (q == 31521828) else (q == 31663954))) else (if q < 31785367 then (q == 31673724) else (if q < 31810450 then (q == 31785367) else (q == 31810450)))) else (if q < 32007196 then (if q < 31927268 then (q == 31827189) else (if q < 31938832 then (q == 31927268) else (q == 31938832))) else (if q < 32010791 then (q == 32007196) else (if q < 32038911 then (q == 32010791) else (q == 32038911))))) else (if q < 32269363 then (if q < 32151035 then (if q < 32120225 then (q == 32115898) else (if q < 32136010 then (q == 32120225) else (q == 32136010))) else (if q < 32160661 then (q == 32151035) else (if q < 32252828 then (q == 32160661) else (q == 32252828)))) else (if q < 32525604 then (if q < 32372139 then (q == 32269363) else (if q < 32413492 then (q == 32372139) else (q == 32413492))) else (if q < 32771902 then (if q < 32625683 then (q == 32525604) else (q == 32625683)) else (if q < 32883545 then (q == 32771902) else (q == 32883545)))))) else (if q < 33425880 then (if q < 33228244 then (if q < 33121641 then (if q < 33023179 then (q == 33000363) else (if q < 33119031 then (q == 33023179) else (q == 33119031))) else (if q < 33132613 then (q == 33121641) else (if q < 33163423 then (q == 33132613) else (q == 33163423)))) else (if q < 33275106 then (if q < 33258367 then (q == 33228244) else (if q < 33272496 then (q == 33258367) else (q == 33272496))) else (if q < 33368488 then (if q < 33337678 then (q == 33275106) else (q == 33337678)) else (if q < 33375185 then (q == 33368488) else (q == 33375185))))) else (if q < 33861409 then (if q < 33598952 then (if q < 33458708 then (q == 33425880) else (if q < 33568142 then (q == 33458708) else (q == 33568142))) else (if q < 33630945 then (q == 33598952) else (if q < 33784290 then (q == 33630945) else (q == 33784290)))) else (if q < 33894259 then (if q < 33869176 then (q == 33861409) else (if q < 33886678 then (q == 33869176) else (q == 33886678))) else (if q < 34022641 then (if q < 34005902 then (q == 33894259) else (q == 34005902)) else (if q < 34122720 then (q == 34022641) else (q == 34122720))))))))) else (if q < 39341387 then (if q < 36578331 then (if q < 35247232 then (if q < 34899066 then (if q < 34471096 then (if q < 34284884 then (if q < 34206243 then (q == 34131419) else (if q < 34219819 then (q == 34206243) else (q == 34219819))) else (if q < 34315677 then (q == 34284884) else (if q < 34346487 then (q == 34315677) else (q == 34346487)))) else (if q < 34611340 then (if q < 34580530 then (q == 34471096) else (if q < 34608944 then (q == 34580530) else (q == 34608944))) else (if q < 34873797 then (q == 34611340) else (if q < 34880957 then (q == 34873797) else (q == 34880957))))) else (if q < 35099604 then (if q < 34990170 then (if q < 34906647 then (q == 34899066) else (if q < 34967354 then (q == 34906647) else (q == 34967354))) else (if q < 35009035 then (q == 34990170) else (if q < 35034422 then (q == 35009035) else (q == 35034422)))) else (if q < 35216422 then (if q < 35106988 then (q == 35099604) else (if q < 35130414 then (q == 35106988) else (q == 35130414))) else (if q < 35229597 then (if q < 35218631 then (q == 35216422) else (q == 35218631)) else (if q < 35232207 then (q == 35229597) else (q == 35232207)))))) else (if q < 36021423 then (if q < 35621332 then (if q < 35358875 then (if q < 35328065 then (q == 35247232) else (if q < 35342176 then (q == 35328065) else (q == 35342176))) else (if q < 35392871 then (q == 35358875) else (if q < 35509689 then (q == 35392871) else (q == 35509689)))) else (if q < 35914837 then (if q < 35805403 then (q == 35621332) else (if q < 35893345 then (q == 35805403) else (q == 35893345))) else (if q < 35945647 then (q == 35914837) else (if q < 35979742 then (q == 35945647) else (q == 35979742))))) else (if q < 36328874 then (if q < 36098410 then (if q < 36046810 then (q == 36021423) else (if q < 36089711 then (q == 36046810) else (q == 36089711))) else (if q < 36208104 then (q == 36098410) else (if q < 36251875 then (q == 36208104) else (q == 36251875)))) else (if q < 36438087 then (if q < 36351954 then (q == 36328874) else (if q < 36354564 then (q == 36351954) else (q == 36354564))) else (if q < 36547521 then (if q < 36482339 then (q == 36438087) else (q == 36482339)) else (if q < 36554905 then (q == 36547521) else (q == 36554905))))))) else (if q < 37977154 then (if q < 37214223 then (if q < 36982875 then (if q < 36840788 then (if q < 36664339 then (q == 36578331) else (if q < 36695149 then (q == 36664339) else (q == 36695149))) else (if q < 36866057 then (q == 36840788) else (if q < 36957606 then (q == 36866057) else (q == 36957606)))) else (if q < 37102099 then (if q < 37073979 then (q == 36982875) else (if q < 37076409 then (q == 37073979) else (q == 37076409))) else (if q < 37183413 then (q == 37102099) else (if q < 37185622 then (q == 37183413) else (q == 37185622))))) else (if q < 37411874 then (if q < 37302440 then (if q < 37229874 then (q == 37214223) else (if q < 37295056 then (q == 37229874) else (q == 37295056))) else (if q < 37325866 then (q == 37302440) else (if q < 37341262 then (q == 37325866) else (q == 37341262)))) else (if q < 37494727 then (if q < 37442684 then (q == 37411874) else (if q < 37476680 then (q == 37442684) else (q == 37476680))) else (if q < 37705141 then (if q < 37588323 then (q == 37494727) else (q == 37588323)) else (if q < 37860336 then (q == 37705141) else (q == 37860336)))))) else (if q < 38489068 then (if q < 38130619 then (if q < 38086367 then (if q < 37988414 then (q == 37977154) else (if q < 38013801 then (q == 37988414) else (q == 38013801))) else (if q < 38088797 then (q == 38086367) else (if q < 38105232 then (q == 38088797) else (q == 38105232)))) else (if q < 38226611 then (if q < 38188755 then (q == 38130619) else (if q < 38195801 then (q == 38188755) else (q == 38195801))) else (if q < 38298189 then (if q < 38242262 then (q == 38226611) else (q == 38242262)) else (if q < 38328999 then (q == 38298189) else (q == 38328999))))) else (if q < 38829034 then (if q < 38631330 then (if q < 38521896 then (q == 38489068) else (if q < 38591456 then (q == 38521896) else (q == 38591456))) else (if q < 38662140 then (q == 38631330) else (if q < 38675569 then (q == 38662140) else (q == 38675569)))) else (if q < 39201143 then (if q < 38924597 then (q == 38829034) else (if q < 38949866 then (q == 38924597) else (q == 38949866))) else (if q < 39308253 then (if q < 39269431 then (q == 39201143) else (q == 39269431)) else (if q < 39310577 then (q == 39308253) else (q == 39310577)))))))) else (if q < 42557915 then (if q < 40391253 then (if q < 39672132 then (if q < 39534284 then (if q < 39425071 then (if q < 39378865 then (q == 39341387) else (if q < 39409675 then (q == 39378865) else (q == 39409675))) else (if q < 39461718 then (q == 39425071) else (if q < 39531674 then (q == 39461718) else (q == 39531674)))) else (if q < 39641108 then (if q < 39578536 then (q == 39534284) else (if q < 39603844 then (q == 39578536) else (q == 39603844))) else (if q < 39643718 then (q == 39641108) else (if q < 39671918 then (q == 39643718) else (q == 39671918))))) else (if q < 40055788 then (if q < 39936985 then (if q < 39674528 then (q == 39672132) else (if q < 39934375 then (q == 39674528) else (q == 39934375))) else (if q < 39944145 then (q == 39936985) else (if q < 39962254 then (q == 39944145) else (q == 39962254)))) else (if q < 40172606 then (if q < 40072223 then (q == 40055788) else (if q < 40097610 then (q == 40072223) else (q == 40097610))) else (if q < 40281819 then (if q < 40209253 then (q == 40172606) else (q == 40209253)) else (if q < 40326071 then (q == 40281819) else (q == 40326071)))))) else (if q < 41392062 then (if q < 41109998 then (if q < 40956533 then (if q < 40422063 then (q == 40391253) else (if q < 40684520 then (q == 40422063) else (q == 40684520))) else (if q < 41058921 then (q == 40956533) else (if q < 41084611 then (q == 41058921) else (q == 41084611)))) else (if q < 41277568 then (if q < 41168134 then (q == 41109998) else (if q < 41212386 then (q == 41168134) else (q == 41212386))) else (if q < 41284952 then (q == 41277568) else (if q < 41308378 then (q == 41284952) else (q == 41308378))))) else (if q < 42071309 then (if q < 41545527 then (if q < 41394386 then (q == 41392062) else (if q < 41425196 then (q == 41394386) else (q == 41425196))) else (if q < 41570835 then (q == 41545527) else (if q < 41687653 then (q == 41570835) else (q == 41687653)))) else (if q < 42293062 then (if q < 42139597 then (q == 42071309) else (if q < 42224774 then (q == 42139597) else (q == 42224774))) else (if q < 42404450 then (if q < 42401840 then (q == 42293062) else (q == 42401840)) else (if q < 42555305 then (q == 42404450) else (q == 42555305))))))) else (if q < 47471564 then (if q < 44291844 then (if q < 43392187 then (if q < 43251943 then (if q < 43151985 then (q == 42557915) else (if q < 43169487 then (q == 43151985) else (q == 43169487))) else (if q < 43305450 then (q == 43251943) else (if q < 43361377 then (q == 43305450) else (q == 43361377)))) else (if q < 44155118 then (if q < 43654644 then (q == 43392187) else (if q < 44038300 then (q == 43654644) else (q == 44038300))) else (if q < 44191765 then (q == 44155118) else (if q < 44264331 then (q == 44191765) else (q == 44264331))))) else (if q < 46122109 then (if q < 44404575 then (if q < 44308583 then (q == 44291844) else (if q < 44373765 then (q == 44308583) else (q == 44373765))) else (if q < 44667032 then (q == 44404575) else (if q < 45253296 then (q == 44667032) else (q == 45253296)))) else (if q < 46375653 then (if q < 46265684 then (q == 46122109) else (if q < 46275574 then (q == 46265684) else (q == 46275574))) else (if q < 47287962 then (if q < 47134497 then (q == 46375653) else (q == 47134497)) else (if q < 47388041 then (q == 47287962) else (q == 47388041)))))) else (if q < 50677195 then (if q < 49555373 then (if q < 47874265 then (if q < 47580998 then (q == 47471564) else (if q < 47611808 then (q == 47580998) else (q == 47611808))) else (if q < 48232675 then (q == 47874265) else (if q < 49355032 then (q == 48232675) else (q == 49355032)))) else (if q < 49958074 then (if q < 49664807 then (q == 49555373) else (if q < 49695617 then (q == 49664807) else (q == 49695617))) else (if q < 50495195 then (if q < 50341730 then (q == 49958074) else (q == 50341730)) else (if q < 50567761 then (q == 50495195) else (q == 50567761))))) else (if q < 52644186 then (if q < 52425539 then (if q < 50708005 then (q == 50677195) else (if q < 50970462 then (q == 50708005) else (q == 50970462))) else (if q < 52534752 then (q == 52425539) else (if q < 52579004 then (q == 52534752) else (q == 52579004)))) else (if q < 53437927 then (if q < 52674996 then (q == 52644186) else (if q < 52937453 then (q == 52674996) else (q == 52937453))) else (if q < 55404918 then (if q < 53591392 then (q == 53437927) else (q == 53591392)) else (if q < 55558383 then (q == 55404918) else (q == 55558383)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 241599926 18648927 hit5) (upCost.drop 0) 5 69498828 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 9) 3 55558383 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 9) 2 41343962 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 8) 3 55558383 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 9) 3 55558383 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 9) 3 55558383 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 8) 2 43389187 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 7) 3 55558383 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 8) 3 55558383 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 8) 3 55558383 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 9) 2 44148622 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 9) 1 29934201 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 8) 2 44148622 11409761 = false := by
  change scan (hit5) (14214421 :: downCost.drop 9) 2 44148622 11409761 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 9) 2 44148622 11409761
    (by decide) (by decide) down5Chunk5 down5Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 8) 1 31979426 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 7) 2 44148622 11409761 = false := by
  change scan (hit5) (12169196 :: downCost.drop 8) 2 44148622 11409761 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 8) 2 44148622 11409761
    (by decide) (by decide) down5Chunk7 down5Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 6) 3 55558383 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 7) 3 55558383 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 7) 3 55558383 0
    (by decide) (by decide) down5Chunk4 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 11) 2 44543708 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 11) 1 28346033 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 10) 2 44543708 11014675 = false := by
  change scan (hit5) (16197675 :: downCost.drop 11) 2 44543708 11014675 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 11) 2 44543708 11014675
    (by decide) (by decide) down5Chunk11 down5Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 10) 1 28604786 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 9) 2 44543708 11014675 = false := by
  change scan (hit5) (15938922 :: downCost.drop 10) 2 44543708 11014675 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 10) 2 44543708 11014675
    (by decide) (by decide) down5Chunk13 down5Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 9) 1 30329287 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 8) 2 44543708 11014675 = false := by
  change scan (hit5) (14214421 :: downCost.drop 9) 2 44543708 11014675 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 9) 2 44543708 11014675
    (by decide) (by decide) down5Chunk15 down5Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 8) 1 32374512 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 7) 2 44543708 11014675 = false := by
  change scan (hit5) (12169196 :: downCost.drop 8) 2 44543708 11014675 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 8) 2 44543708 11014675
    (by decide) (by decide) down5Chunk17 down5Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 7) 1 33133947 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 6) 2 44543708 11014675 = false := by
  change scan (hit5) (11409761 :: downCost.drop 7) 2 44543708 11014675 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 7) 2 44543708 11014675
    (by decide) (by decide) down5Chunk19 down5Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 5) 3 55558383 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 6) 3 55558383 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 6) 3 55558383 0
    (by decide) (by decide) down5Chunk10 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 18) 2 45365529 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 18) 1 25833576 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 17) 2 45365529 10192854 = false := by
  change scan (hit5) (19531953 :: downCost.drop 18) 2 45365529 10192854 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 18) 2 45365529 10192854
    (by decide) (by decide) down5Chunk23 down5Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 17) 1 26133095 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 16) 2 45365529 10192854 = false := by
  change scan (hit5) (19232434 :: downCost.drop 17) 2 45365529 10192854 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 17) 2 45365529 10192854
    (by decide) (by decide) down5Chunk25 down5Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 16) 1 26624548 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 15) 2 45365529 10192854 = false := by
  change scan (hit5) (18740981 :: downCost.drop 16) 2 45365529 10192854 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 16) 2 45365529 10192854
    (by decide) (by decide) down5Chunk27 down5Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 15) 1 27169884 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 14) 2 45365529 10192854 = false := by
  change scan (hit5) (18195645 :: downCost.drop 15) 2 45365529 10192854 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 15) 2 45365529 10192854
    (by decide) (by decide) down5Chunk29 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 14) 1 27364290 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 13) 2 45365529 10192854 = false := by
  change scan (hit5) (18001239 :: downCost.drop 14) 2 45365529 10192854 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 14) 2 45365529 10192854
    (by decide) (by decide) down5Chunk31 down5Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 13) 1 28437541 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 12) 2 45365529 10192854 = false := by
  change scan (hit5) (16927988 :: downCost.drop 13) 2 45365529 10192854 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 13) 2 45365529 10192854
    (by decide) (by decide) down5Chunk33 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 12) 1 28673477 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 11) 2 45365529 10192854 = false := by
  change scan (hit5) (16692052 :: downCost.drop 12) 2 45365529 10192854 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 12) 2 45365529 10192854
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 11) 1 29167854 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 10) 2 45365529 10192854 = false := by
  change scan (hit5) (16197675 :: downCost.drop 11) 2 45365529 10192854 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 11) 2 45365529 10192854
    (by decide) (by decide) down5Chunk37 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 10) 1 29426607 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 9) 2 45365529 10192854 = false := by
  change scan (hit5) (15938922 :: downCost.drop 10) 2 45365529 10192854 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 10) 2 45365529 10192854
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 9) 1 31151108 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 8) 2 45365529 10192854 = false := by
  change scan (hit5) (14214421 :: downCost.drop 9) 2 45365529 10192854 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 9) 2 45365529 10192854
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 8) 1 33196333 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 7) 2 45365529 10192854 = false := by
  change scan (hit5) (12169196 :: downCost.drop 8) 2 45365529 10192854 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 8) 2 45365529 10192854
    (by decide) (by decide) down5Chunk43 down5Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 7) 1 33955768 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 6) 2 45365529 10192854 = false := by
  change scan (hit5) (11409761 :: downCost.drop 7) 2 45365529 10192854 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 7) 2 45365529 10192854
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 6) 1 34350854 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 5) 2 45365529 10192854 = false := by
  change scan (hit5) (11014675 :: downCost.drop 6) 2 45365529 10192854 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 6) 2 45365529 10192854
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 4) 3 55558383 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 5) 3 55558383 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 5) 3 55558383 0
    (by decide) (by decide) down5Chunk22 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 18) 2 46680167 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 18) 1 27148214 28410169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 17) 2 46680167 8878216 = false := by
  change scan (hit5) (19531953 :: downCost.drop 18) 2 46680167 8878216 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 18) 2 46680167 8878216
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 17) 1 27447733 28110650 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 16) 2 46680167 8878216 = false := by
  change scan (hit5) (19232434 :: downCost.drop 17) 2 46680167 8878216 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 17) 2 46680167 8878216
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 16) 1 27939186 27619197 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 15) 2 46680167 8878216 = false := by
  change scan (hit5) (18740981 :: downCost.drop 16) 2 46680167 8878216 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 16) 2 46680167 8878216
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 15) 1 28484522 27073861 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 14) 2 46680167 8878216 = false := by
  change scan (hit5) (18195645 :: downCost.drop 15) 2 46680167 8878216 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 15) 2 46680167 8878216
    (by decide) (by decide) down5Chunk57 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 14) 1 28678928 26879455 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 13) 2 46680167 8878216 = false := by
  change scan (hit5) (18001239 :: downCost.drop 14) 2 46680167 8878216 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 14) 2 46680167 8878216
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 13) 1 29752179 25806204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 12) 2 46680167 8878216 = false := by
  change scan (hit5) (16927988 :: downCost.drop 13) 2 46680167 8878216 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 13) 2 46680167 8878216
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 12) 1 29988115 25570268 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 11) 2 46680167 8878216 = false := by
  change scan (hit5) (16692052 :: downCost.drop 12) 2 46680167 8878216 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 12) 2 46680167 8878216
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 11) 1 30482492 25075891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 10) 2 46680167 8878216 = false := by
  change scan (hit5) (16197675 :: downCost.drop 11) 2 46680167 8878216 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 11) 2 46680167 8878216
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 10) 1 30741245 24817138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 9) 2 46680167 8878216 = false := by
  change scan (hit5) (15938922 :: downCost.drop 10) 2 46680167 8878216 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 10) 2 46680167 8878216
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 9) 1 32465746 23092637 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 8) 2 46680167 8878216 = false := by
  change scan (hit5) (14214421 :: downCost.drop 9) 2 46680167 8878216 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 9) 2 46680167 8878216
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 8) 1 34510971 21047412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 7) 2 46680167 8878216 = false := by
  change scan (hit5) (12169196 :: downCost.drop 8) 2 46680167 8878216 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 8) 2 46680167 8878216
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 7) 1 35270406 20287977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 6) 2 46680167 8878216 = false := by
  change scan (hit5) (11409761 :: downCost.drop 7) 2 46680167 8878216 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 7) 2 46680167 8878216
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 6) 1 35665492 19892891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 5) 2 46680167 8878216 = false := by
  change scan (hit5) (11014675 :: downCost.drop 6) 2 46680167 8878216 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 6) 2 46680167 8878216
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 5) 1 36487313 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 4) 2 46680167 8878216 = false := by
  change scan (hit5) (10192854 :: downCost.drop 5) 2 46680167 8878216 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 5) 2 46680167 8878216
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 3) 3 55558383 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 4) 3 55558383 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 4) 3 55558383 0
    (by decide) (by decide) down5Chunk50 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 18) 2 47140975 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 18) 1 27609022 27949361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 17) 2 47140975 8417408 = false := by
  change scan (hit5) (19531953 :: downCost.drop 18) 2 47140975 8417408 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 18) 2 47140975 8417408
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 17) 1 27908541 27649842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 16) 2 47140975 8417408 = false := by
  change scan (hit5) (19232434 :: downCost.drop 17) 2 47140975 8417408 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 17) 2 47140975 8417408
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 16) 1 28399994 27158389 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 15) 2 47140975 8417408 = false := by
  change scan (hit5) (18740981 :: downCost.drop 16) 2 47140975 8417408 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 16) 2 47140975 8417408
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 15) 1 28945330 26613053 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 14) 2 47140975 8417408 = false := by
  change scan (hit5) (18195645 :: downCost.drop 15) 2 47140975 8417408 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 15) 2 47140975 8417408
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 14) 1 29139736 26418647 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 13) 2 47140975 8417408 = false := by
  change scan (hit5) (18001239 :: downCost.drop 14) 2 47140975 8417408 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 14) 2 47140975 8417408
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 13) 1 30212987 25345396 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 12) 2 47140975 8417408 = false := by
  change scan (hit5) (16927988 :: downCost.drop 13) 2 47140975 8417408 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 13) 2 47140975 8417408
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 12) 1 30448923 25109460 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 11) 2 47140975 8417408 = false := by
  change scan (hit5) (16692052 :: downCost.drop 12) 2 47140975 8417408 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 12) 2 47140975 8417408
    (by decide) (by decide) down5Chunk93 down5Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 11) 1 30943300 24615083 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 10) 2 47140975 8417408 = false := by
  change scan (hit5) (16197675 :: downCost.drop 11) 2 47140975 8417408 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 11) 2 47140975 8417408
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 10) 1 31202053 24356330 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 9) 2 47140975 8417408 = false := by
  change scan (hit5) (15938922 :: downCost.drop 10) 2 47140975 8417408 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 10) 2 47140975 8417408
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 9) 1 32926554 22631829 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 8) 2 47140975 8417408 = false := by
  change scan (hit5) (14214421 :: downCost.drop 9) 2 47140975 8417408 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 9) 2 47140975 8417408
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 8) 1 34971779 20586604 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 7) 2 47140975 8417408 = false := by
  change scan (hit5) (12169196 :: downCost.drop 8) 2 47140975 8417408 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 8) 2 47140975 8417408
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 7) 1 35731214 19827169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 6) 2 47140975 8417408 = false := by
  change scan (hit5) (11409761 :: downCost.drop 7) 2 47140975 8417408 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 7) 2 47140975 8417408
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 6) 1 36126300 19432083 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 5) 2 47140975 8417408 = false := by
  change scan (hit5) (11014675 :: downCost.drop 6) 2 47140975 8417408 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 6) 2 47140975 8417408
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 5) 1 36948121 18610262 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 4) 2 47140975 8417408 = false := by
  change scan (hit5) (10192854 :: downCost.drop 5) 2 47140975 8417408 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 5) 2 47140975 8417408
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 4) 1 38262759 17295624 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 3) 2 47140975 8417408 = false := by
  change scan (hit5) (8878216 :: downCost.drop 4) 2 47140975 8417408 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 4) 2 47140975 8417408
    (by decide) (by decide) down5Chunk109 down5Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 2) 3 55558383 0 = false := by
  change scan (hit5) (8417408 :: downCost.drop 3) 3 55558383 0 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 3) 3 55558383 0
    (by decide) (by decide) down5Chunk80 down5Chunk111

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 18) 2 49623156 5935227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 18) 1 30091203 25467180 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 17) 2 49623156 5935227 = false := by
  change scan (hit5) (19531953 :: downCost.drop 18) 2 49623156 5935227 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 18) 2 49623156 5935227
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 17) 1 30390722 25167661 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 16) 2 49623156 5935227 = false := by
  change scan (hit5) (19232434 :: downCost.drop 17) 2 49623156 5935227 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 17) 2 49623156 5935227
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 16) 1 30882175 24676208 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 15) 2 49623156 5935227 = false := by
  change scan (hit5) (18740981 :: downCost.drop 16) 2 49623156 5935227 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 16) 2 49623156 5935227
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 15) 1 31427511 24130872 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 14) 2 49623156 5935227 = false := by
  change scan (hit5) (18195645 :: downCost.drop 15) 2 49623156 5935227 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 15) 2 49623156 5935227
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 14) 1 31621917 23936466 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 13) 2 49623156 5935227 = false := by
  change scan (hit5) (18001239 :: downCost.drop 14) 2 49623156 5935227 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 14) 2 49623156 5935227
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 13) 1 32695168 22863215 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 12) 2 49623156 5935227 = false := by
  change scan (hit5) (16927988 :: downCost.drop 13) 2 49623156 5935227 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 13) 2 49623156 5935227
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 12) 1 32931104 22627279 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 11) 2 49623156 5935227 = false := by
  change scan (hit5) (16692052 :: downCost.drop 12) 2 49623156 5935227 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 12) 2 49623156 5935227
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 11) 1 33425481 22132902 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 10) 2 49623156 5935227 = false := by
  change scan (hit5) (16197675 :: downCost.drop 11) 2 49623156 5935227 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 11) 2 49623156 5935227
    (by decide) (by decide) down5Chunk127 down5Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 10) 1 33684234 21874149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 9) 2 49623156 5935227 = false := by
  change scan (hit5) (15938922 :: downCost.drop 10) 2 49623156 5935227 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 10) 2 49623156 5935227
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 9) 1 35408735 20149648 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 8) 2 49623156 5935227 = false := by
  change scan (hit5) (14214421 :: downCost.drop 9) 2 49623156 5935227 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 9) 2 49623156 5935227
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 8) 1 37453960 18104423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 7) 2 49623156 5935227 = false := by
  change scan (hit5) (12169196 :: downCost.drop 8) 2 49623156 5935227 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 8) 2 49623156 5935227
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 7) 1 38213395 17344988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 6) 2 49623156 5935227 = false := by
  change scan (hit5) (11409761 :: downCost.drop 7) 2 49623156 5935227 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 7) 2 49623156 5935227
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 6) 1 38608481 16949902 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 5) 2 49623156 5935227 = false := by
  change scan (hit5) (11014675 :: downCost.drop 6) 2 49623156 5935227 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 6) 2 49623156 5935227
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 5) 1 39430302 16128081 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 4) 2 49623156 5935227 = false := by
  change scan (hit5) (10192854 :: downCost.drop 5) 2 49623156 5935227 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 5) 2 49623156 5935227
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 4) 1 40744940 14813443 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 3) 2 49623156 5935227 = false := by
  change scan (hit5) (8878216 :: downCost.drop 4) 2 49623156 5935227 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 4) 2 49623156 5935227
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 3) 1 41205748 14352635 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 2) 2 49623156 5935227 = false := by
  change scan (hit5) (8417408 :: downCost.drop 3) 2 49623156 5935227 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 3) 2 49623156 5935227
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 1) 3 55558383 0 = false := by
  change scan (hit5) (5935227 :: downCost.drop 2) 3 55558383 0 = false
  exact scan_reassemble (hit5) 5935227 (downCost.drop 2) 3 55558383 0
    (by decide) (by decide) down5Chunk112 down5Chunk145

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 18) 2 51262091 4296292 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 18) 1 31730138 23828245 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 17) 2 51262091 4296292 = false := by
  change scan (hit5) (19531953 :: downCost.drop 18) 2 51262091 4296292 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 18) 2 51262091 4296292
    (by decide) (by decide) down5Chunk147 down5Chunk148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 17) 1 32029657 23528726 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 16) 2 51262091 4296292 = false := by
  change scan (hit5) (19232434 :: downCost.drop 17) 2 51262091 4296292 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 17) 2 51262091 4296292
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 16) 1 32521110 23037273 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 15) 2 51262091 4296292 = false := by
  change scan (hit5) (18740981 :: downCost.drop 16) 2 51262091 4296292 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 16) 2 51262091 4296292
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 15) 1 33066446 22491937 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 14) 2 51262091 4296292 = false := by
  change scan (hit5) (18195645 :: downCost.drop 15) 2 51262091 4296292 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 15) 2 51262091 4296292
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 14) 1 33260852 22297531 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 13) 2 51262091 4296292 = false := by
  change scan (hit5) (18001239 :: downCost.drop 14) 2 51262091 4296292 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 14) 2 51262091 4296292
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 13) 1 34334103 21224280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 12) 2 51262091 4296292 = false := by
  change scan (hit5) (16927988 :: downCost.drop 13) 2 51262091 4296292 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 13) 2 51262091 4296292
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 12) 1 34570039 20988344 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 11) 2 51262091 4296292 = false := by
  change scan (hit5) (16692052 :: downCost.drop 12) 2 51262091 4296292 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 12) 2 51262091 4296292
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 11) 1 35064416 20493967 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 10) 2 51262091 4296292 = false := by
  change scan (hit5) (16197675 :: downCost.drop 11) 2 51262091 4296292 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 11) 2 51262091 4296292
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 10) 1 35323169 20235214 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 9) 2 51262091 4296292 = false := by
  change scan (hit5) (15938922 :: downCost.drop 10) 2 51262091 4296292 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 10) 2 51262091 4296292
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 9) 1 37047670 18510713 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 8) 2 51262091 4296292 = false := by
  change scan (hit5) (14214421 :: downCost.drop 9) 2 51262091 4296292 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 9) 2 51262091 4296292
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 8) 1 39092895 16465488 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 7) 2 51262091 4296292 = false := by
  change scan (hit5) (12169196 :: downCost.drop 8) 2 51262091 4296292 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 8) 2 51262091 4296292
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 7) 1 39852330 15706053 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 6) 2 51262091 4296292 = false := by
  change scan (hit5) (11409761 :: downCost.drop 7) 2 51262091 4296292 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 7) 2 51262091 4296292
    (by decide) (by decide) down5Chunk169 down5Chunk170

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 6) 1 40247416 15310967 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 5) 2 51262091 4296292 = false := by
  change scan (hit5) (11014675 :: downCost.drop 6) 2 51262091 4296292 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 6) 2 51262091 4296292
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 5) 1 41069237 14489146 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 4) 2 51262091 4296292 = false := by
  change scan (hit5) (10192854 :: downCost.drop 5) 2 51262091 4296292 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 5) 2 51262091 4296292
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 4) 1 42383875 13174508 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 3) 2 51262091 4296292 = false := by
  change scan (hit5) (8878216 :: downCost.drop 4) 2 51262091 4296292 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 4) 2 51262091 4296292
    (by decide) (by decide) down5Chunk175 down5Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 3) 1 42844683 12713700 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 2) 2 51262091 4296292 = false := by
  change scan (hit5) (8417408 :: downCost.drop 3) 2 51262091 4296292 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 3) 2 51262091 4296292
    (by decide) (by decide) down5Chunk177 down5Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 2) 1 45326864 10231519 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 1) 2 51262091 4296292 = false := by
  change scan (hit5) (5935227 :: downCost.drop 2) 2 51262091 4296292 = false
  exact scan_reassemble (hit5) 5935227 (downCost.drop 2) 2 51262091 4296292
    (by decide) (by decide) down5Chunk179 down5Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 55558383 0 = false := by
  change scan (hit5) (4296292 :: downCost.drop 1) 3 55558383 0 = false
  exact scan_reassemble (hit5) 4296292 (downCost.drop 1) 3 55558383 0
    (by decide) (by decide) down5Chunk146 down5Chunk181

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 241599926 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 241599926 88147755 3 5 18648927 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([4296292,5935227,8417408] : List ℕ).toFinset downCost.toFinset 3 8417408 18648927
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2057329,3505246,4252781,8235293,14538723] : List ℕ).toFinset upCost.toFinset 5 14538723 32589372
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := SparseExchangePoints.answer
