import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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



private def downCost : List ℕ := [0,656109,2538458,4296292,5935227,8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
private def upCost : List ℕ := [2057329,3505246,4252781,8235293,14538723,16505714,17518102,19601911,27541801,31268072,37936445,39341263,42224260,46736382,53114776,58180409,63496485,67183676,72935269,81029235,85264088,94122302,105950351,108419965,121306536,123993936,132282514,138000373,146872428,159268018,165714979,169002032,175705131,196873300,211898142,219693617,235866323,244249890,257205767,284527650,289268889,334452447,350551855,378586923,396149027,414281686,420454805,439367244,472225897,492764328,513935738,521135758,543171188,565869837,581377226,589244881,638077506,680956732,689777063,707666310,735129395,763360027,772943249,832296244,852799549,884243361,927477187,983672343,1030394197,1091062896,1141455514,1180357871,1220227359,1247352158,1302931448,1345798233,1374948134]
private def queries : List ℕ := [293145297,293784923,293951818,296209826,296391046,296967323,297117031,297440133,297852077,298297341,298446465,300821654]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 239061468+61760186 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 17804196 then (if q < 15157958 then (if q < 13949865 then (if q < 13710041 then (if q < 13536360 then (if q < 13490406 then (q == 13462016) else (if q < 13530304 then (q == 13490406) else (q == 13530304))) else (if q < 13643423 then (q == 13536360) else (if q < 13646033 then (q == 13643423) else (q == 13646033)))) else (if q < 13821684 then (if q < 13792547 then (q == 13710041) else (if q < 13795157 then (q == 13792547) else (q == 13795157))) else (if q < 13938502 then (if q < 13863662 then (q == 13821684) else (q == 13863662)) else (if q < 13948304 then (q == 13938502) else (q == 13948304))))) else (if q < 14422675 then (if q < 14099573 then (if q < 14030557 then (q == 13949865) else (if q < 14066683 then (q == 14030557) else (q == 14066683))) else (if q < 14216391 then (q == 14099573) else (if q < 14393568 then (q == 14216391) else (q == 14393568)))) else (if q < 14722429 then (if q < 14539493 then (q == 14422675) else (if q < 14542692 then (q == 14539493) else (q == 14542692))) else (if q < 14834619 then (if q < 14824817 then (q == 14722429) else (q == 14824817)) else (if q < 14951437 then (q == 14834619) else (q == 14951437)))))) else (if q < 16288565 then (if q < 15545825 then (if q < 15396701 then (if q < 15276177 then (q == 15157958) else (if q < 15279883 then (q == 15276177) else (q == 15279883))) else (if q < 15429007 then (q == 15396701) else (if q < 15457397 then (q == 15429007) else (q == 15457397)))) else (if q < 16033674 then (if q < 15837205 then (q == 15545825) else (if q < 15905493 then (q == 15837205) else (q == 15905493))) else (if q < 16170346 then (if q < 16167736 then (q == 16033674) else (q == 16167736)) else (if q < 16183382 then (q == 16170346) else (q == 16183382))))) else (if q < 17046062 then (if q < 16506484 then (if q < 16431269 then (q == 16288565) else (if q < 16469785 then (q == 16431269) else (q == 16469785))) else (if q < 16917881 then (q == 16506484) else (if q < 16918428 then (q == 16917881) else (q == 16918428)))) else (if q < 17237790 then (if q < 17070895 then (q == 17046062) else (if q < 17195770 then (q == 17070895) else (q == 17195770))) else (if q < 17512816 then (if q < 17363692 then (q == 17237790) else (q == 17363692)) else (if q < 17518872 then (q == 17512816) else (q == 17518872))))))) else (if q < 22337104 then (if q < 20253295 then (if q < 19154704 then (if q < 18376080 then (if q < 17921014 then (q == 17804196) else (if q < 17930816 then (q == 17921014) else (q == 17930816))) else (if q < 18515078 then (q == 18376080) else (if q < 18525204 then (q == 18515078) else (q == 18525204)))) else (if q < 19527466 then (if q < 19321599 then (q == 19154704) else (if q < 19495798 then (q == 19321599) else (q == 19495798))) else (if q < 19888005 then (if q < 19677018 then (q == 19527466) else (q == 19677018)) else (if q < 20167092 then (q == 19888005) else (q == 20167092))))) else (if q < 21494457 then (if q < 20726105 then (if q < 20333987 then (q == 20253295) else (if q < 20403003 then (q == 20333987) else (q == 20403003))) else (if q < 20900393 then (q == 20726105) else (if q < 21138049 then (q == 20900393) else (q == 21138049)))) else (if q < 21732437 then (if q < 21579607 then (q == 21494457) else (if q < 21583313 then (q == 21579607) else (q == 21583313))) else (if q < 22134083 then (if q < 21760827 then (q == 21732437) else (q == 21760827)) else (if q < 22300978 then (q == 22134083) else (q == 22300978)))))) else (if q < 24558986 then (if q < 23349492 then (if q < 22773215 then (if q < 22486812 then (q == 22337104) else (if q < 22591995 then (q == 22486812) else (q == 22591995))) else (if q < 22809914 then (q == 22773215) else (if q < 23221858 then (q == 22809914) else (q == 23221858)))) else (if q < 23816246 then (if q < 23499200 then (q == 23349492) else (if q < 23667122 then (q == 23499200) else (q == 23667122))) else (if q < 24107626 then (if q < 23822302 then (q == 23816246) else (q == 23822302)) else (if q < 24234246 then (q == 24107626) else (q == 24234246))))) else (if q < 25789293 then (if q < 24828634 then (if q < 24679510 then (q == 24558986) else (if q < 24740206 then (q == 24679510) else (q == 24740206))) else (if q < 25316483 then (q == 24828634) else (if q < 25466191 then (q == 25316483) else (q == 25466191)))) else (if q < 26646501 then (if q < 26191435 then (q == 25789293) else (if q < 26201237 then (q == 26191435) else (q == 26201237))) else (if q < 27203823 then (if q < 26795625 then (q == 26646501) else (q == 26795625)) else (if q < 29170814 then (q == 27203823) else (q == 29170814))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 239061468 13426086 hit5) (upCost.drop 0) 5 48334100 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 5 29170814 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=5) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239061468 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239061468 61760186 5 5 13426086 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([0,656109,2538458,4296292,5935227] : List ℕ).toFinset downCost.toFinset 5 5935227 13426086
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
private theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro x y hx hy same lower upper q hq
  have fixed : y.card=5 := by omega
  exact row5 x y hx hy (by omega) fixed hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H4 := SparseExchangePoints.answer
