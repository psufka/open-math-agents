import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 239061468+90686213 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 42182176 then (if q < 39864324 then (if q < 38867332 then (if q < 38343861 then (if q < 37866523 then (if q < 37768055 then (if q < 37757089 then (q == 37754880) else (q == 37757089)) else (if q < 37770665 then (q == 37768055) else (if q < 37785690 then (q == 37770665) else (q == 37785690)))) else (if q < 37931329 then (if q < 37880634 then (q == 37866523) else (if q < 37897333 then (q == 37880634) else (q == 37897333))) else (if q < 38048147 then (q == 37931329) else (if q < 38159790 then (q == 38048147) else (q == 38159790))))) else (if q < 38559881 then (if q < 38453295 then (if q < 38431803 then (q == 38343861) else (q == 38431803)) else (if q < 38484105 then (q == 38453295) else (if q < 38518200 then (q == 38484105) else (q == 38518200)))) else (if q < 38636868 then (if q < 38585268 then (q == 38559881) else (if q < 38628169 then (q == 38585268) else (q == 38628169))) else (if q < 38746562 then (q == 38636868) else (if q < 38790333 then (q == 38746562) else (q == 38790333)))))) else (if q < 39404515 then (if q < 39085979 then (if q < 38893022 then (if q < 38890412 then (q == 38867332) else (q == 38890412)) else (if q < 38976545 then (q == 38893022) else (if q < 39020797 then (q == 38976545) else (q == 39020797)))) else (if q < 39202797 then (if q < 39093363 then (q == 39085979) else (if q < 39116789 then (q == 39093363) else (q == 39116789))) else (if q < 39233607 then (q == 39202797) else (if q < 39379246 then (q == 39233607) else (q == 39379246))))) else (if q < 39721871 then (if q < 39612437 then (if q < 39496064 then (q == 39404515) else (if q < 39521333 then (q == 39496064) else (q == 39521333))) else (if q < 39614867 then (q == 39612437) else (if q < 39640557 then (q == 39614867) else (q == 39640557)))) else (if q < 39768332 then (if q < 39724080 then (q == 39721871) else (if q < 39752681 then (q == 39724080) else (q == 39752681))) else (if q < 39833514 then (q == 39768332) else (if q < 39840898 then (q == 39833514) else (q == 39840898))))))) else (if q < 41027526 then (if q < 40552259 then (if q < 40033185 then (if q < 39950332 then (if q < 39879720 then (q == 39864324) else (q == 39879720)) else (if q < 39981142 then (q == 39950332) else (if q < 40015138 then (q == 39981142) else (q == 40015138)))) else (if q < 40398794 then (if q < 40126781 then (q == 40033185) else (if q < 40243599 then (q == 40126781) else (q == 40243599))) else (if q < 40515612 then (q == 40398794) else (if q < 40526872 then (q == 40515612) else (q == 40526872))))) else (if q < 40727213 then (if q < 40627255 then (if q < 40624825 then (q == 40552259) else (q == 40624825)) else (if q < 40643690 then (q == 40627255) else (if q < 40669077 then (q == 40643690) else (q == 40669077)))) else (if q < 40780720 then (if q < 40734259 then (q == 40727213) else (if q < 40765069 then (q == 40734259) else (q == 40765069))) else (if q < 40836647 then (q == 40780720) else (if q < 40867457 then (q == 40836647) else (q == 40867457)))))) else (if q < 41846711 then (if q < 41214027 then (if q < 41129914 then (if q < 41060354 then (q == 41027526) else (q == 41060354)) else (if q < 41169788 then (q == 41129914) else (if q < 41200598 then (q == 41169788) else (q == 41200598)))) else (if q < 41488324 then (if q < 41367492 then (q == 41214027) else (if q < 41463055 then (q == 41367492) else (q == 41463055))) else (if q < 41739601 then (q == 41488324) else (if q < 41807889 then (q == 41739601) else (q == 41807889))))) else (if q < 42000176 then (if q < 41917323 then (if q < 41849035 then (q == 41846711) else (if q < 41879845 then (q == 41849035) else (q == 41879845))) else (if q < 41948133 then (q == 41917323) else (if q < 41963529 then (q == 41948133) else (q == 41963529)))) else (if q < 42116994 then (if q < 42070132 then (q == 42000176) else (if q < 42072742 then (q == 42070132) else (q == 42072742))) else (if q < 42142302 then (q == 42116994) else (if q < 42179566 then (q == 42142302) else (q == 42179566)))))))) else (if q < 45899835 then (if q < 43706592 then (if q < 42711064 then (if q < 42475443 then (if q < 42210590 then (if q < 42210376 then (q == 42182176) else (q == 42210376)) else (if q < 42212986 then (q == 42210590) else (if q < 42472833 then (q == 42212986) else (q == 42472833)))) else (if q < 42594246 then (if q < 42482603 then (q == 42475443) else (if q < 42500712 then (q == 42482603) else (q == 42500712))) else (if q < 42610681 then (q == 42594246) else (if q < 42636068 then (q == 42610681) else (q == 42636068))))) else (if q < 42960521 then (if q < 42820277 then (if q < 42747711 then (q == 42711064) else (q == 42747711)) else (if q < 42864529 then (q == 42820277) else (if q < 42929711 then (q == 42864529) else (q == 42929711)))) else (if q < 43597379 then (if q < 43222978 then (q == 42960521) else (if q < 43494991 then (q == 43222978) else (q == 43494991))) else (if q < 43623069 then (q == 43597379) else (if q < 43648456 then (q == 43623069) else (q == 43648456)))))) else (if q < 44609767 then (if q < 43930520 then (if q < 43816026 then (if q < 43750844 then (q == 43706592) else (q == 43750844)) else (if q < 43823410 then (q == 43816026) else (if q < 43846836 then (q == 43823410) else (q == 43846836)))) else (if q < 44083985 then (if q < 43932844 then (q == 43930520) else (if q < 43963654 then (q == 43932844) else (q == 43963654))) else (if q < 44109293 then (q == 44083985) else (if q < 44226111 then (q == 44109293) else (q == 44226111))))) else (if q < 45093763 then (if q < 44831520 then (if q < 44678055 then (q == 44609767) else (if q < 44763232 then (q == 44678055) else (q == 44763232))) else (if q < 44940298 then (q == 44831520) else (if q < 44942908 then (q == 44940298) else (q == 44942908)))) else (if q < 45707945 then (if q < 45096373 then (q == 45093763) else (if q < 45690443 then (q == 45096373) else (q == 45690443))) else (if q < 45790401 then (q == 45707945) else (if q < 45843908 then (q == 45790401) else (q == 45843908))))))) else (if q < 50412723 then (if q < 47205490 then (if q < 46730223 then (if q < 46193102 then (if q < 45930645 then (q == 45899835) else (q == 45930645)) else (if q < 46576758 then (q == 46193102) else (if q < 46693576 then (q == 46576758) else (q == 46693576)))) else (if q < 46847041 then (if q < 46802789 then (q == 46730223) else (if q < 46830302 then (q == 46802789) else (q == 46830302))) else (if q < 46912223 then (q == 46847041) else (if q < 46943033 then (q == 46912223) else (q == 46943033))))) else (if q < 49672955 then (if q < 48804142 then (if q < 47791754 then (q == 47205490) else (if q < 48660567 then (q == 47791754) else (q == 48660567))) else (if q < 48814032 then (q == 48804142) else (if q < 48914111 then (q == 48814032) else (q == 48914111)))) else (if q < 50010022 then (if q < 49826420 then (q == 49672955) else (if q < 49926499 then (q == 49826420) else (q == 49926499))) else (if q < 50119456 then (q == 50010022) else (if q < 50150266 then (q == 50119456) else (q == 50150266)))))) else (if q < 53246463 then (if q < 52234075 then (if q < 51893490 then (if q < 50771133 then (q == 50412723) else (q == 50771133)) else (if q < 52093831 then (q == 51893490) else (if q < 52203265 then (q == 52093831) else (q == 52203265)))) else (if q < 53033653 then (if q < 52496532 then (q == 52234075) else (if q < 52880188 then (q == 52496532) else (q == 52880188))) else (if q < 53106219 then (q == 53033653) else (if q < 53215653 then (q == 53106219) else (q == 53215653))))) else (if q < 55213454 then (if q < 55073210 then (if q < 53508920 then (q == 53246463) else (if q < 54963997 then (q == 53508920) else (q == 54963997))) else (if q < 55117462 then (q == 55073210) else (if q < 55182644 then (q == 55117462) else (q == 55182644)))) else (if q < 56129850 then (if q < 55475911 then (q == 55213454) else (if q < 55976385 then (q == 55475911) else (q == 55976385))) else (if q < 57943376 then (q == 56129850) else (if q < 58096841 then (q == 57943376) else (q == 58096841)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 239061468 37719997 hit5) (upCost.drop 0) 5 52966216 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 2) 5 58096841 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 2) 4 52161614 5935227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 1) 5 58096841 0 = false := by
  change scan (hit5) (5935227 :: downCost.drop 2) 5 58096841 0 = false
  exact scan_reassemble (hit5) 5935227 (downCost.drop 2) 5 58096841 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 3) 4 53800549 4296292 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 3) 3 45383141 12713700 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 2) 4 53800549 4296292 = false := by
  change scan (hit5) (8417408 :: downCost.drop 3) 4 53800549 4296292 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 3) 4 53800549 4296292
    (by decide) (by decide) down5Chunk3 down5Chunk4

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 4) 3 47865322 10231519 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 4) 2 38987106 19109735 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 3) 3 47865322 10231519 = false := by
  change scan (hit5) (8878216 :: downCost.drop 4) 3 47865322 10231519 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 4) 3 47865322 10231519
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 3) 2 39447914 18648927 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 2) 3 47865322 10231519 = false := by
  change scan (hit5) (8417408 :: downCost.drop 3) 3 47865322 10231519 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 3) 3 47865322 10231519
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 1) 4 53800549 4296292 = false := by
  change scan (hit5) (5935227 :: downCost.drop 2) 4 53800549 4296292 = false
  exact scan_reassemble (hit5) 5935227 (downCost.drop 2) 4 53800549 4296292
    (by decide) (by decide) down5Chunk5 down5Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 5 58096841 0 = false := by
  change scan (hit5) (4296292 :: downCost.drop 1) 5 58096841 0 = false
  exact scan_reassemble (hit5) 4296292 (downCost.drop 1) 5 58096841 0
    (by decide) (by decide) down5Chunk2 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=5) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239061468 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239061468 90686213 5 5 37719997 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([4296292,5935227,8417408,8878216,10192854] : List ℕ).toFinset downCost.toFinset 5 10192854 37719997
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H4 := SparseExchangePoints.answer
