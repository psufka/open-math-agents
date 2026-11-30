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



private def downCost : List ℕ := [5935227,8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private def hit5 (q : ℕ) : Bool := (if q < 39879720 then (if q < 36669877 then (if q < 34791286 then (if q < 34041784 then (if q < 33727145 then (if q < 33573680 then (if q < 33537468 then (if q < 33464902 then (q == 33455012) else (q == 33464902)) else (if q < 33564981 then (q == 33537468) else (q == 33564981))) else (if q < 33646902 then (if q < 33576290 then (q == 33573680) else (q == 33576290)) else (if q < 33677712 then (q == 33646902) else (q == 33677712)))) else (if q < 33906821 then (if q < 33799711 then (if q < 33729755 then (q == 33727145) else (q == 33729755)) else (if q < 33829834 then (q == 33799711) else (q == 33829834))) else (if q < 33939955 then (if q < 33909145 then (q == 33906821) else (q == 33909145)) else (if q < 33940169 then (q == 33939955) else (q == 33940169))))) else (if q < 34477290 then (if q < 34323825 then (if q < 34202412 then (if q < 34060286 then (q == 34041784) else (q == 34060286)) else (if q < 34212182 then (q == 34202412) else (q == 34212182))) else (if q < 34365647 then (if q < 34348908 then (q == 34323825) else (q == 34348908)) else (if q < 34465726 then (q == 34365647) else (q == 34465726)))) else (if q < 34654356 then (if q < 34549249 then (if q < 34545654 then (q == 34477290) else (q == 34545654)) else (if q < 34577369 then (q == 34549249) else (q == 34577369))) else (if q < 34674468 then (if q < 34658683 then (q == 34654356) else (q == 34658683)) else (if q < 34689493 then (q == 34674468) else (if q < 34699119 then (q == 34689493) else (q == 34699119))))))) else (if q < 35813564 then (if q < 35538821 then (if q < 35064062 then (if q < 34910597 then (if q < 34807821 then (q == 34791286) else (q == 34807821)) else (if q < 34951950 then (q == 34910597) else (q == 34951950))) else (if q < 35310360 then (if q < 35164141 then (q == 35064062) else (q == 35164141)) else (if q < 35422003 then (q == 35310360) else (q == 35422003)))) else (if q < 35671071 then (if q < 35657489 then (if q < 35561637 then (q == 35538821) else (q == 35561637)) else (if q < 35660099 then (q == 35657489) else (q == 35660099))) else (if q < 35766702 then (if q < 35701881 then (q == 35671071) else (q == 35701881)) else (if q < 35796825 then (q == 35766702) else (if q < 35810954 then (q == 35796825) else (q == 35810954)))))) else (if q < 36169403 then (if q < 35964338 then (if q < 35906946 then (if q < 35876136 then (q == 35813564) else (q == 35876136)) else (if q < 35913643 then (q == 35906946) else (q == 35913643))) else (if q < 36106600 then (if q < 35997166 then (q == 35964338) else (q == 35997166)) else (if q < 36137410 then (q == 36106600) else (q == 36137410)))) else (if q < 36425136 then (if q < 36399867 then (if q < 36322748 then (q == 36169403) else (q == 36322748)) else (if q < 36407634 then (q == 36399867) else (q == 36407634))) else (if q < 36544360 then (if q < 36432717 then (q == 36425136) else (q == 36432717)) else (if q < 36561099 then (q == 36544360) else (if q < 36661178 then (q == 36561099) else (q == 36661178)))))))) else (if q < 38431803 then (if q < 37547493 then (if q < 37147402 then (if q < 36854135 then (if q < 36758277 then (if q < 36744701 then (q == 36669877) else (q == 36744701)) else (if q < 36823342 then (q == 36758277) else (q == 36823342))) else (if q < 37009554 then (if q < 36884945 then (q == 36854135) else (q == 36884945)) else (if q < 37118988 then (q == 37009554) else (q == 37118988)))) else (if q < 37437524 then (if q < 37412255 then (if q < 37149798 then (q == 37147402) else (q == 37149798)) else (if q < 37419415 then (q == 37412255) else (q == 37419415))) else (if q < 37505812 then (if q < 37445105 then (q == 37437524) else (q == 37445105)) else (if q < 37528628 then (q == 37505812) else (q == 37528628))))) else (if q < 37770665 then (if q < 37668872 then (if q < 37638062 then (if q < 37572880 then (q == 37547493) else (q == 37572880)) else (if q < 37645446 then (q == 37638062) else (q == 37645446))) else (if q < 37757089 then (if q < 37754880 then (q == 37668872) else (q == 37754880)) else (if q < 37768055 then (q == 37757089) else (q == 37768055)))) else (if q < 37897333 then (if q < 37866523 then (if q < 37785690 then (q == 37770665) else (q == 37785690)) else (if q < 37880634 then (q == 37866523) else (q == 37880634))) else (if q < 38048147 then (if q < 37931329 then (q == 37897333) else (q == 37931329)) else (if q < 38159790 then (q == 38048147) else (if q < 38343861 then (q == 38159790) else (q == 38343861))))))) else (if q < 39116789 then (if q < 38746562 then (if q < 38559881 then (if q < 38484105 then (if q < 38453295 then (q == 38431803) else (q == 38453295)) else (if q < 38518200 then (q == 38484105) else (q == 38518200))) else (if q < 38628169 then (if q < 38585268 then (q == 38559881) else (q == 38585268)) else (if q < 38636868 then (q == 38628169) else (q == 38636868)))) else (if q < 38893022 then (if q < 38867332 then (if q < 38790333 then (q == 38746562) else (q == 38790333)) else (if q < 38890412 then (q == 38867332) else (q == 38890412))) else (if q < 39020797 then (if q < 38976545 then (q == 38893022) else (q == 38976545)) else (if q < 39085979 then (q == 39020797) else (if q < 39093363 then (q == 39085979) else (q == 39093363)))))) else (if q < 39614867 then (if q < 39404515 then (if q < 39233607 then (if q < 39202797 then (q == 39116789) else (q == 39202797)) else (if q < 39379246 then (q == 39233607) else (q == 39379246))) else (if q < 39521333 then (if q < 39496064 then (q == 39404515) else (q == 39496064)) else (if q < 39612437 then (q == 39521333) else (q == 39612437)))) else (if q < 39752681 then (if q < 39721871 then (if q < 39640557 then (q == 39614867) else (q == 39640557)) else (if q < 39724080 then (q == 39721871) else (q == 39724080))) else (if q < 39833514 then (if q < 39768332 then (q == 39752681) else (q == 39768332)) else (if q < 39840898 then (q == 39833514) else (if q < 39864324 then (q == 39840898) else (q == 39864324))))))))) else (if q < 43750844 then (if q < 41849035 then (if q < 40734259 then (if q < 40515612 then (if q < 40033185 then (if q < 39981142 then (if q < 39950332 then (q == 39879720) else (q == 39950332)) else (if q < 40015138 then (q == 39981142) else (q == 40015138))) else (if q < 40243599 then (if q < 40126781 then (q == 40033185) else (q == 40126781)) else (if q < 40398794 then (q == 40243599) else (q == 40398794)))) else (if q < 40627255 then (if q < 40552259 then (if q < 40526872 then (q == 40515612) else (q == 40526872)) else (if q < 40624825 then (q == 40552259) else (q == 40624825))) else (if q < 40669077 then (if q < 40643690 then (q == 40627255) else (q == 40643690)) else (if q < 40727213 then (q == 40669077) else (q == 40727213))))) else (if q < 41169788 then (if q < 40867457 then (if q < 40780720 then (if q < 40765069 then (q == 40734259) else (q == 40765069)) else (if q < 40836647 then (q == 40780720) else (q == 40836647))) else (if q < 41060354 then (if q < 41027526 then (q == 40867457) else (q == 41027526)) else (if q < 41129914 then (q == 41060354) else (q == 41129914)))) else (if q < 41463055 then (if q < 41214027 then (if q < 41200598 then (q == 41169788) else (q == 41200598)) else (if q < 41367492 then (q == 41214027) else (q == 41367492))) else (if q < 41739601 then (if q < 41488324 then (q == 41463055) else (q == 41488324)) else (if q < 41807889 then (q == 41739601) else (if q < 41846711 then (q == 41807889) else (q == 41846711))))))) else (if q < 42482603 then (if q < 42116994 then (if q < 41963529 then (if q < 41917323 then (if q < 41879845 then (q == 41849035) else (q == 41879845)) else (if q < 41948133 then (q == 41917323) else (q == 41948133))) else (if q < 42070132 then (if q < 42000176 then (q == 41963529) else (q == 42000176)) else (if q < 42072742 then (q == 42070132) else (q == 42072742)))) else (if q < 42210376 then (if q < 42179566 then (if q < 42142302 then (q == 42116994) else (q == 42142302)) else (if q < 42182176 then (q == 42179566) else (q == 42182176))) else (if q < 42212986 then (if q < 42210590 then (q == 42210376) else (q == 42210590)) else (if q < 42472833 then (q == 42212986) else (if q < 42475443 then (q == 42472833) else (q == 42475443)))))) else (if q < 42864529 then (if q < 42636068 then (if q < 42594246 then (if q < 42500712 then (q == 42482603) else (q == 42500712)) else (if q < 42610681 then (q == 42594246) else (q == 42610681))) else (if q < 42747711 then (if q < 42711064 then (q == 42636068) else (q == 42711064)) else (if q < 42820277 then (q == 42747711) else (q == 42820277)))) else (if q < 43494991 then (if q < 42960521 then (if q < 42929711 then (q == 42864529) else (q == 42929711)) else (if q < 43222978 then (q == 42960521) else (q == 43222978))) else (if q < 43623069 then (if q < 43597379 then (q == 43494991) else (q == 43597379)) else (if q < 43648456 then (q == 43623069) else (if q < 43706592 then (q == 43648456) else (q == 43706592)))))))) else (if q < 47791754 then (if q < 45096373 then (if q < 44109293 then (if q < 43930520 then (if q < 43823410 then (if q < 43816026 then (q == 43750844) else (q == 43816026)) else (if q < 43846836 then (q == 43823410) else (q == 43846836))) else (if q < 43963654 then (if q < 43932844 then (q == 43930520) else (q == 43932844)) else (if q < 44083985 then (q == 43963654) else (q == 44083985)))) else (if q < 44763232 then (if q < 44609767 then (if q < 44226111 then (q == 44109293) else (q == 44226111)) else (if q < 44678055 then (q == 44609767) else (q == 44678055))) else (if q < 44940298 then (if q < 44831520 then (q == 44763232) else (q == 44831520)) else (if q < 44942908 then (q == 44940298) else (if q < 45093763 then (q == 44942908) else (q == 45093763)))))) else (if q < 46576758 then (if q < 45843908 then (if q < 45707945 then (if q < 45690443 then (q == 45096373) else (q == 45690443)) else (if q < 45790401 then (q == 45707945) else (q == 45790401))) else (if q < 45930645 then (if q < 45899835 then (q == 45843908) else (q == 45899835)) else (if q < 46193102 then (q == 45930645) else (q == 46193102)))) else (if q < 46830302 then (if q < 46730223 then (if q < 46693576 then (q == 46576758) else (q == 46693576)) else (if q < 46802789 then (q == 46730223) else (q == 46802789))) else (if q < 46912223 then (if q < 46847041 then (q == 46830302) else (q == 46847041)) else (if q < 46943033 then (q == 46912223) else (if q < 47205490 then (q == 46943033) else (q == 47205490))))))) else (if q < 52496532 then (if q < 50010022 then (if q < 48914111 then (if q < 48804142 then (if q < 48660567 then (q == 47791754) else (q == 48660567)) else (if q < 48814032 then (q == 48804142) else (q == 48814032))) else (if q < 49826420 then (if q < 49672955 then (q == 48914111) else (q == 49672955)) else (if q < 49926499 then (q == 49826420) else (q == 49926499)))) else (if q < 50771133 then (if q < 50150266 then (if q < 50119456 then (q == 50010022) else (q == 50119456)) else (if q < 50412723 then (q == 50150266) else (q == 50412723))) else (if q < 52093831 then (if q < 51893490 then (q == 50771133) else (q == 51893490)) else (if q < 52203265 then (q == 52093831) else (if q < 52234075 then (q == 52203265) else (q == 52234075)))))) else (if q < 55073210 then (if q < 53215653 then (if q < 53033653 then (if q < 52880188 then (q == 52496532) else (q == 52880188)) else (if q < 53106219 then (q == 53033653) else (q == 53106219))) else (if q < 53508920 then (if q < 53246463 then (q == 53215653) else (q == 53246463)) else (if q < 54963997 then (q == 53508920) else (q == 54963997)))) else (if q < 55475911 then (if q < 55182644 then (if q < 55117462 then (q == 55073210) else (q == 55117462)) else (if q < 55213454 then (q == 55182644) else (q == 55213454))) else (if q < 56129850 then (if q < 55976385 then (q == 55475911) else (q == 55976385)) else (if q < 57943376 then (q == 56129850) else (if q < 58096841 then (q == 57943376) else (q == 58096841))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 239061468 33423705 hit5) (upCost.drop 0) 5 57262508 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 3) 4 58096841 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 4) 3 49218625 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 4) 2 39025771 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 3) 3 49218625 8878216 = false := by
  change scan (hit5) (10192854 :: downCost.drop 4) 3 49218625 8878216 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 4) 3 49218625 8878216
    (by decide) (by decide) down5Chunk1 down5Chunk2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 2) 4 58096841 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 3) 4 58096841 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 3) 4 58096841 0
    (by decide) (by decide) down5Chunk0 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 4) 3 49679433 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 4) 2 39486579 18610262 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 3) 3 49679433 8417408 = false := by
  change scan (hit5) (10192854 :: downCost.drop 4) 3 49679433 8417408 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 4) 3 49679433 8417408
    (by decide) (by decide) down5Chunk5 down5Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 3) 2 40801217 17295624 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 2) 3 49679433 8417408 = false := by
  change scan (hit5) (8878216 :: downCost.drop 3) 3 49679433 8417408 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 3) 3 49679433 8417408
    (by decide) (by decide) down5Chunk7 down5Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 1) 4 58096841 0 = false := by
  change scan (hit5) (8417408 :: downCost.drop 2) 4 58096841 0 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 2) 4 58096841 0
    (by decide) (by decide) down5Chunk4 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 6) 3 52161614 5935227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 6) 2 40751853 17344988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 5) 3 52161614 5935227 = false := by
  change scan (hit5) (11409761 :: downCost.drop 6) 3 52161614 5935227 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 6) 3 52161614 5935227
    (by decide) (by decide) down5Chunk11 down5Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 5) 2 41146939 16949902 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 4) 3 52161614 5935227 = false := by
  change scan (hit5) (11014675 :: downCost.drop 5) 3 52161614 5935227 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 5) 3 52161614 5935227
    (by decide) (by decide) down5Chunk13 down5Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 4) 2 41968760 16128081 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 3) 3 52161614 5935227 = false := by
  change scan (hit5) (10192854 :: downCost.drop 4) 3 52161614 5935227 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 4) 3 52161614 5935227
    (by decide) (by decide) down5Chunk15 down5Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 5) 2 43283398 14813443 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 5) 1 32268723 25828118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 4) 2 43283398 14813443 = false := by
  change scan (hit5) (11014675 :: downCost.drop 5) 2 43283398 14813443 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 5) 2 43283398 14813443
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 4) 1 33090544 25006297 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 3) 2 43283398 14813443 = false := by
  change scan (hit5) (10192854 :: downCost.drop 4) 2 43283398 14813443 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 4) 2 43283398 14813443
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 2) 3 52161614 5935227 = false := by
  change scan (hit5) (8878216 :: downCost.drop 3) 3 52161614 5935227 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 3) 3 52161614 5935227
    (by decide) (by decide) down5Chunk17 down5Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 7) 2 43744206 14352635 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 7) 1 31575010 26521831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 6) 2 43744206 14352635 = false := by
  change scan (hit5) (12169196 :: downCost.drop 7) 2 43744206 14352635 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 7) 2 43744206 14352635
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 6) 1 32334445 25762396 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 5) 2 43744206 14352635 = false := by
  change scan (hit5) (11409761 :: downCost.drop 6) 2 43744206 14352635 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 6) 2 43744206 14352635
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 5) 1 32729531 25367310 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 4) 2 43744206 14352635 = false := by
  change scan (hit5) (11014675 :: downCost.drop 5) 2 43744206 14352635 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 5) 2 43744206 14352635
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 4) 1 33551352 24545489 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 3) 2 43744206 14352635 = false := by
  change scan (hit5) (10192854 :: downCost.drop 4) 2 43744206 14352635 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 4) 2 43744206 14352635
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 3) 1 34865990 23230851 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 2) 2 43744206 14352635 = false := by
  change scan (hit5) (8878216 :: downCost.drop 3) 2 43744206 14352635 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 3) 2 43744206 14352635
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 1) 3 52161614 5935227 = false := by
  change scan (hit5) (8417408 :: downCost.drop 2) 3 52161614 5935227 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 2) 3 52161614 5935227
    (by decide) (by decide) down5Chunk23 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 4 58096841 0 = false := by
  change scan (hit5) (5935227 :: downCost.drop 1) 4 58096841 0 = false
  exact scan_reassemble (hit5) 5935227 (downCost.drop 1) 4 58096841 0
    (by decide) (by decide) down5Chunk10 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239061468 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239061468 90686213 4 5 33423705 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([5935227,8417408,8878216,10192854] : List ℕ).toFinset downCost.toFinset 4 10192854 33423705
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H4 := SparseExchangePoints.answer
