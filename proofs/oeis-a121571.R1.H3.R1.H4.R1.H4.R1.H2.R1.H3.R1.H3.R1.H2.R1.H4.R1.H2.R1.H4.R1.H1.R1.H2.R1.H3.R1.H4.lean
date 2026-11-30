import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1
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



private def downCost : List ℕ := [11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
private def upCost : List ℕ := [2057329,3505246,4252781,8235293,14538723,16505714,17518102,19601911,27541801,31268072,37936445,39341263,42224260,46736382,53114776,58180409,63496485,67183676,72935269,81029235,85264088,94122302,105950351,108419965,121306536,123993936,132282514,138000373,146872428,159268018,165714979,169002032,175705131,196873300,211898142,219693617,235866323,244249890,257205767,284527650,289268889,334452447,350551855,378586923,396149027,414281686,420454805,439367244,472225897,492764328,513935738,521135758,543171188,565869837,581377226,589244881,638077506,680956732,689777063,707666310,735129395,763360027,772943249,832296244,852799549,884243361,927477187,983672343,1030394197,1091062896,1141455514,1180357871,1220227359,1247352158,1302931448,1345798233,1374948134]
private def queries : List ℕ := [341276146,342458632,347021483]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 245652804+101368679 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 41933179 then (if q < 37948057 then (if q < 36206579 then (if q < 35422074 then (if q < 35024414 then (if q < 34790340 then (if q < 34684372 then (q == 34681762) else (if q < 34693958 then (q == 34684372) else (q == 34693958))) else (if q < 34938003 then (if q < 34854470 then (q == 34790340) else (q == 34854470)) else (if q < 35005713 then (q == 34938003) else (q == 35005713)))) else (if q < 35254878 then (if q < 35116713 then (if q < 35095643 then (q == 35024414) else (q == 35095643)) else (if q < 35234174 then (q == 35116713) else (q == 35234174))) else (if q < 35320264 then (if q < 35271144 then (q == 35254878) else (q == 35271144)) else (if q < 35348433 then (q == 35320264) else (q == 35348433))))) else (if q < 35864248 then (if q < 35687505 then (if q < 35459943 then (q == 35422074) else (if q < 35582507 then (q == 35459943) else (q == 35582507))) else (if q < 35752605 then (if q < 35706346 then (q == 35687505) else (q == 35706346)) else (if q < 35755215 then (q == 35752605) else (q == 35755215)))) else (if q < 36018036 then (if q < 35953293 then (if q < 35866858 then (q == 35864248) else (q == 35866858)) else (if q < 36002413 then (q == 35953293) else (q == 36002413))) else (if q < 36098776 then (if q < 36018679 then (q == 36018036) else (q == 36018679)) else (if q < 36120489 then (q == 36098776) else (q == 36120489)))))) else (if q < 37030424 then (if q < 36581648 then (if q < 36453630 then (if q < 36207478 then (q == 36206579) else (if q < 36435040 then (q == 36207478) else (q == 36435040))) else (if q < 36502750 then (if q < 36472331 then (q == 36453630) else (q == 36472331)) else (if q < 36530919 then (q == 36502750) else (q == 36530919)))) else (if q < 36765571 then (if q < 36700828 then (if q < 36589185 then (q == 36581648) else (q == 36589185)) else (if q < 36764993 then (q == 36700828) else (q == 36764993))) else (if q < 36869991 then (if q < 36768181 then (q == 36765571) else (q == 36768181)) else (if q < 37021812 then (q == 36869991) else (q == 37021812))))) else (if q < 37389065 then (if q < 37201165 then (if q < 37111164 then (q == 37030424) else (if q < 37200522 then (q == 37111164) else (q == 37200522))) else (if q < 37219866 then (if q < 37218967 then (q == 37201165) else (q == 37218967)) else (if q < 37221869 then (q == 37219866) else (q == 37221869)))) else (if q < 37617526 then (if q < 37549498 then (if q < 37450330 then (q == 37389065) else (q == 37450330)) else (if q < 37601573 then (q == 37549498) else (q == 37601573))) else (if q < 37673337 then (if q < 37654496 then (q == 37617526) else (q == 37654496)) else (if q < 37777959 then (q == 37673337) else (q == 37777959))))))) else (if q < 39679564 then (if q < 38784637 then (if q < 38231430 then (if q < 38034200 then (if q < 37950667 then (q == 37948057) else (if q < 37969404 then (q == 37950667) else (q == 37969404))) else (if q < 38204298 then (if q < 38037102 then (q == 38034200) else (q == 38037102)) else (if q < 38212910 then (q == 38204298) else (q == 38212910)))) else (if q < 38402031 then (if q < 38234257 then (if q < 38231647 then (q == 38231430) else (q == 38231647)) else (if q < 38401453 then (q == 38234257) else (q == 38401453))) else (if q < 38666884 then (if q < 38664274 then (q == 38402031) else (q == 38664274)) else (if q < 38731984 then (q == 38666884) else (q == 38731984))))) else (if q < 39216686 then (if q < 38981792 then (if q < 38836982 then (q == 38784637) else (if q < 38960445 then (q == 38836982) else (q == 38960445))) else (if q < 39049490 then (if q < 38997415 then (q == 38981792) else (q == 38997415)) else (if q < 39078155 then (q == 39049490) else (q == 39078155)))) else (if q < 39417321 then (if q < 39413916 then (if q < 39302776 then (q == 39216686) else (q == 39302776)) else (if q < 39414419 then (q == 39413916) else (q == 39414419))) else (if q < 39584517 then (if q < 39568564 then (q == 39417321) else (q == 39568564)) else (if q < 39636248 then (q == 39584517) else (q == 39636248)))))) else (if q < 40748083 then (if q < 40179901 then (if q < 39846760 then (if q < 39744950 then (q == 39679564) else (if q < 39797025 then (q == 39744950) else (q == 39797025))) else (if q < 39984925 then (if q < 39849370 then (q == 39846760) else (q == 39849370)) else (if q < 40001191 then (q == 39984925) else (q == 40001191)))) else (if q < 40429709 then (if q < 40318066 then (if q < 40315456 then (q == 40179901) else (q == 40315456)) else (if q < 40427099 then (q == 40318066) else (q == 40427099))) else (if q < 40596905 then (if q < 40485262 then (q == 40429709) else (q == 40485262)) else (if q < 40683340 then (q == 40596905) else (q == 40683340))))) else (if q < 41183677 then (if q < 40927436 then (if q < 40750693 then (q == 40748083) else (if q < 40818734 then (q == 40750693) else (q == 40818734))) else (if q < 41065601 then (if q < 41016481 then (q == 40927436) else (q == 41016481)) else (if q < 41093770 then (q == 41065601) else (q == 41093770)))) else (if q < 41760471 then (if q < 41432842 then (if q < 41327844 then (q == 41183677) else (q == 41327844)) else (if q < 41498228 then (q == 41432842) else (q == 41498228))) else (if q < 41764016 then (if q < 41763373 then (q == 41760471) else (q == 41763373)) else (if q < 41930569 then (q == 41764016) else (q == 41930569)))))))) else (if q < 48984144 then (if q < 45159756 then (if q < 43692495 then (if q < 42767149 then (if q < 42510009 then (if q < 41951916 then (q == 41933179) else (if q < 42180377 then (q == 41951916) else (q == 42180377))) else (if q < 42513518 then (if q < 42510908 then (q == 42510009) else (q == 42510908)) else (if q < 42680714 then (q == 42513518) else (q == 42680714)))) else (if q < 43294835 then (if q < 42942957 then (if q < 42775761 then (q == 42767149) else (q == 42775761)) else (if q < 42964304 then (q == 42942957) else (q == 42964304))) else (if q < 43522397 then (if q < 43399833 then (q == 43294835) else (q == 43399833)) else (if q < 43523296 then (q == 43522397) else (q == 43523296))))) else (if q < 44412221 then (if q < 43957926 then (if q < 43727462 then (q == 43692495) else (if q < 43779537 then (q == 43727462) else (q == 43779537))) else (if q < 44147368 then (if q < 43976767 then (q == 43957926) else (q == 43976767)) else (if q < 44409611 then (q == 44147368) else (q == 44409611)))) else (if q < 44909948 then (if q < 44705461 then (if q < 44704883 then (q == 44412221) else (q == 44704883)) else (if q < 44742752 then (q == 44705461) else (q == 44742752))) else (if q < 45048113 then (if q < 44970314 then (q == 44909948) else (q == 44970314)) else (if q < 45140412 then (q == 45048113) else (q == 45140412)))))) else (if q < 46937305 then (if q < 45887947 then (if q < 45490287 then (if q < 45381585 then (q == 45159756) else (if q < 45489388 then (q == 45381585) else (q == 45489388))) else (if q < 45717849 then (if q < 45606206 then (q == 45490287) else (q == 45606206)) else (if q < 45746528 then (q == 45717849) else (q == 45746528)))) else (if q < 46496030 then (if q < 46304621 then (if q < 46152800 then (q == 45887947) else (q == 46152800)) else (if q < 46493420 then (q == 46304621) else (q == 46493420))) else (if q < 46788692 then (if q < 46671874 then (q == 46496030) else (q == 46671874)) else (if q < 46900335 then (q == 46788692) else (q == 46900335))))) else (if q < 47801658 then (if q < 47487107 then (if q < 47054123 then (q == 46937305) else (if q < 47243565 then (q == 47054123) else (q == 47243565))) else (if q < 47573197 then (if q < 47505808 then (q == 47487107) else (q == 47505808)) else (if q < 47684840 then (q == 47573197) else (q == 47684840)))) else (if q < 48585585 then (if q < 48236609 then (if q < 48119791 then (q == 47801658) else (q == 48119791)) else (if q < 48255346 then (q == 48236609) else (q == 48255346))) else (if q < 48755683 then (if q < 48687973 then (q == 48585585) else (q == 48687973)) else (if q < 48867326 then (q == 48755683) else (q == 48867326))))))) else (if q < 53318534 then (if q < 50882847 then (if q < 49768649 then (if q < 49472799 then (if q < 49021114 then (q == 48984144) else (if q < 49267734 then (q == 49021114) else (q == 49267734))) else (if q < 49703263 then (if q < 49700361 then (q == 49472799) else (q == 49700361)) else (if q < 49768071 then (q == 49703263) else (q == 49768071)))) else (if q < 50203600 then (if q < 50030892 then (if q < 49870459 then (q == 49768649) else (q == 49870459)) else (if q < 50033502 then (q == 50030892) else (q == 50033502))) else (if q < 50715651 then (if q < 50450798 then (q == 50203600) else (q == 50450798)) else (if q < 50781037 then (q == 50715651) else (q == 50781037))))) else (if q < 51667352 then (if q < 51215988 then (if q < 50951135 then (q == 50882847) else (if q < 51213378 then (q == 50951135) else (q == 51213378))) else (if q < 51351543 then (if q < 51234725 then (q == 51215988) else (q == 51234725)) else (if q < 51463186 then (q == 51351543) else (q == 51463186)))) else (if q < 52682642 then (if q < 51963523 then (if q < 51784170 then (q == 51667352) else (q == 51784170)) else (if q < 52049958 then (q == 51963523) else (q == 52049958))) else (if q < 52849838 then (if q < 52799460 then (q == 52682642) else (q == 52799460)) else (if q < 52966656 then (q == 52849838) else (q == 52966656)))))) else (if q < 57412689 then (if q < 54766451 then (if q < 53751161 then (if q < 53430177 then (q == 53318534) else (if q < 53546995 then (q == 53430177) else (q == 53546995))) else (if q < 54433310 then (if q < 54330922 then (q == 53751161) else (q == 54330922)) else (if q < 54763549 then (q == 54433310) else (q == 54763549)))) else (if q < 55776229 then (if q < 55445698 then (if q < 54933647 then (q == 54766451) else (q == 54933647)) else (if q < 55513986 then (q == 55445698) else (q == 55513986))) else (if q < 55946035 then (if q < 55778839 then (q == 55776229) else (q == 55778839)) else (if q < 56526374 then (q == 55946035) else (q == 56526374))))) else (if q < 61237077 then (if q < 59496498 then (if q < 57970782 then (if q < 57529507 then (q == 57412689) else (q == 57529507)) else (if q < 59153268 then (q == 57970782) else (q == 59153268))) else (if q < 60508886 then (if q < 60054591 then (q == 59496498) else (q == 60054591)) else (if q < 61066979 then (q == 60508886) else (q == 61066979)))) else (if q < 64216456 then (if q < 63033970 then (if q < 62249465 then (q == 61237077) else (q == 62249465)) else (if q < 63716119 then (q == 63033970) else (q == 63716119))) else (if q < 66812316 then (if q < 65799928 then (q == 64216456) else (q == 65799928)) else (if q < 68779307 then (q == 66812316) else (q == 68779307)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 245652804 34593632 hit5) (upCost.drop 0) 5 66775047 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 32) 3 68779307 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 32) 2 46390018 22389289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 31) 3 68779307 0 = false := by
  change scan (hit5) (22389289 :: downCost.drop 32) 3 68779307 0 = false
  exact scan_reassemble (hit5) 22389289 (downCost.drop 32) 3 68779307 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 31) 2 46411937 22367370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 30) 3 68779307 0 = false := by
  change scan (hit5) (22367370 :: downCost.drop 31) 3 68779307 0 = false
  exact scan_reassemble (hit5) 22367370 (downCost.drop 31) 3 68779307 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 30) 2 46424381 22354926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 29) 3 68779307 0 = false := by
  change scan (hit5) (22354926 :: downCost.drop 30) 3 68779307 0 = false
  exact scan_reassemble (hit5) 22354926 (downCost.drop 30) 3 68779307 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 29) 2 46468347 22310960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 28) 3 68779307 0 = false := by
  change scan (hit5) (22310960 :: downCost.drop 29) 3 68779307 0 = false
  exact scan_reassemble (hit5) 22310960 (downCost.drop 29) 3 68779307 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 28) 2 46503798 22275509 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 27) 3 68779307 0 = false := by
  change scan (hit5) (22275509 :: downCost.drop 28) 3 68779307 0 = false
  exact scan_reassemble (hit5) 22275509 (downCost.drop 28) 3 68779307 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 27) 2 46567481 22211826 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 26) 3 68779307 0 = false := by
  change scan (hit5) (22211826 :: downCost.drop 27) 3 68779307 0 = false
  exact scan_reassemble (hit5) 22211826 (downCost.drop 27) 3 68779307 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 26) 2 46674927 22104380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 25) 3 68779307 0 = false := by
  change scan (hit5) (22104380 :: downCost.drop 26) 3 68779307 0 = false
  exact scan_reassemble (hit5) 22104380 (downCost.drop 26) 3 68779307 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 25) 2 46739640 22039667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 24) 3 68779307 0 = false := by
  change scan (hit5) (22039667 :: downCost.drop 25) 3 68779307 0 = false
  exact scan_reassemble (hit5) 22039667 (downCost.drop 25) 3 68779307 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 24) 2 46775017 22004290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 23) 3 68779307 0 = false := by
  change scan (hit5) (22004290 :: downCost.drop 24) 3 68779307 0 = false
  exact scan_reassemble (hit5) 22004290 (downCost.drop 24) 3 68779307 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 23) 2 46852220 21927087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 22) 3 68779307 0 = false := by
  change scan (hit5) (21927087 :: downCost.drop 23) 3 68779307 0 = false
  exact scan_reassemble (hit5) 21927087 (downCost.drop 23) 3 68779307 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 22) 2 46894214 21885093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 21) 3 68779307 0 = false := by
  change scan (hit5) (21885093 :: downCost.drop 22) 3 68779307 0 = false
  exact scan_reassemble (hit5) 21885093 (downCost.drop 22) 3 68779307 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 21) 2 46985419 21793888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 20) 3 68779307 0 = false := by
  change scan (hit5) (21793888 :: downCost.drop 21) 3 68779307 0 = false
  exact scan_reassemble (hit5) 21793888 (downCost.drop 21) 3 68779307 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 20) 2 47389991 21389316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 19) 3 68779307 0 = false := by
  change scan (hit5) (21389316 :: downCost.drop 20) 3 68779307 0 = false
  exact scan_reassemble (hit5) 21389316 (downCost.drop 20) 3 68779307 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 19) 2 47533138 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 18) 3 68779307 0 = false := by
  change scan (hit5) (21246169 :: downCost.drop 19) 3 68779307 0 = false
  exact scan_reassemble (hit5) 21246169 (downCost.drop 19) 3 68779307 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 18) 2 47773869 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 17) 3 68779307 0 = false := by
  change scan (hit5) (21005438 :: downCost.drop 18) 3 68779307 0 = false
  exact scan_reassemble (hit5) 21005438 (downCost.drop 18) 3 68779307 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 17) 2 47861476 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 16) 3 68779307 0 = false := by
  change scan (hit5) (20917831 :: downCost.drop 17) 3 68779307 0 = false
  exact scan_reassemble (hit5) 20917831 (downCost.drop 17) 3 68779307 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 16) 2 48359740 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 15) 3 68779307 0 = false := by
  change scan (hit5) (20419567 :: downCost.drop 16) 3 68779307 0 = false
  exact scan_reassemble (hit5) 20419567 (downCost.drop 16) 3 68779307 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 15) 2 48472245 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 14) 3 68779307 0 = false := by
  change scan (hit5) (20307062 :: downCost.drop 15) 3 68779307 0 = false
  exact scan_reassemble (hit5) 20307062 (downCost.drop 15) 3 68779307 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 14) 2 48837610 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 13) 3 68779307 0 = false := by
  change scan (hit5) (19941697 :: downCost.drop 14) 3 68779307 0 = false
  exact scan_reassemble (hit5) 19941697 (downCost.drop 14) 3 68779307 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 13) 2 49247354 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 12) 3 68779307 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 3 68779307 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 3 68779307 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 13) 2 49546873 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 13) 1 30014920 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 12) 2 49546873 19232434 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 49546873 19232434 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 49546873 19232434
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 11) 3 68779307 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 3 68779307 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 3 68779307 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 13) 2 50038326 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 13) 1 30506373 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 12) 2 50038326 18740981 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 50038326 18740981 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 50038326 18740981
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 12) 1 30805892 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 11) 2 50038326 18740981 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 50038326 18740981 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 50038326 18740981
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 10) 3 68779307 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 3 68779307 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 3 68779307 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 13) 2 50583662 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 13) 1 31051709 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 12) 2 50583662 18195645 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 50583662 18195645 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 50583662 18195645
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 12) 1 31351228 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 11) 2 50583662 18195645 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 50583662 18195645 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 50583662 18195645
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 11) 1 31842681 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 10) 2 50583662 18195645 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 50583662 18195645 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 50583662 18195645
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 9) 3 68779307 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 3 68779307 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 3 68779307 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 13) 2 50778068 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 13) 1 31246115 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 12) 2 50778068 18001239 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 50778068 18001239 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 50778068 18001239
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 12) 1 31545634 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 11) 2 50778068 18001239 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 50778068 18001239 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 50778068 18001239
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 11) 1 32037087 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 10) 2 50778068 18001239 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 50778068 18001239 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 50778068 18001239
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 10) 1 32582423 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 9) 2 50778068 18001239 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 50778068 18001239 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 50778068 18001239
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 8) 3 68779307 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 3 68779307 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 3 68779307 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 13) 2 51851319 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 13) 1 32319366 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 12) 2 51851319 16927988 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 51851319 16927988 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 51851319 16927988
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 12) 1 32618885 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 11) 2 51851319 16927988 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 51851319 16927988 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 51851319 16927988
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 11) 1 33110338 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 10) 2 51851319 16927988 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 51851319 16927988 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 51851319 16927988
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 10) 1 33655674 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 9) 2 51851319 16927988 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 51851319 16927988 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 51851319 16927988
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 9) 1 33850080 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 8) 2 51851319 16927988 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 51851319 16927988 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 51851319 16927988
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 7) 3 68779307 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 3 68779307 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 3 68779307 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 13) 2 52087255 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 13) 1 32555302 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 12) 2 52087255 16692052 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 52087255 16692052 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 52087255 16692052
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 12) 1 32854821 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 11) 2 52087255 16692052 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 52087255 16692052 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 52087255 16692052
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 11) 1 33346274 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 10) 2 52087255 16692052 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 52087255 16692052 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 52087255 16692052
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 10) 1 33891610 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 9) 2 52087255 16692052 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 52087255 16692052 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 52087255 16692052
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 9) 1 34086016 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 8) 2 52087255 16692052 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 52087255 16692052 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 52087255 16692052
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 8) 1 35159267 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 7) 2 52087255 16692052 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 52087255 16692052 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 52087255 16692052
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 6) 3 68779307 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 3 68779307 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 3 68779307 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 13) 2 52581632 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 13) 1 33049679 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 12) 2 52581632 16197675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 52581632 16197675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 52581632 16197675
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 12) 1 33349198 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 11) 2 52581632 16197675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 52581632 16197675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 52581632 16197675
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 11) 1 33840651 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 10) 2 52581632 16197675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 52581632 16197675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 52581632 16197675
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 10) 1 34385987 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 9) 2 52581632 16197675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 52581632 16197675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 52581632 16197675
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 9) 1 34580393 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 8) 2 52581632 16197675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 52581632 16197675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 52581632 16197675
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 8) 1 35653644 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 7) 2 52581632 16197675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 52581632 16197675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 52581632 16197675
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 7) 1 35889580 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 6) 2 52581632 16197675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 52581632 16197675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 52581632 16197675
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 5) 3 68779307 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 3 68779307 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 3 68779307 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 13) 2 52840385 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 13) 1 33308432 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 12) 2 52840385 15938922 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 52840385 15938922 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 52840385 15938922
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 12) 1 33607951 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 11) 2 52840385 15938922 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 52840385 15938922 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 52840385 15938922
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 11) 1 34099404 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 10) 2 52840385 15938922 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 52840385 15938922 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 52840385 15938922
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 10) 1 34644740 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 9) 2 52840385 15938922 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 52840385 15938922 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 52840385 15938922
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 9) 1 34839146 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 8) 2 52840385 15938922 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 52840385 15938922 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 52840385 15938922
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 8) 1 35912397 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 7) 2 52840385 15938922 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 52840385 15938922 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 52840385 15938922
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 7) 1 36148333 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 6) 2 52840385 15938922 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 52840385 15938922 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 52840385 15938922
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 6) 1 36642710 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 5) 2 52840385 15938922 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 52840385 15938922 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 52840385 15938922
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 4) 3 68779307 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 3 68779307 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 3 68779307 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 13) 2 54564886 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 13) 1 35032933 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 12) 2 54564886 14214421 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 54564886 14214421 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 54564886 14214421
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 12) 1 35332452 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 11) 2 54564886 14214421 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 54564886 14214421 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 54564886 14214421
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 11) 1 35823905 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 10) 2 54564886 14214421 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 54564886 14214421 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 54564886 14214421
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 10) 1 36369241 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 9) 2 54564886 14214421 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 54564886 14214421 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 54564886 14214421
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 9) 1 36563647 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 8) 2 54564886 14214421 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 54564886 14214421 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 54564886 14214421
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 8) 1 37636898 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 7) 2 54564886 14214421 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 54564886 14214421 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 54564886 14214421
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 7) 1 37872834 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 6) 2 54564886 14214421 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 54564886 14214421 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 54564886 14214421
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 6) 1 38367211 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 5) 2 54564886 14214421 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 54564886 14214421 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 54564886 14214421
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 5) 1 38625964 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 4) 2 54564886 14214421 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 2 54564886 14214421 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 2 54564886 14214421
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 3) 3 68779307 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 4) 3 68779307 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 4) 3 68779307 0
    (by decide) (by decide) down5Chunk128 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 13) 2 56610111 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 13) 1 37078158 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 12) 2 56610111 12169196 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 56610111 12169196 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 56610111 12169196
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 12) 1 37377677 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 11) 2 56610111 12169196 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 56610111 12169196 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 56610111 12169196
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 11) 1 37869130 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 10) 2 56610111 12169196 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 56610111 12169196 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 56610111 12169196
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 10) 1 38414466 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 9) 2 56610111 12169196 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 56610111 12169196 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 56610111 12169196
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 9) 1 38608872 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 8) 2 56610111 12169196 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 56610111 12169196 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 56610111 12169196
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 8) 1 39682123 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 7) 2 56610111 12169196 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 56610111 12169196 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 56610111 12169196
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 7) 1 39918059 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 6) 2 56610111 12169196 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 56610111 12169196 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 56610111 12169196
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 6) 1 40412436 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 5) 2 56610111 12169196 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 56610111 12169196 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 56610111 12169196
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 5) 1 40671189 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 4) 2 56610111 12169196 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 2 56610111 12169196 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 2 56610111 12169196
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 4) 1 42395690 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 3) 2 56610111 12169196 = false := by
  change scan (hit5) (14214421 :: downCost.drop 4) 2 56610111 12169196 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 4) 2 56610111 12169196
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 2) 3 68779307 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 3) 3 68779307 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 3) 3 68779307 0
    (by decide) (by decide) down5Chunk148 down5Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 13) 2 57369546 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 13) 1 37837593 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 12) 2 57369546 11409761 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 57369546 11409761 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 57369546 11409761
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 12) 1 38137112 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 11) 2 57369546 11409761 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 57369546 11409761 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 57369546 11409761
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 11) 1 38628565 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 10) 2 57369546 11409761 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 57369546 11409761 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 57369546 11409761
    (by decide) (by decide) down5Chunk175 down5Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 10) 1 39173901 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 9) 2 57369546 11409761 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 57369546 11409761 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 57369546 11409761
    (by decide) (by decide) down5Chunk177 down5Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 9) 1 39368307 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 8) 2 57369546 11409761 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 57369546 11409761 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 57369546 11409761
    (by decide) (by decide) down5Chunk179 down5Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan (hit5) (downCost.drop 8) 1 40441558 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan (hit5) (downCost.drop 7) 2 57369546 11409761 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 57369546 11409761 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 57369546 11409761
    (by decide) (by decide) down5Chunk181 down5Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan (hit5) (downCost.drop 7) 1 40677494 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan (hit5) (downCost.drop 6) 2 57369546 11409761 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 57369546 11409761 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 57369546 11409761
    (by decide) (by decide) down5Chunk183 down5Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan (hit5) (downCost.drop 6) 1 41171871 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan (hit5) (downCost.drop 5) 2 57369546 11409761 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 57369546 11409761 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 57369546 11409761
    (by decide) (by decide) down5Chunk185 down5Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk188 : scan (hit5) (downCost.drop 5) 1 41430624 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk189 : scan (hit5) (downCost.drop 4) 2 57369546 11409761 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 2 57369546 11409761 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 2 57369546 11409761
    (by decide) (by decide) down5Chunk187 down5Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk190 : scan (hit5) (downCost.drop 4) 1 43155125 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk191 : scan (hit5) (downCost.drop 3) 2 57369546 11409761 = false := by
  change scan (hit5) (14214421 :: downCost.drop 4) 2 57369546 11409761 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 4) 2 57369546 11409761
    (by decide) (by decide) down5Chunk189 down5Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk192 : scan (hit5) (downCost.drop 3) 1 45200350 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk193 : scan (hit5) (downCost.drop 2) 2 57369546 11409761 = false := by
  change scan (hit5) (12169196 :: downCost.drop 3) 2 57369546 11409761 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 3) 2 57369546 11409761
    (by decide) (by decide) down5Chunk191 down5Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk194 : scan (hit5) (downCost.drop 1) 3 68779307 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 2) 3 68779307 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 2) 3 68779307 0
    (by decide) (by decide) down5Chunk170 down5Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk195 : scan (hit5) (downCost.drop 13) 2 57764632 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk196 : scan (hit5) (downCost.drop 13) 1 38232679 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk197 : scan (hit5) (downCost.drop 12) 2 57764632 11014675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 57764632 11014675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 57764632 11014675
    (by decide) (by decide) down5Chunk195 down5Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk198 : scan (hit5) (downCost.drop 12) 1 38532198 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk199 : scan (hit5) (downCost.drop 11) 2 57764632 11014675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 57764632 11014675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 57764632 11014675
    (by decide) (by decide) down5Chunk197 down5Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk200 : scan (hit5) (downCost.drop 11) 1 39023651 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk201 : scan (hit5) (downCost.drop 10) 2 57764632 11014675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 57764632 11014675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 57764632 11014675
    (by decide) (by decide) down5Chunk199 down5Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk202 : scan (hit5) (downCost.drop 10) 1 39568987 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk203 : scan (hit5) (downCost.drop 9) 2 57764632 11014675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 57764632 11014675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 57764632 11014675
    (by decide) (by decide) down5Chunk201 down5Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk204 : scan (hit5) (downCost.drop 9) 1 39763393 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk205 : scan (hit5) (downCost.drop 8) 2 57764632 11014675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 57764632 11014675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 57764632 11014675
    (by decide) (by decide) down5Chunk203 down5Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk206 : scan (hit5) (downCost.drop 8) 1 40836644 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk207 : scan (hit5) (downCost.drop 7) 2 57764632 11014675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 57764632 11014675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 57764632 11014675
    (by decide) (by decide) down5Chunk205 down5Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk208 : scan (hit5) (downCost.drop 7) 1 41072580 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk209 : scan (hit5) (downCost.drop 6) 2 57764632 11014675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 57764632 11014675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 57764632 11014675
    (by decide) (by decide) down5Chunk207 down5Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk210 : scan (hit5) (downCost.drop 6) 1 41566957 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk211 : scan (hit5) (downCost.drop 5) 2 57764632 11014675 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 57764632 11014675 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 57764632 11014675
    (by decide) (by decide) down5Chunk209 down5Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk212 : scan (hit5) (downCost.drop 5) 1 41825710 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk213 : scan (hit5) (downCost.drop 4) 2 57764632 11014675 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 2 57764632 11014675 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 2 57764632 11014675
    (by decide) (by decide) down5Chunk211 down5Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk214 : scan (hit5) (downCost.drop 4) 1 43550211 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk215 : scan (hit5) (downCost.drop 3) 2 57764632 11014675 = false := by
  change scan (hit5) (14214421 :: downCost.drop 4) 2 57764632 11014675 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 4) 2 57764632 11014675
    (by decide) (by decide) down5Chunk213 down5Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk216 : scan (hit5) (downCost.drop 3) 1 45595436 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk217 : scan (hit5) (downCost.drop 2) 2 57764632 11014675 = false := by
  change scan (hit5) (12169196 :: downCost.drop 3) 2 57764632 11014675 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 3) 2 57764632 11014675
    (by decide) (by decide) down5Chunk215 down5Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk218 : scan (hit5) (downCost.drop 2) 1 46354871 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk219 : scan (hit5) (downCost.drop 1) 2 57764632 11014675 = false := by
  change scan (hit5) (11409761 :: downCost.drop 2) 2 57764632 11014675 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 2) 2 57764632 11014675
    (by decide) (by decide) down5Chunk217 down5Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 68779307 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 1) 3 68779307 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 1) 3 68779307 0
    (by decide) (by decide) down5Chunk194 down5Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 245652804 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 245652804 101368679 3 5 34593632 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([11014675,11409761,12169196] : List ℕ).toFinset downCost.toFinset 3 12169196 34593632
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H4 := SparseExchangePoints.answer
