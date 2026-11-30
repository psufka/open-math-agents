import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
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



private def downCost : List ℕ := [8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 253414103+93607380 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 37398457 then (if q < 32986784 then (if q < 31455387 then (if q < 30640732 then (if q < 30442999 then (if q < 30208105 then (if q < 30189368 then (q == 30186758) else (q == 30189368)) else (if q < 30272901 then (q == 30208105) else (if q < 30275803 then (q == 30272901) else (q == 30275803)))) else (if q < 30470348 then (if q < 30451611 then (q == 30442999) else (if q < 30470131 then (q == 30451611) else (q == 30470131))) else (if q < 30472958 then (q == 30470348) else (if q < 30640154 then (q == 30472958) else (q == 30640154))))) else (if q < 31075683 then (if q < 30905585 then (if q < 30902975 then (q == 30640732) else (q == 30902975)) else (if q < 30970685 then (q == 30905585) else (if q < 31023338 then (q == 30970685) else (q == 31023338)))) else (if q < 31236116 then (if q < 31199146 then (q == 31075683) else (if q < 31220493 then (q == 31199146) else (q == 31220493))) else (if q < 31288191 then (q == 31236116) else (if q < 31316856 then (q == 31288191) else (q == 31316856)))))) else (if q < 32085461 then (if q < 31807265 then (if q < 31652617 then (if q < 31541477 then (q == 31455387) else (q == 31541477)) else (if q < 31653120 then (q == 31652617) else (if q < 31656022 then (q == 31653120) else (q == 31656022)))) else (if q < 31918265 then (if q < 31823218 then (q == 31807265) else (if q < 31874949 then (q == 31823218) else (q == 31874949))) else (if q < 31983651 then (q == 31918265) else (if q < 32035726 then (q == 31983651) else (q == 32035726))))) else (if q < 32556767 then (if q < 32239892 then (if q < 32088071 then (q == 32085461) else (if q < 32223626 then (q == 32088071) else (q == 32223626))) else (if q < 32418602 then (q == 32239892) else (if q < 32554157 then (q == 32418602) else (q == 32554157)))) else (if q < 32723963 then (if q < 32665800 then (q == 32556767) else (if q < 32668410 then (q == 32665800) else (q == 32668410))) else (if q < 32835606 then (q == 32723963) else (if q < 32922041 then (q == 32835606) else (q == 32922041))))))) else (if q < 35005850 then (if q < 33999172 then (if q < 33304302 then (if q < 33057435 then (if q < 32989394 then (q == 32986784) else (q == 32989394)) else (if q < 33166137 then (q == 33057435) else (if q < 33255182 then (q == 33166137) else (q == 33255182)))) else (if q < 33566545 then (if q < 33332471 then (q == 33304302) else (if q < 33422378 then (q == 33332471) else (q == 33422378))) else (if q < 33671543 then (q == 33566545) else (if q < 33736929 then (q == 33671543) else (q == 33736929))))) else (if q < 34190617 then (if q < 34002717 then (if q < 34002074 then (q == 33999172) else (q == 34002074)) else (if q < 34169270 then (q == 34002717) else (if q < 34171880 then (q == 34169270) else (q == 34171880)))) else (if q < 34749609 then (if q < 34419078 then (q == 34190617) else (if q < 34748710 then (q == 34419078) else (q == 34748710))) else (if q < 34752219 then (q == 34749609) else (if q < 34919415 then (q == 34752219) else (q == 34919415)))))) else (if q < 36196627 then (if q < 35638534 then (if q < 35181658 then (if q < 35014462 then (q == 35005850) else (q == 35014462)) else (if q < 35203005 then (q == 35181658) else (if q < 35533536 then (q == 35203005) else (q == 35533536)))) else (if q < 35931196 then (if q < 35761098 then (q == 35638534) else (if q < 35761997 then (q == 35761098) else (q == 35761997))) else (if q < 35966163 then (q == 35931196) else (if q < 36018238 then (q == 35966163) else (q == 36018238))))) else (if q < 36944162 then (if q < 36648312 then (if q < 36215468 then (q == 36196627) else (if q < 36386069 then (q == 36215468) else (q == 36386069))) else (if q < 36650922 then (q == 36648312) else (if q < 36943584 then (q == 36650922) else (q == 36943584)))) else (if q < 37209015 then (if q < 36981453 then (q == 36944162) else (if q < 37148649 then (q == 36981453) else (q == 37148649))) else (if q < 37286814 then (q == 37209015) else (if q < 37379113 then (q == 37286814) else (q == 37379113)))))))) else (if q < 43121548 then (if q < 40040359 then (if q < 38734731 then (if q < 37956550 then (if q < 37728089 then (if q < 37620286 then (q == 37398457) else (q == 37620286)) else (if q < 37728988 then (q == 37728089) else (if q < 37844907 then (q == 37728988) else (q == 37844907)))) else (if q < 38391501 then (if q < 37985229 then (q == 37956550) else (if q < 38126648 then (q == 37985229) else (q == 38126648))) else (if q < 38543322 then (q == 38391501) else (if q < 38732121 then (q == 38543322) else (q == 38732121))))) else (if q < 39292824 then (if q < 39027393 then (if q < 38910575 then (q == 38734731) else (q == 38910575)) else (if q < 39139036 then (q == 39027393) else (if q < 39176006 then (q == 39139036) else (q == 39176006)))) else (if q < 39744509 then (if q < 39482266 then (q == 39292824) else (if q < 39725808 then (q == 39482266) else (q == 39725808))) else (if q < 39811898 then (q == 39744509) else (if q < 39923541 then (q == 39811898) else (q == 39923541)))))) else (if q < 41711500 then (if q < 40926674 then (if q < 40475310 then (if q < 40358492 then (q == 40040359) else (q == 40358492)) else (if q < 40494047 then (q == 40475310) else (if q < 40824286 then (q == 40494047) else (q == 40824286)))) else (if q < 41222845 then (if q < 40994384 then (q == 40926674) else (if q < 41106027 then (q == 40994384) else (q == 41106027))) else (if q < 41259815 then (q == 41222845) else (if q < 41506435 then (q == 41259815) else (q == 41506435))))) else (if q < 42269593 then (if q < 42006772 then (if q < 41939062 then (q == 41711500) else (if q < 41941964 then (q == 41939062) else (q == 41941964))) else (if q < 42007350 then (q == 42006772) else (if q < 42109160 then (q == 42007350) else (q == 42109160)))) else (if q < 42689499 then (if q < 42272203 then (q == 42269593) else (if q < 42442301 then (q == 42272203) else (q == 42442301))) else (if q < 42954352 then (q == 42689499) else (if q < 43019738 then (q == 42954352) else (q == 43019738))))))) else (if q < 47172348 then (if q < 44921343 then (if q < 43590244 then (if q < 43452079 then (if q < 43189836 then (q == 43121548) else (q == 43189836)) else (if q < 43454689 then (q == 43452079) else (if q < 43473426 then (q == 43454689) else (q == 43473426)))) else (if q < 44022871 then (if q < 43701887 then (q == 43590244) else (if q < 43906053 then (q == 43701887) else (q == 43906053))) else (if q < 44202224 then (q == 44022871) else (if q < 44288659 then (q == 44202224) else (q == 44288659))))) else (if q < 45785696 then (if q < 45205357 then (if q < 45038161 then (q == 44921343) else (if q < 45088539 then (q == 45038161) else (q == 45088539))) else (if q < 45557235 then (q == 45205357) else (if q < 45668878 then (q == 45557235) else (q == 45668878)))) else (if q < 46672011 then (if q < 45989862 then (q == 45785696) else (if q < 46569623 then (q == 45989862) else (q == 46569623))) else (if q < 47002250 then (q == 46672011) else (if q < 47005152 then (q == 47002250) else (q == 47005152)))))) else (if q < 51735199 then (if q < 48184736 then (if q < 47752687 then (if q < 47684399 then (q == 47172348) else (q == 47684399)) else (if q < 48014930 then (q == 47752687) else (if q < 48017540 then (q == 48014930) else (q == 48017540)))) else (if q < 49768208 then (if q < 48765075 then (q == 48184736) else (if q < 49651390 then (q == 48765075) else (q == 49651390))) else (if q < 50209483 then (q == 49768208) else (if q < 51391969 then (q == 50209483) else (q == 51391969))))) else (if q < 55272671 then (if q < 53305680 then (if q < 52293292 then (q == 51735199) else (if q < 52747587 then (q == 52293292) else (q == 52747587))) else (if q < 53475778 then (q == 53305680) else (if q < 54488166 then (q == 53475778) else (q == 54488166)))) else (if q < 58038629 then (if q < 55954820 then (q == 55272671) else (if q < 56455157 then (q == 55954820) else (q == 56455157))) else (if q < 59051017 then (q == 58038629) else (if q < 61018008 then (q == 59051017) else (q == 61018008)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 253414103 30085745 hit5) (upCost.drop 0) 5 63521635 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 11) 3 61018008 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 11) 2 43016769 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 10) 3 61018008 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 3 61018008 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 3 61018008 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 10) 2 44090020 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 9) 3 61018008 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 3 61018008 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 3 61018008 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 9) 2 44325956 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 8) 3 61018008 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 3 61018008 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 3 61018008 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 11) 2 44820333 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 11) 1 26819094 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 10) 2 44820333 16197675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 44820333 16197675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 44820333 16197675
    (by decide) (by decide) down5Chunk7 down5Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 10) 1 27892345 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 9) 2 44820333 16197675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 44820333 16197675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 44820333 16197675
    (by decide) (by decide) down5Chunk9 down5Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 9) 1 28128281 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 8) 2 44820333 16197675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 44820333 16197675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 44820333 16197675
    (by decide) (by decide) down5Chunk11 down5Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 7) 3 61018008 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 3 61018008 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 3 61018008 0
    (by decide) (by decide) down5Chunk6 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 15) 2 45079086 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 15) 1 25547133 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 14) 2 45079086 15938922 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 45079086 15938922 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 45079086 15938922
    (by decide) (by decide) down5Chunk15 down5Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 14) 1 25846652 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 13) 2 45079086 15938922 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 45079086 15938922 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 45079086 15938922
    (by decide) (by decide) down5Chunk17 down5Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 13) 1 26338105 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 12) 2 45079086 15938922 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 45079086 15938922 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 45079086 15938922
    (by decide) (by decide) down5Chunk19 down5Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 12) 1 26883441 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 11) 2 45079086 15938922 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 45079086 15938922 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 45079086 15938922
    (by decide) (by decide) down5Chunk21 down5Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 11) 1 27077847 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 10) 2 45079086 15938922 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 45079086 15938922 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 45079086 15938922
    (by decide) (by decide) down5Chunk23 down5Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 10) 1 28151098 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 9) 2 45079086 15938922 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 45079086 15938922 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 45079086 15938922
    (by decide) (by decide) down5Chunk25 down5Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 9) 1 28387034 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 8) 2 45079086 15938922 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 45079086 15938922 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 45079086 15938922
    (by decide) (by decide) down5Chunk27 down5Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 8) 1 28881411 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 7) 2 45079086 15938922 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 45079086 15938922 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 45079086 15938922
    (by decide) (by decide) down5Chunk29 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 6) 3 61018008 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 3 61018008 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 3 61018008 0
    (by decide) (by decide) down5Chunk14 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 15) 2 46803587 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 15) 1 27271634 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 14) 2 46803587 14214421 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 46803587 14214421 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 46803587 14214421
    (by decide) (by decide) down5Chunk33 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 14) 1 27571153 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 13) 2 46803587 14214421 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 46803587 14214421 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 46803587 14214421
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 13) 1 28062606 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 12) 2 46803587 14214421 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 46803587 14214421 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 46803587 14214421
    (by decide) (by decide) down5Chunk37 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 12) 1 28607942 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 11) 2 46803587 14214421 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 46803587 14214421 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 46803587 14214421
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 11) 1 28802348 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 10) 2 46803587 14214421 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 46803587 14214421 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 46803587 14214421
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 10) 1 29875599 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 9) 2 46803587 14214421 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 46803587 14214421 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 46803587 14214421
    (by decide) (by decide) down5Chunk43 down5Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 9) 1 30111535 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 8) 2 46803587 14214421 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 46803587 14214421 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 46803587 14214421
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 8) 1 30605912 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 7) 2 46803587 14214421 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 46803587 14214421 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 46803587 14214421
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 7) 1 30864665 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 6) 2 46803587 14214421 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 46803587 14214421 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 46803587 14214421
    (by decide) (by decide) down5Chunk49 down5Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 5) 3 61018008 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 3 61018008 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 3 61018008 0
    (by decide) (by decide) down5Chunk32 down5Chunk51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 15) 2 48848812 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 15) 1 29316859 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 14) 2 48848812 12169196 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 48848812 12169196 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 48848812 12169196
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 14) 1 29616378 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 13) 2 48848812 12169196 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 48848812 12169196 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 48848812 12169196
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 13) 1 30107831 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 12) 2 48848812 12169196 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 48848812 12169196 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 48848812 12169196
    (by decide) (by decide) down5Chunk57 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 12) 1 30653167 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 11) 2 48848812 12169196 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 48848812 12169196 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 48848812 12169196
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 11) 1 30847573 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 10) 2 48848812 12169196 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 48848812 12169196 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 48848812 12169196
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 10) 1 31920824 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 9) 2 48848812 12169196 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 48848812 12169196 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 48848812 12169196
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 9) 1 32156760 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 8) 2 48848812 12169196 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 48848812 12169196 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 48848812 12169196
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 8) 1 32651137 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 7) 2 48848812 12169196 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 48848812 12169196 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 48848812 12169196
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 7) 1 32909890 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 6) 2 48848812 12169196 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 48848812 12169196 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 48848812 12169196
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 6) 1 34634391 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 5) 2 48848812 12169196 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 48848812 12169196 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 48848812 12169196
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 4) 3 61018008 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 3 61018008 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 3 61018008 0
    (by decide) (by decide) down5Chunk52 down5Chunk73

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 15) 2 49608247 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 15) 1 30076294 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 14) 2 49608247 11409761 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 49608247 11409761 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 49608247 11409761
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 14) 1 30375813 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 13) 2 49608247 11409761 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 49608247 11409761 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 49608247 11409761
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 13) 1 30867266 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 12) 2 49608247 11409761 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 49608247 11409761 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 49608247 11409761
    (by decide) (by decide) down5Chunk79 down5Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 12) 1 31412602 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 11) 2 49608247 11409761 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 49608247 11409761 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 49608247 11409761
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 11) 1 31607008 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 10) 2 49608247 11409761 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 49608247 11409761 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 49608247 11409761
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 10) 1 32680259 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 9) 2 49608247 11409761 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 49608247 11409761 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 49608247 11409761
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 9) 1 32916195 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 8) 2 49608247 11409761 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 49608247 11409761 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 49608247 11409761
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 8) 1 33410572 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 7) 2 49608247 11409761 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 49608247 11409761 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 49608247 11409761
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 7) 1 33669325 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 6) 2 49608247 11409761 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 49608247 11409761 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 49608247 11409761
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 6) 1 35393826 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 5) 2 49608247 11409761 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 49608247 11409761 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 49608247 11409761
    (by decide) (by decide) down5Chunk93 down5Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 5) 1 37439051 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 4) 2 49608247 11409761 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 49608247 11409761 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 49608247 11409761
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 3) 3 61018008 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 3 61018008 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 3 61018008 0
    (by decide) (by decide) down5Chunk74 down5Chunk97

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 15) 2 50003333 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 15) 1 30471380 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 14) 2 50003333 11014675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 50003333 11014675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 50003333 11014675
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 14) 1 30770899 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 13) 2 50003333 11014675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 50003333 11014675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 50003333 11014675
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 13) 1 31262352 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 12) 2 50003333 11014675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 50003333 11014675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 50003333 11014675
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 12) 1 31807688 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 11) 2 50003333 11014675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 50003333 11014675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 50003333 11014675
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 11) 1 32002094 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 10) 2 50003333 11014675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 50003333 11014675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 50003333 11014675
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 10) 1 33075345 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 9) 2 50003333 11014675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 50003333 11014675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 50003333 11014675
    (by decide) (by decide) down5Chunk109 down5Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 9) 1 33311281 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 8) 2 50003333 11014675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 50003333 11014675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 50003333 11014675
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 8) 1 33805658 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 7) 2 50003333 11014675 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 50003333 11014675 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 50003333 11014675
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 7) 1 34064411 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 6) 2 50003333 11014675 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 50003333 11014675 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 50003333 11014675
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 6) 1 35788912 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 5) 2 50003333 11014675 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 50003333 11014675 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 50003333 11014675
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 5) 1 37834137 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 4) 2 50003333 11014675 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 50003333 11014675 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 50003333 11014675
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 4) 1 38593572 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 3) 2 50003333 11014675 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 2 50003333 11014675 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 2 50003333 11014675
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 2) 3 61018008 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 3 61018008 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 3 61018008 0
    (by decide) (by decide) down5Chunk98 down5Chunk123

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 15) 2 50825154 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 15) 1 31293201 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 14) 2 50825154 10192854 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 50825154 10192854 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 50825154 10192854
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 14) 1 31592720 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 13) 2 50825154 10192854 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 50825154 10192854 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 50825154 10192854
    (by decide) (by decide) down5Chunk127 down5Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 13) 1 32084173 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 12) 2 50825154 10192854 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 50825154 10192854 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 50825154 10192854
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 12) 1 32629509 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 11) 2 50825154 10192854 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 50825154 10192854 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 50825154 10192854
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 11) 1 32823915 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 10) 2 50825154 10192854 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 50825154 10192854 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 50825154 10192854
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 10) 1 33897166 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 9) 2 50825154 10192854 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 50825154 10192854 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 50825154 10192854
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 9) 1 34133102 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 8) 2 50825154 10192854 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 50825154 10192854 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 50825154 10192854
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 8) 1 34627479 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 7) 2 50825154 10192854 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 50825154 10192854 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 50825154 10192854
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 7) 1 34886232 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 6) 2 50825154 10192854 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 50825154 10192854 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 50825154 10192854
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 6) 1 36610733 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 5) 2 50825154 10192854 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 50825154 10192854 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 50825154 10192854
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 5) 1 38655958 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 4) 2 50825154 10192854 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 50825154 10192854 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 50825154 10192854
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 4) 1 39415393 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 3) 2 50825154 10192854 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 2 50825154 10192854 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 2 50825154 10192854
    (by decide) (by decide) down5Chunk147 down5Chunk148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 3) 1 39810479 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 2) 2 50825154 10192854 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 2 50825154 10192854 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 2 50825154 10192854
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 1) 3 61018008 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 2) 3 61018008 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 2) 3 61018008 0
    (by decide) (by decide) down5Chunk124 down5Chunk151

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 15) 2 52139792 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 15) 1 32607839 28410169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 14) 2 52139792 8878216 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 52139792 8878216 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 52139792 8878216
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 14) 1 32907358 28110650 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 13) 2 52139792 8878216 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 52139792 8878216 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 52139792 8878216
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 13) 1 33398811 27619197 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 12) 2 52139792 8878216 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 52139792 8878216 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 52139792 8878216
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 12) 1 33944147 27073861 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 11) 2 52139792 8878216 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 52139792 8878216 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 52139792 8878216
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 11) 1 34138553 26879455 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 10) 2 52139792 8878216 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 52139792 8878216 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 52139792 8878216
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 10) 1 35211804 25806204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 9) 2 52139792 8878216 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 52139792 8878216 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 52139792 8878216
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 9) 1 35447740 25570268 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 8) 2 52139792 8878216 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 52139792 8878216 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 52139792 8878216
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 8) 1 35942117 25075891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 7) 2 52139792 8878216 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 52139792 8878216 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 52139792 8878216
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 7) 1 36200870 24817138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 6) 2 52139792 8878216 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 52139792 8878216 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 52139792 8878216
    (by decide) (by decide) down5Chunk169 down5Chunk170

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 6) 1 37925371 23092637 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 5) 2 52139792 8878216 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 52139792 8878216 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 52139792 8878216
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 5) 1 39970596 21047412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 4) 2 52139792 8878216 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 52139792 8878216 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 52139792 8878216
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 4) 1 40730031 20287977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 3) 2 52139792 8878216 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 2 52139792 8878216 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 2 52139792 8878216
    (by decide) (by decide) down5Chunk175 down5Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 3) 1 41125117 19892891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 2) 2 52139792 8878216 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 2 52139792 8878216 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 2 52139792 8878216
    (by decide) (by decide) down5Chunk177 down5Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 2) 1 41946938 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 1) 2 52139792 8878216 = false := by
  change scan (hit5) (10192854 :: downCost.drop 2) 2 52139792 8878216 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 2) 2 52139792 8878216
    (by decide) (by decide) down5Chunk179 down5Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 61018008 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 1) 3 61018008 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 1) 3 61018008 0
    (by decide) (by decide) down5Chunk152 down5Chunk181

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 253414103 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 253414103 93607380 3 5 30085745 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([8878216,10192854,11014675] : List ℕ).toFinset downCost.toFinset 3 11014675 30085745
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := SparseExchangePoints.answer
