import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1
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



private def downCost : List ℕ := [11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 250732252+96289231 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 44623815 then (if q < 40808499 then (if q < 39625435 then (if q < 38648014 then (if q < 38320385 then (if q < 37884856 then (q == 37863509) else (if q < 38215387 then (q == 37884856) else (q == 38215387))) else (if q < 38443848 then (if q < 38442949 then (q == 38320385) else (q == 38442949)) else (if q < 38613047 then (q == 38443848) else (q == 38613047)))) else (if q < 38897319 then (if q < 38700089 then (q == 38648014) else (if q < 38878478 then (q == 38700089) else (q == 38878478))) else (if q < 39330163 then (if q < 39067920 then (q == 38897319) else (q == 39067920)) else (if q < 39332773 then (q == 39330163) else (q == 39332773))))) else (if q < 40080308 then (if q < 39830500 then (if q < 39626013 then (q == 39625435) else (if q < 39663304 then (q == 39626013) else (q == 39663304))) else (if q < 39968665 then (if q < 39890866 then (q == 39830500) else (q == 39890866)) else (if q < 40060964 then (q == 39968665) else (q == 40060964)))) else (if q < 40410839 then (if q < 40302137 then (q == 40080308) else (if q < 40409940 then (q == 40302137) else (q == 40409940))) else (if q < 40638401 then (if q < 40526758 then (q == 40410839) else (q == 40526758)) else (if q < 40667080 then (q == 40638401) else (q == 40667080)))))) else (if q < 42605392 then (if q < 41820887 then (if q < 41413972 then (if q < 41073352 then (q == 40808499) else (if q < 41225173 then (q == 41073352) else (q == 41225173))) else (if q < 41592426 then (if q < 41416582 then (q == 41413972) else (q == 41416582)) else (if q < 41709244 then (q == 41592426) else (q == 41709244)))) else (if q < 42164117 then (if q < 41857857 then (q == 41820887) else (if q < 41974675 then (q == 41857857) else (q == 41974675))) else (if q < 42426360 then (if q < 42407659 then (q == 42164117) else (q == 42407659)) else (if q < 42493749 then (q == 42426360) else (q == 42493749))))) else (if q < 43676235 then (if q < 43157161 then (if q < 42722210 then (q == 42605392) else (if q < 43040343 then (q == 42722210) else (q == 43040343))) else (if q < 43506137 then (if q < 43175898 then (q == 43157161) else (q == 43175898)) else (if q < 43608525 then (q == 43506137) else (q == 43608525)))) else (if q < 43941666 then (if q < 43787878 then (q == 43676235) else (if q < 43904696 then (q == 43787878) else (q == 43904696))) else (if q < 44393351 then (if q < 44188286 then (q == 43941666) else (q == 44188286)) else (if q < 44620913 then (q == 44393351) else (q == 44620913))))))) else (if q < 48671713 then (if q < 46155277 then (if q < 45371350 then (if q < 44791011 then (if q < 44688623 then (q == 44623815) else (if q < 44689201 then (q == 44688623) else (q == 44689201))) else (if q < 44954054 then (if q < 44951444 then (q == 44791011) else (q == 44951444)) else (if q < 45124152 then (q == 44954054) else (q == 45124152)))) else (if q < 45803399 then (if q < 45636203 then (q == 45371350) else (if q < 45701589 then (q == 45636203) else (q == 45701589))) else (if q < 46133930 then (if q < 45871687 then (q == 45803399) else (q == 45871687)) else (if q < 46136540 then (q == 46133930) else (q == 46136540))))) else (if q < 47603194 then (if q < 46587904 then (if q < 46272095 then (q == 46155277) else (if q < 46383738 then (q == 46272095) else (q == 46383738))) else (if q < 46884075 then (if q < 46704722 then (q == 46587904) else (q == 46704722)) else (if q < 46970510 then (q == 46884075) else (q == 46970510)))) else (if q < 47887208 then (if q < 47720012 then (q == 47603194) else (if q < 47770390 then (q == 47720012) else (q == 47770390))) else (if q < 48350729 then (if q < 48239086 then (q == 47887208) else (q == 48239086)) else (if q < 48467547 then (q == 48350729) else (q == 48467547)))))) else (if q < 52891334 then (if q < 50434538 then (if q < 49684101 then (if q < 49251474 then (q == 48671713) else (if q < 49353862 then (q == 49251474) else (q == 49353862))) else (if q < 49854199 then (if q < 49687003 then (q == 49684101) else (q == 49687003)) else (if q < 50366250 then (q == 49854199) else (q == 50366250)))) else (if q < 50866587 then (if q < 50696781 then (q == 50434538) else (if q < 50699391 then (q == 50696781) else (q == 50699391))) else (if q < 52333241 then (if q < 51446926 then (q == 50866587) else (q == 51446926)) else (if q < 52450059 then (q == 52333241) else (q == 52450059))))) else (if q < 57170017 then (if q < 54975143 then (if q < 54073820 then (q == 52891334) else (if q < 54417050 then (q == 54073820) else (q == 54417050))) else (if q < 55987531 then (if q < 55429438 then (q == 54975143) else (q == 55429438)) else (if q < 56157629 then (q == 55987531) else (q == 56157629)))) else (if q < 59137008 then (if q < 57954522 then (q == 57170017) else (if q < 58636671 then (q == 57954522) else (q == 58636671))) else (if q < 61732868 then (if q < 60720480 then (q == 59137008) else (q == 60720480)) else (if q < 63699859 then (q == 61732868) else (q == 63699859))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 250732252 37793378 hit5) (upCost.drop 0) 5 58495853 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 11) 3 63699859 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 11) 2 44467425 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 10) 3 63699859 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 11) 3 63699859 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 11) 3 63699859 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 12) 2 44958878 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 12) 1 25426925 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 11) 2 44958878 18740981 = false := by
  change scan (hit5) (19531953 :: downCost.drop 12) 2 44958878 18740981 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 12) 2 44958878 18740981
    (by decide) (by decide) down5Chunk3 down5Chunk4

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 11) 1 25726444 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 10) 2 44958878 18740981 = false := by
  change scan (hit5) (19232434 :: downCost.drop 11) 2 44958878 18740981 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 11) 2 44958878 18740981
    (by decide) (by decide) down5Chunk5 down5Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 9) 3 63699859 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 10) 3 63699859 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 10) 3 63699859 0
    (by decide) (by decide) down5Chunk2 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 12) 2 45504214 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 12) 1 25972261 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 11) 2 45504214 18195645 = false := by
  change scan (hit5) (19531953 :: downCost.drop 12) 2 45504214 18195645 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 12) 2 45504214 18195645
    (by decide) (by decide) down5Chunk9 down5Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 11) 1 26271780 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 10) 2 45504214 18195645 = false := by
  change scan (hit5) (19232434 :: downCost.drop 11) 2 45504214 18195645 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 11) 2 45504214 18195645
    (by decide) (by decide) down5Chunk11 down5Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 10) 1 26763233 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 9) 2 45504214 18195645 = false := by
  change scan (hit5) (18740981 :: downCost.drop 10) 2 45504214 18195645 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 10) 2 45504214 18195645
    (by decide) (by decide) down5Chunk13 down5Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 8) 3 63699859 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 9) 3 63699859 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 9) 3 63699859 0
    (by decide) (by decide) down5Chunk8 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 12) 2 45698620 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 12) 1 26166667 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 11) 2 45698620 18001239 = false := by
  change scan (hit5) (19531953 :: downCost.drop 12) 2 45698620 18001239 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 12) 2 45698620 18001239
    (by decide) (by decide) down5Chunk17 down5Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 11) 1 26466186 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 10) 2 45698620 18001239 = false := by
  change scan (hit5) (19232434 :: downCost.drop 11) 2 45698620 18001239 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 11) 2 45698620 18001239
    (by decide) (by decide) down5Chunk19 down5Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 10) 1 26957639 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 9) 2 45698620 18001239 = false := by
  change scan (hit5) (18740981 :: downCost.drop 10) 2 45698620 18001239 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 10) 2 45698620 18001239
    (by decide) (by decide) down5Chunk21 down5Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 9) 1 27502975 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 8) 2 45698620 18001239 = false := by
  change scan (hit5) (18195645 :: downCost.drop 9) 2 45698620 18001239 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 9) 2 45698620 18001239
    (by decide) (by decide) down5Chunk23 down5Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 7) 3 63699859 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 8) 3 63699859 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 8) 3 63699859 0
    (by decide) (by decide) down5Chunk16 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 12) 2 46771871 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 12) 1 27239918 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 11) 2 46771871 16927988 = false := by
  change scan (hit5) (19531953 :: downCost.drop 12) 2 46771871 16927988 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 12) 2 46771871 16927988
    (by decide) (by decide) down5Chunk27 down5Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 11) 1 27539437 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 10) 2 46771871 16927988 = false := by
  change scan (hit5) (19232434 :: downCost.drop 11) 2 46771871 16927988 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 11) 2 46771871 16927988
    (by decide) (by decide) down5Chunk29 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 10) 1 28030890 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 9) 2 46771871 16927988 = false := by
  change scan (hit5) (18740981 :: downCost.drop 10) 2 46771871 16927988 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 10) 2 46771871 16927988
    (by decide) (by decide) down5Chunk31 down5Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 9) 1 28576226 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 8) 2 46771871 16927988 = false := by
  change scan (hit5) (18195645 :: downCost.drop 9) 2 46771871 16927988 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 9) 2 46771871 16927988
    (by decide) (by decide) down5Chunk33 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 8) 1 28770632 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 7) 2 46771871 16927988 = false := by
  change scan (hit5) (18001239 :: downCost.drop 8) 2 46771871 16927988 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 8) 2 46771871 16927988
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 6) 3 63699859 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 7) 3 63699859 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 7) 3 63699859 0
    (by decide) (by decide) down5Chunk26 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 12) 2 47007807 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 12) 1 27475854 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 11) 2 47007807 16692052 = false := by
  change scan (hit5) (19531953 :: downCost.drop 12) 2 47007807 16692052 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 12) 2 47007807 16692052
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 11) 1 27775373 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 10) 2 47007807 16692052 = false := by
  change scan (hit5) (19232434 :: downCost.drop 11) 2 47007807 16692052 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 11) 2 47007807 16692052
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 10) 1 28266826 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 9) 2 47007807 16692052 = false := by
  change scan (hit5) (18740981 :: downCost.drop 10) 2 47007807 16692052 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 10) 2 47007807 16692052
    (by decide) (by decide) down5Chunk43 down5Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 9) 1 28812162 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 8) 2 47007807 16692052 = false := by
  change scan (hit5) (18195645 :: downCost.drop 9) 2 47007807 16692052 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 9) 2 47007807 16692052
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 8) 1 29006568 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 7) 2 47007807 16692052 = false := by
  change scan (hit5) (18001239 :: downCost.drop 8) 2 47007807 16692052 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 8) 2 47007807 16692052
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 7) 1 30079819 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 6) 2 47007807 16692052 = false := by
  change scan (hit5) (16927988 :: downCost.drop 7) 2 47007807 16692052 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 7) 2 47007807 16692052
    (by decide) (by decide) down5Chunk49 down5Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 5) 3 63699859 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 6) 3 63699859 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 6) 3 63699859 0
    (by decide) (by decide) down5Chunk38 down5Chunk51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 12) 2 47502184 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 12) 1 27970231 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 11) 2 47502184 16197675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 12) 2 47502184 16197675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 12) 2 47502184 16197675
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 11) 1 28269750 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 10) 2 47502184 16197675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 11) 2 47502184 16197675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 11) 2 47502184 16197675
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 10) 1 28761203 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 9) 2 47502184 16197675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 10) 2 47502184 16197675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 10) 2 47502184 16197675
    (by decide) (by decide) down5Chunk57 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 9) 1 29306539 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 8) 2 47502184 16197675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 9) 2 47502184 16197675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 9) 2 47502184 16197675
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 8) 1 29500945 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 7) 2 47502184 16197675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 8) 2 47502184 16197675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 8) 2 47502184 16197675
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 7) 1 30574196 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 6) 2 47502184 16197675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 7) 2 47502184 16197675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 7) 2 47502184 16197675
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 6) 1 30810132 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 5) 2 47502184 16197675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 6) 2 47502184 16197675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 6) 2 47502184 16197675
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 4) 3 63699859 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 5) 3 63699859 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 5) 3 63699859 0
    (by decide) (by decide) down5Chunk52 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 12) 2 47760937 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 12) 1 28228984 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 11) 2 47760937 15938922 = false := by
  change scan (hit5) (19531953 :: downCost.drop 12) 2 47760937 15938922 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 12) 2 47760937 15938922
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 11) 1 28528503 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 10) 2 47760937 15938922 = false := by
  change scan (hit5) (19232434 :: downCost.drop 11) 2 47760937 15938922 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 11) 2 47760937 15938922
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 10) 1 29019956 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 9) 2 47760937 15938922 = false := by
  change scan (hit5) (18740981 :: downCost.drop 10) 2 47760937 15938922 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 10) 2 47760937 15938922
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 9) 1 29565292 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 8) 2 47760937 15938922 = false := by
  change scan (hit5) (18195645 :: downCost.drop 9) 2 47760937 15938922 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 9) 2 47760937 15938922
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 8) 1 29759698 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 7) 2 47760937 15938922 = false := by
  change scan (hit5) (18001239 :: downCost.drop 8) 2 47760937 15938922 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 8) 2 47760937 15938922
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 7) 1 30832949 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 6) 2 47760937 15938922 = false := by
  change scan (hit5) (16927988 :: downCost.drop 7) 2 47760937 15938922 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 7) 2 47760937 15938922
    (by decide) (by decide) down5Chunk79 down5Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 6) 1 31068885 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 5) 2 47760937 15938922 = false := by
  change scan (hit5) (16692052 :: downCost.drop 6) 2 47760937 15938922 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 6) 2 47760937 15938922
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 5) 1 31563262 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 4) 2 47760937 15938922 = false := by
  change scan (hit5) (16197675 :: downCost.drop 5) 2 47760937 15938922 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 5) 2 47760937 15938922
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 3) 3 63699859 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 4) 3 63699859 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 4) 3 63699859 0
    (by decide) (by decide) down5Chunk68 down5Chunk85

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 12) 2 49485438 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 12) 1 29953485 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 11) 2 49485438 14214421 = false := by
  change scan (hit5) (19531953 :: downCost.drop 12) 2 49485438 14214421 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 12) 2 49485438 14214421
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 11) 1 30253004 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 10) 2 49485438 14214421 = false := by
  change scan (hit5) (19232434 :: downCost.drop 11) 2 49485438 14214421 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 11) 2 49485438 14214421
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 10) 1 30744457 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 9) 2 49485438 14214421 = false := by
  change scan (hit5) (18740981 :: downCost.drop 10) 2 49485438 14214421 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 10) 2 49485438 14214421
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 9) 1 31289793 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 8) 2 49485438 14214421 = false := by
  change scan (hit5) (18195645 :: downCost.drop 9) 2 49485438 14214421 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 9) 2 49485438 14214421
    (by decide) (by decide) down5Chunk93 down5Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 8) 1 31484199 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 7) 2 49485438 14214421 = false := by
  change scan (hit5) (18001239 :: downCost.drop 8) 2 49485438 14214421 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 8) 2 49485438 14214421
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 7) 1 32557450 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 6) 2 49485438 14214421 = false := by
  change scan (hit5) (16927988 :: downCost.drop 7) 2 49485438 14214421 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 7) 2 49485438 14214421
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 6) 1 32793386 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 5) 2 49485438 14214421 = false := by
  change scan (hit5) (16692052 :: downCost.drop 6) 2 49485438 14214421 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 6) 2 49485438 14214421
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 5) 1 33287763 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 4) 2 49485438 14214421 = false := by
  change scan (hit5) (16197675 :: downCost.drop 5) 2 49485438 14214421 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 5) 2 49485438 14214421
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 4) 1 33546516 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 3) 2 49485438 14214421 = false := by
  change scan (hit5) (15938922 :: downCost.drop 4) 2 49485438 14214421 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 4) 2 49485438 14214421
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 2) 3 63699859 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 3) 3 63699859 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 3) 3 63699859 0
    (by decide) (by decide) down5Chunk86 down5Chunk105

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 12) 2 51530663 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 12) 1 31998710 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 11) 2 51530663 12169196 = false := by
  change scan (hit5) (19531953 :: downCost.drop 12) 2 51530663 12169196 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 12) 2 51530663 12169196
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 11) 1 32298229 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 10) 2 51530663 12169196 = false := by
  change scan (hit5) (19232434 :: downCost.drop 11) 2 51530663 12169196 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 11) 2 51530663 12169196
    (by decide) (by decide) down5Chunk109 down5Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 10) 1 32789682 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 9) 2 51530663 12169196 = false := by
  change scan (hit5) (18740981 :: downCost.drop 10) 2 51530663 12169196 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 10) 2 51530663 12169196
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 9) 1 33335018 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 8) 2 51530663 12169196 = false := by
  change scan (hit5) (18195645 :: downCost.drop 9) 2 51530663 12169196 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 9) 2 51530663 12169196
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 8) 1 33529424 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 7) 2 51530663 12169196 = false := by
  change scan (hit5) (18001239 :: downCost.drop 8) 2 51530663 12169196 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 8) 2 51530663 12169196
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 7) 1 34602675 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 6) 2 51530663 12169196 = false := by
  change scan (hit5) (16927988 :: downCost.drop 7) 2 51530663 12169196 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 7) 2 51530663 12169196
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 6) 1 34838611 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 5) 2 51530663 12169196 = false := by
  change scan (hit5) (16692052 :: downCost.drop 6) 2 51530663 12169196 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 6) 2 51530663 12169196
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 5) 1 35332988 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 4) 2 51530663 12169196 = false := by
  change scan (hit5) (16197675 :: downCost.drop 5) 2 51530663 12169196 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 5) 2 51530663 12169196
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 4) 1 35591741 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 3) 2 51530663 12169196 = false := by
  change scan (hit5) (15938922 :: downCost.drop 4) 2 51530663 12169196 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 4) 2 51530663 12169196
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 3) 1 37316242 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 2) 2 51530663 12169196 = false := by
  change scan (hit5) (14214421 :: downCost.drop 3) 2 51530663 12169196 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 3) 2 51530663 12169196
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 1) 3 63699859 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 2) 3 63699859 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 2) 3 63699859 0
    (by decide) (by decide) down5Chunk106 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 12) 2 52290098 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 12) 1 32758145 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 11) 2 52290098 11409761 = false := by
  change scan (hit5) (19531953 :: downCost.drop 12) 2 52290098 11409761 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 12) 2 52290098 11409761
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 11) 1 33057664 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 10) 2 52290098 11409761 = false := by
  change scan (hit5) (19232434 :: downCost.drop 11) 2 52290098 11409761 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 11) 2 52290098 11409761
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 10) 1 33549117 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 9) 2 52290098 11409761 = false := by
  change scan (hit5) (18740981 :: downCost.drop 10) 2 52290098 11409761 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 10) 2 52290098 11409761
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 9) 1 34094453 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 8) 2 52290098 11409761 = false := by
  change scan (hit5) (18195645 :: downCost.drop 9) 2 52290098 11409761 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 9) 2 52290098 11409761
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 8) 1 34288859 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 7) 2 52290098 11409761 = false := by
  change scan (hit5) (18001239 :: downCost.drop 8) 2 52290098 11409761 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 8) 2 52290098 11409761
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 7) 1 35362110 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 6) 2 52290098 11409761 = false := by
  change scan (hit5) (16927988 :: downCost.drop 7) 2 52290098 11409761 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 7) 2 52290098 11409761
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 6) 1 35598046 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 5) 2 52290098 11409761 = false := by
  change scan (hit5) (16692052 :: downCost.drop 6) 2 52290098 11409761 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 6) 2 52290098 11409761
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 5) 1 36092423 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 4) 2 52290098 11409761 = false := by
  change scan (hit5) (16197675 :: downCost.drop 5) 2 52290098 11409761 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 5) 2 52290098 11409761
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 4) 1 36351176 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 3) 2 52290098 11409761 = false := by
  change scan (hit5) (15938922 :: downCost.drop 4) 2 52290098 11409761 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 4) 2 52290098 11409761
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 3) 1 38075677 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 2) 2 52290098 11409761 = false := by
  change scan (hit5) (14214421 :: downCost.drop 3) 2 52290098 11409761 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 3) 2 52290098 11409761
    (by decide) (by decide) down5Chunk147 down5Chunk148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 2) 1 40120902 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 1) 2 52290098 11409761 = false := by
  change scan (hit5) (12169196 :: downCost.drop 2) 2 52290098 11409761 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 2) 2 52290098 11409761
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 63699859 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 1) 3 63699859 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 1) 3 63699859 0
    (by decide) (by decide) down5Chunk128 down5Chunk151

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 250732252 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 250732252 96289231 3 5 37793378 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([11409761,12169196,14214421] : List ℕ).toFinset downCost.toFinset 3 14214421 37793378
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := SparseExchangePoints.answer
