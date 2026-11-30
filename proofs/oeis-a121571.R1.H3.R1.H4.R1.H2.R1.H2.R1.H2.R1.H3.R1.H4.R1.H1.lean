import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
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


private theorem scan_reassemble (hit : ℕ → Bool) (x : ℕ) (xs : List ℕ) (k cap acc : ℕ)
    (notZero : k ≠ 0) (enough : ¬ cap < k*x)
    (skipNoHit : scan hit xs k cap acc = false)
    (takeNoHit : scan hit xs (k-1) (cap-x) (acc+x) = false) :
    scan hit (x::xs) k cap acc = false := by
  rw [scan,if_neg notZero,if_neg enough,skipNoHit,takeNoHit] <;> rfl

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

end SparseExchangePoints

namespace SparseExchangePoints
open Finset
private def downCost : List ℕ := [2136459,2531545,3290980,5336205,7060706,7319459,7813836,8049772,9123023,9317429,9862765,10354218,10653737,11063481,11428846,11541351,12039615,12127222,12367953,12511100,12915672,13006877,13048871,13126074,13161451,13226164,13333610,13397293,13432744,13476710,13489154,13511073,13537345,13544547,13562159,13574704,13580791,13583262,13587227,13591188,13592089,13593870,13594493,13594688,13594917,13594975,13595026]
private def upCost : List ℕ := [460808,2942989,4581924,6339758,8222107,8878216,10935545,12383462,13130997,17113509,23416939,25383930,26396318,28480127,36420017,40146288,46814661,48219479,51102476,55614598,61992992,67058625,72374701,76061892,81813485,89907451,94142304,103000518,114828567,117298181,130184752,132872152,141160730,146878589,155750644,168146234,174593195,177880248,184583347,205751516,220776358,228571833,244744539,253128106,266083983,293405866,298147105,343330663,359430071,387465139,405027243,423159902,429333021,448245460,481104113,501642544,522813954,530013974,552049404,574748053,590255442,598123097,646955722,689834948,698655279,716544526,744007611,772238243,781821465,841174460,861677765,893121577,936355403,992550559,1039272413,1099941112,1150333730,1189236087,1229105575,1256230374,1311809664,1354676449,1383826350]
private def queries : List ℕ := [128423605,130893219,143779790,146467190,154755768,160473627,169345682,181741272,188188233]

set_option maxRecDepth 30000 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
private theorem qBound : ∀ q ∈ queries, q ≤ 126065450+62122783 := by decide +kernel

private theorem floor (u v : Finset ℕ) (j edge ans : ℕ)
    (shape : u.card=j) (val : (∑ i ∈ u,i)=ans)
    (inside : ∀ i∈u, i≤edge) (outside : ∀ i∈v\u, edge ≤ i)
    (s : Finset ℕ) (sub : s ⊆ v) (hc : s.card=j) :
    ans ≤ ∑ i ∈ s,i := by
  rw [← val]
  exact FourthRep.minimum_sum u s id edge inside
    (fun i hi => outside i (Finset.mem_sdiff.mpr ⟨sub (Finset.mem_sdiff.mp hi).1,(Finset.mem_sdiff.mp hi).2⟩))
    (by omega)


private def hit5 (q : ℕ) : Bool := (if q < 24748568 then (if q < 22354485 then (if q < 21108385 then (if q < 20642813 then (if q < 20495787 then (if q < 20417808 then (if q < 20401770 then (q == 20384038) else (q == 20401770)) else (if q < 20458047 then (q == 20417808) else (if q < 20495110 then (q == 20458047) else (q == 20495110)))) else (if q < 20551387 then (if q < 20531025 then (q == 20495787) else (if q < 20549473 then (q == 20531025) else (q == 20549473))) else (if q < 20596651 then (q == 20551387) else (if q < 20630047 then (q == 20596651) else (q == 20630047))))) else (if q < 20839388 then (if q < 20732646 then (if q < 20730911 then (q == 20642813) else (q == 20730911)) else (if q < 20740182 then (q == 20732646) else (if q < 20808890 then (q == 20740182) else (q == 20808890)))) else (if q < 20969781 then (if q < 20861304 then (q == 20839388) else (if q < 20929542 then (q == 20861304) else (q == 20929542))) else (if q < 20974325 then (q == 20969781) else (if q < 20999908 then (q == 20974325) else (q == 20999908)))))) else (if q < 21791716 then (if q < 21298922 then (if q < 21205582 then (if q < 21149305 then (q == 21108385) else (q == 21149305)) else (if q < 21242645 then (q == 21205582) else (if q < 21243322 then (q == 21242645) else (q == 21243322)))) else (if q < 21653112 then (if q < 21400986 then (q == 21298922) else (if q < 21585651 then (q == 21400986) else (q == 21585651))) else (if q < 21698376 then (q == 21653112) else (if q < 21717316 then (q == 21698376) else (q == 21717316))))) else (if q < 22134722 then (if q < 21865725 then (if q < 21841907 then (q == 21791716) else (q == 21841907)) else (if q < 21997390 then (q == 21865725) else (if q < 22040705 then (q == 21997390) else (q == 22040705)))) else (if q < 22268982 then (if q < 22175642 then (q == 22134722) else (if q < 22266387 then (q == 22175642) else (q == 22266387))) else (if q < 22284119 then (q == 22268982) else (if q < 22309221 then (q == 22284119) else (q == 22309221))))))) else (if q < 23165233 then (if q < 22691239 then (if q < 22498016 then (if q < 22400647 then (if q < 22377459 then (q == 22354485) else (q == 22377459)) else (if q < 22413374 then (q == 22400647) else (if q < 22447825 then (q == 22413374) else (q == 22447825)))) else (if q < 22613260 then (if q < 22597222 then (q == 22498016) else (if q < 22608716 then (q == 22597222) else (q == 22608716))) else (if q < 22653499 then (q == 22613260) else (if q < 22687376 then (q == 22653499) else (q == 22687376))))) else (if q < 22922496 then (if q < 22788240 then (if q < 22743653 then (q == 22691239) else (q == 22743653)) else (if q < 22866219 then (q == 22788240) else (if q < 22882257 then (q == 22866219) else (q == 22882257)))) else (if q < 23033568 then (if q < 22940228 then (q == 22922496) else (if q < 23031654 then (q == 22940228) else (q == 23031654))) else (if q < 23056756 then (q == 23033568) else (if q < 23124994 then (q == 23056756) else (q == 23124994)))))) else (if q < 24236834 then (if q < 23781103 then (if q < 23356251 then (if q < 23343485 then (q == 23165233) else (q == 23343485)) else (if q < 23623559 then (q == 23356251) else (if q < 23687763 then (q == 23623559) else (q == 23687763)))) else (if q < 24135293 then (if q < 23892556 then (q == 23781103) else (if q < 23923054 then (q == 23892556) else (q == 23923054))) else (if q < 24191570 then (q == 24135293) else (if q < 24236157 then (q == 24191570) else (q == 24236157))))) else (if q < 24479571 then (if q < 24366550 then (if q < 24326311 then (q == 24236834) else (if q < 24330174 then (q == 24326311) else (q == 24330174))) else (if q < 24371094 then (q == 24366550) else (if q < 24380365 then (q == 24371094) else (q == 24380365)))) else (if q < 24640091 then (if q < 24505154 then (q == 24479571) else (if q < 24579163 then (q == 24505154) else (q == 24579163))) else (if q < 24670589 then (q == 24640091) else (if q < 24710828 then (q == 24670589) else (q == 24710828)))))))) else (if q < 28487666 then (if q < 26430337 then (if q < 25404677 then (if q < 24982420 then (if q < 24804168 then (if q < 24791402 then (q == 24748568) else (q == 24791402)) else (if q < 24882828 then (q == 24804168) else (if q < 24939105 then (q == 24882828) else (q == 24939105)))) else (if q < 25135680 then (if q < 25090897 then (q == 24982420) else (if q < 25114085 then (q == 25090897) else (q == 25114085))) else (if q < 25225834 then (q == 25135680) else (if q < 25326698 then (q == 25225834) else (q == 25326698))))) else (if q < 26088008 then (if q < 25680888 then (if q < 25538937 then (q == 25404677) else (q == 25538937)) else (if q < 25774228 then (q == 25680888) else (if q < 25838432 then (q == 25774228) else (q == 25838432)))) else (if q < 26336997 then (if q < 26118506 then (q == 26088008) else (if q < 26248899 then (q == 26118506) else (q == 26248899))) else (if q < 26387503 then (q == 26336997) else (if q < 26428423 then (q == 26387503) else (q == 26428423)))))) else (if q < 27177872 then (if q < 26848731 then (if q < 26562002 then (if q < 26521763 then (q == 26430337) else (q == 26521763)) else (if q < 26673751 then (q == 26562002) else (if q < 26774615 then (q == 26673751) else (q == 26774615)))) else (if q < 26996434 then (if q < 26864769 then (q == 26848731) else (if q < 26905008 then (q == 26864769) else (q == 26905008))) else (if q < 27043612 then (q == 26996434) else (if q < 27084532 then (q == 27043612) else (q == 27084532))))) else (if q < 27652543 then (if q < 27286349 then (if q < 27193009 then (q == 27177872) else (q == 27193009)) else (if q < 27421286 then (q == 27286349) else (if q < 27596266 then (q == 27421286) else (q == 27596266)))) else (if q < 28219346 then (if q < 27876340 then (q == 27652543) else (if q < 28145337 then (q == 27876340) else (q == 28145337))) else (if q < 28312686 then (q == 28219346) else (if q < 28444351 then (q == 28312686) else (q == 28444351))))))) else (if q < 31026124 then (if q < 29387189 then (if q < 28831944 then (if q < 28622603 then (if q < 28532449 then (q == 28487666) else (q == 28532449)) else (if q < 28731080 then (q == 28622603) else (if q < 28801446 then (q == 28731080) else (q == 28801446)))) else (if q < 29060221 then (if q < 28966881 then (q == 28831944) else (if q < 29044183 then (q == 28966881) else (q == 29044183))) else (if q < 29100460 then (q == 29060221) else (if q < 29235201 then (q == 29100460) else (q == 29235201))))) else (if q < 30414798 then (if q < 30070520 then (if q < 29478615 then (q == 29387189) else (q == 29478615)) else (if q < 30134724 then (q == 30070520) else (if q < 30370015 then (q == 30134724) else (q == 30370015)))) else (if q < 30683795 then (if q < 30589778 then (q == 30414798) else (if q < 30683118 then (q == 30589778) else (q == 30683118))) else (if q < 30818055 then (q == 30683795) else (if q < 30926532 then (q == 30818055) else (q == 30926532)))))) else (if q < 33221576 then (if q < 32127849 then (if q < 31157789 then (if q < 31117550 then (q == 31026124) else (q == 31117550)) else (if q < 31582641 then (q == 31157789) else (if q < 31773659 then (q == 31582641) else (q == 31773659)))) else (if q < 32783958 then (if q < 32472127 then (q == 32127849) else (if q < 32565467 then (q == 32472127) else (q == 32565467))) else (if q < 32875384 then (q == 32783958) else (if q < 33128236 then (q == 32875384) else (q == 33128236))))) else (if q < 35278905 then (if q < 34323301 then (if q < 33531493 then (q == 33221576) else (if q < 33639970 then (q == 33531493) else (q == 33639970))) else (if q < 34666307 then (q == 34323301) else (if q < 34979410 then (q == 34666307) else (q == 34979410)))) else (if q < 37036739 then (if q < 35413842 then (q == 35278905) else (if q < 36861759 then (q == 35413842) else (q == 36861759))) else (if q < 38919088 then (q == 37036739) else (if q < 39575197 then (q == 38919088) else (q == 39575197)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkUp5 : scan (rejectedDemand queries 126065450 20355895 hit5) upCost 5 41766888 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part0 : scan hit5 (downCost.drop 3) 5 39575197 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part1 : scan hit5 (downCost.drop 4) 4 36284217 3290980 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part2 : scan hit5 (downCost.drop 5) 3 30948012 8627185 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part3 : scan hit5 (downCost.drop 5) 2 23887306 15687891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part4 : scan hit5 (downCost.drop 4) 3 30948012 8627185 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 3 30948012 8627185 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 3 30948012 8627185
    (by decide) (by decide) checkDown5Part2 checkDown5Part3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part5 : scan hit5 (downCost.drop 3) 4 36284217 3290980 = false := by
  change scan hit5 (5336205 :: downCost.drop 4) 4 36284217 3290980 = false
  exact scan_reassemble hit5 5336205 (downCost.drop 4) 4 36284217 3290980
    (by decide) (by decide) checkDown5Part1 checkDown5Part4

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part6 : scan hit5 (downCost.drop 2) 5 39575197 0 = false := by
  change scan hit5 (3290980 :: downCost.drop 3) 5 39575197 0 = false
  exact scan_reassemble hit5 3290980 (downCost.drop 3) 5 39575197 0
    (by decide) (by decide) checkDown5Part0 checkDown5Part5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part7 : scan hit5 (downCost.drop 4) 4 37043652 2531545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part8 : scan hit5 (downCost.drop 6) 3 31707447 7867750 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part9 : scan hit5 (downCost.drop 6) 2 24387988 15187209 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part10 : scan hit5 (downCost.drop 5) 3 31707447 7867750 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 3 31707447 7867750 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 3 31707447 7867750
    (by decide) (by decide) checkDown5Part8 checkDown5Part9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part11 : scan hit5 (downCost.drop 5) 2 24646741 14928456 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part12 : scan hit5 (downCost.drop 4) 3 31707447 7867750 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 3 31707447 7867750 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 3 31707447 7867750
    (by decide) (by decide) checkDown5Part10 checkDown5Part11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part13 : scan hit5 (downCost.drop 3) 4 37043652 2531545 = false := by
  change scan hit5 (5336205 :: downCost.drop 4) 4 37043652 2531545 = false
  exact scan_reassemble hit5 5336205 (downCost.drop 4) 4 37043652 2531545
    (by decide) (by decide) checkDown5Part7 checkDown5Part12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part14 : scan hit5 (downCost.drop 8) 3 33752672 5822525 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part15 : scan hit5 (downCost.drop 8) 2 25702900 13872297 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part16 : scan hit5 (downCost.drop 7) 3 33752672 5822525 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 3 33752672 5822525 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 3 33752672 5822525
    (by decide) (by decide) checkDown5Part14 checkDown5Part15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part17 : scan hit5 (downCost.drop 7) 2 25938836 13636361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part18 : scan hit5 (downCost.drop 6) 3 33752672 5822525 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 3 33752672 5822525 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 3 33752672 5822525
    (by decide) (by decide) checkDown5Part16 checkDown5Part17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part19 : scan hit5 (downCost.drop 6) 2 26433213 13141984 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part20 : scan hit5 (downCost.drop 5) 3 33752672 5822525 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 3 33752672 5822525 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 3 33752672 5822525
    (by decide) (by decide) checkDown5Part18 checkDown5Part19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part21 : scan hit5 (downCost.drop 6) 2 26691966 12883231 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part22 : scan hit5 (downCost.drop 6) 1 19372507 20202690 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part23 : scan hit5 (downCost.drop 5) 2 26691966 12883231 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 2 26691966 12883231 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 2 26691966 12883231
    (by decide) (by decide) checkDown5Part21 checkDown5Part22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part24 : scan hit5 (downCost.drop 4) 3 33752672 5822525 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 3 33752672 5822525 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 3 33752672 5822525
    (by decide) (by decide) checkDown5Part20 checkDown5Part23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part25 : scan hit5 (downCost.drop 13) 2 28416467 11158730 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part26 : scan hit5 (downCost.drop 13) 1 17762730 21812467 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part27 : scan hit5 (downCost.drop 12) 2 28416467 11158730 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 28416467 11158730 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 28416467 11158730
    (by decide) (by decide) checkDown5Part25 checkDown5Part26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part28 : scan hit5 (downCost.drop 12) 1 18062249 21512948 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part29 : scan hit5 (downCost.drop 11) 2 28416467 11158730 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 28416467 11158730 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 28416467 11158730
    (by decide) (by decide) checkDown5Part27 checkDown5Part28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part30 : scan hit5 (downCost.drop 11) 1 18553702 21021495 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part31 : scan hit5 (downCost.drop 10) 2 28416467 11158730 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 28416467 11158730 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 28416467 11158730
    (by decide) (by decide) checkDown5Part29 checkDown5Part30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part32 : scan hit5 (downCost.drop 10) 1 19099038 20476159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part33 : scan hit5 (downCost.drop 9) 2 28416467 11158730 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 28416467 11158730 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 28416467 11158730
    (by decide) (by decide) checkDown5Part31 checkDown5Part32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part34 : scan hit5 (downCost.drop 9) 1 19293444 20281753 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part35 : scan hit5 (downCost.drop 8) 2 28416467 11158730 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 28416467 11158730 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 28416467 11158730
    (by decide) (by decide) checkDown5Part33 checkDown5Part34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part36 : scan hit5 (downCost.drop 8) 1 20366695 19208502 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part37 : scan hit5 (downCost.drop 7) 2 28416467 11158730 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 28416467 11158730 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 28416467 11158730
    (by decide) (by decide) checkDown5Part35 checkDown5Part36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part38 : scan hit5 (downCost.drop 7) 1 20602631 18972566 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part39 : scan hit5 (downCost.drop 6) 2 28416467 11158730 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 28416467 11158730 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 28416467 11158730
    (by decide) (by decide) checkDown5Part37 checkDown5Part38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part40 : scan hit5 (downCost.drop 6) 1 21097008 18478189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part41 : scan hit5 (downCost.drop 5) 2 28416467 11158730 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 2 28416467 11158730 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 2 28416467 11158730
    (by decide) (by decide) checkDown5Part39 checkDown5Part40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part42 : scan hit5 (downCost.drop 5) 1 21355761 18219436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part43 : scan hit5 (downCost.drop 4) 2 28416467 11158730 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 2 28416467 11158730 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 2 28416467 11158730
    (by decide) (by decide) checkDown5Part41 checkDown5Part42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part44 : scan hit5 (downCost.drop 3) 3 33752672 5822525 = false := by
  change scan hit5 (5336205 :: downCost.drop 4) 3 33752672 5822525 = false
  exact scan_reassemble hit5 5336205 (downCost.drop 4) 3 33752672 5822525
    (by decide) (by decide) checkDown5Part24 checkDown5Part43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part45 : scan hit5 (downCost.drop 2) 4 37043652 2531545 = false := by
  change scan hit5 (3290980 :: downCost.drop 3) 4 37043652 2531545 = false
  exact scan_reassemble hit5 3290980 (downCost.drop 3) 4 37043652 2531545
    (by decide) (by decide) checkDown5Part13 checkDown5Part44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part46 : scan hit5 (downCost.drop 1) 5 39575197 0 = false := by
  change scan hit5 (2531545 :: downCost.drop 2) 5 39575197 0 = false
  exact scan_reassemble hit5 2531545 (downCost.drop 2) 5 39575197 0
    (by decide) (by decide) checkDown5Part6 checkDown5Part45

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part47 : scan hit5 (downCost.drop 4) 4 37438738 2136459 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part48 : scan hit5 (downCost.drop 6) 3 32102533 7472664 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part49 : scan hit5 (downCost.drop 6) 2 24783074 14792123 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part50 : scan hit5 (downCost.drop 5) 3 32102533 7472664 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 3 32102533 7472664 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 3 32102533 7472664
    (by decide) (by decide) checkDown5Part48 checkDown5Part49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part51 : scan hit5 (downCost.drop 5) 2 25041827 14533370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part52 : scan hit5 (downCost.drop 4) 3 32102533 7472664 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 3 32102533 7472664 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 3 32102533 7472664
    (by decide) (by decide) checkDown5Part50 checkDown5Part51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part53 : scan hit5 (downCost.drop 3) 4 37438738 2136459 = false := by
  change scan hit5 (5336205 :: downCost.drop 4) 4 37438738 2136459 = false
  exact scan_reassemble hit5 5336205 (downCost.drop 4) 4 37438738 2136459
    (by decide) (by decide) checkDown5Part47 checkDown5Part52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part54 : scan hit5 (downCost.drop 8) 3 34147758 5427439 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part55 : scan hit5 (downCost.drop 8) 2 26097986 13477211 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part56 : scan hit5 (downCost.drop 7) 3 34147758 5427439 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 3 34147758 5427439 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 3 34147758 5427439
    (by decide) (by decide) checkDown5Part54 checkDown5Part55

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part57 : scan hit5 (downCost.drop 7) 2 26333922 13241275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part58 : scan hit5 (downCost.drop 6) 3 34147758 5427439 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 3 34147758 5427439 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 3 34147758 5427439
    (by decide) (by decide) checkDown5Part56 checkDown5Part57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part59 : scan hit5 (downCost.drop 7) 2 26828299 12746898 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part60 : scan hit5 (downCost.drop 7) 1 19014463 20560734 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part61 : scan hit5 (downCost.drop 6) 2 26828299 12746898 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 26828299 12746898 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 26828299 12746898
    (by decide) (by decide) checkDown5Part59 checkDown5Part60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part62 : scan hit5 (downCost.drop 5) 3 34147758 5427439 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 3 34147758 5427439 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 3 34147758 5427439
    (by decide) (by decide) checkDown5Part58 checkDown5Part61

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part63 : scan hit5 (downCost.drop 9) 2 27087052 12488145 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part64 : scan hit5 (downCost.drop 9) 1 17964029 21611168 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part65 : scan hit5 (downCost.drop 8) 2 27087052 12488145 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 27087052 12488145 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 27087052 12488145
    (by decide) (by decide) checkDown5Part63 checkDown5Part64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part66 : scan hit5 (downCost.drop 8) 1 19037280 20537917 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part67 : scan hit5 (downCost.drop 7) 2 27087052 12488145 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 27087052 12488145 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 27087052 12488145
    (by decide) (by decide) checkDown5Part65 checkDown5Part66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part68 : scan hit5 (downCost.drop 7) 1 19273216 20301981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part69 : scan hit5 (downCost.drop 6) 2 27087052 12488145 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 27087052 12488145 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 27087052 12488145
    (by decide) (by decide) checkDown5Part67 checkDown5Part68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part70 : scan hit5 (downCost.drop 6) 1 19767593 19807604 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part71 : scan hit5 (downCost.drop 5) 2 27087052 12488145 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 2 27087052 12488145 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 2 27087052 12488145
    (by decide) (by decide) checkDown5Part69 checkDown5Part70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part72 : scan hit5 (downCost.drop 4) 3 34147758 5427439 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 3 34147758 5427439 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 3 34147758 5427439
    (by decide) (by decide) checkDown5Part62 checkDown5Part71

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part73 : scan hit5 (downCost.drop 13) 2 28811553 10763644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part74 : scan hit5 (downCost.drop 13) 1 18157816 21417381 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part75 : scan hit5 (downCost.drop 12) 2 28811553 10763644 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 28811553 10763644 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 28811553 10763644
    (by decide) (by decide) checkDown5Part73 checkDown5Part74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part76 : scan hit5 (downCost.drop 12) 1 18457335 21117862 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part77 : scan hit5 (downCost.drop 11) 2 28811553 10763644 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 28811553 10763644 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 28811553 10763644
    (by decide) (by decide) checkDown5Part75 checkDown5Part76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part78 : scan hit5 (downCost.drop 11) 1 18948788 20626409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part79 : scan hit5 (downCost.drop 10) 2 28811553 10763644 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 28811553 10763644 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 28811553 10763644
    (by decide) (by decide) checkDown5Part77 checkDown5Part78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part80 : scan hit5 (downCost.drop 10) 1 19494124 20081073 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part81 : scan hit5 (downCost.drop 9) 2 28811553 10763644 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 28811553 10763644 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 28811553 10763644
    (by decide) (by decide) checkDown5Part79 checkDown5Part80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part82 : scan hit5 (downCost.drop 9) 1 19688530 19886667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part83 : scan hit5 (downCost.drop 8) 2 28811553 10763644 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 28811553 10763644 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 28811553 10763644
    (by decide) (by decide) checkDown5Part81 checkDown5Part82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part84 : scan hit5 (downCost.drop 8) 1 20761781 18813416 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part85 : scan hit5 (downCost.drop 7) 2 28811553 10763644 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 28811553 10763644 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 28811553 10763644
    (by decide) (by decide) checkDown5Part83 checkDown5Part84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part86 : scan hit5 (downCost.drop 7) 1 20997717 18577480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part87 : scan hit5 (downCost.drop 6) 2 28811553 10763644 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 28811553 10763644 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 28811553 10763644
    (by decide) (by decide) checkDown5Part85 checkDown5Part86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part88 : scan hit5 (downCost.drop 6) 1 21492094 18083103 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part89 : scan hit5 (downCost.drop 5) 2 28811553 10763644 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 2 28811553 10763644 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 2 28811553 10763644
    (by decide) (by decide) checkDown5Part87 checkDown5Part88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part90 : scan hit5 (downCost.drop 5) 1 21750847 17824350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part91 : scan hit5 (downCost.drop 4) 2 28811553 10763644 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 2 28811553 10763644 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 2 28811553 10763644
    (by decide) (by decide) checkDown5Part89 checkDown5Part90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part92 : scan hit5 (downCost.drop 3) 3 34147758 5427439 = false := by
  change scan hit5 (5336205 :: downCost.drop 4) 3 34147758 5427439 = false
  exact scan_reassemble hit5 5336205 (downCost.drop 4) 3 34147758 5427439
    (by decide) (by decide) checkDown5Part72 checkDown5Part91

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part93 : scan hit5 (downCost.drop 2) 4 37438738 2136459 = false := by
  change scan hit5 (3290980 :: downCost.drop 3) 4 37438738 2136459 = false
  exact scan_reassemble hit5 3290980 (downCost.drop 3) 4 37438738 2136459
    (by decide) (by decide) checkDown5Part53 checkDown5Part92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part94 : scan hit5 (downCost.drop 9) 3 34907193 4668004 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part95 : scan hit5 (downCost.drop 9) 2 25784170 13791027 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part96 : scan hit5 (downCost.drop 8) 3 34907193 4668004 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 3 34907193 4668004 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 3 34907193 4668004
    (by decide) (by decide) checkDown5Part94 checkDown5Part95

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part97 : scan hit5 (downCost.drop 8) 2 26857421 12717776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part98 : scan hit5 (downCost.drop 7) 3 34907193 4668004 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 3 34907193 4668004 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 3 34907193 4668004
    (by decide) (by decide) checkDown5Part96 checkDown5Part97

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part99 : scan hit5 (downCost.drop 9) 2 27093357 12481840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part100 : scan hit5 (downCost.drop 9) 1 17970334 21604863 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part101 : scan hit5 (downCost.drop 8) 2 27093357 12481840 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 27093357 12481840 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 27093357 12481840
    (by decide) (by decide) checkDown5Part99 checkDown5Part100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part102 : scan hit5 (downCost.drop 8) 1 19043585 20531612 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part103 : scan hit5 (downCost.drop 7) 2 27093357 12481840 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 27093357 12481840 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 27093357 12481840
    (by decide) (by decide) checkDown5Part101 checkDown5Part102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part104 : scan hit5 (downCost.drop 6) 3 34907193 4668004 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 3 34907193 4668004 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 3 34907193 4668004
    (by decide) (by decide) checkDown5Part98 checkDown5Part103

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part105 : scan hit5 (downCost.drop 13) 2 27587734 11987463 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part106 : scan hit5 (downCost.drop 13) 1 16933997 22641200 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part107 : scan hit5 (downCost.drop 12) 2 27587734 11987463 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 27587734 11987463 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 27587734 11987463
    (by decide) (by decide) checkDown5Part105 checkDown5Part106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part108 : scan hit5 (downCost.drop 12) 1 17233516 22341681 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part109 : scan hit5 (downCost.drop 11) 2 27587734 11987463 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 27587734 11987463 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 27587734 11987463
    (by decide) (by decide) checkDown5Part107 checkDown5Part108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part110 : scan hit5 (downCost.drop 11) 1 17724969 21850228 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part111 : scan hit5 (downCost.drop 10) 2 27587734 11987463 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 27587734 11987463 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 27587734 11987463
    (by decide) (by decide) checkDown5Part109 checkDown5Part110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part112 : scan hit5 (downCost.drop 10) 1 18270305 21304892 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part113 : scan hit5 (downCost.drop 9) 2 27587734 11987463 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 27587734 11987463 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 27587734 11987463
    (by decide) (by decide) checkDown5Part111 checkDown5Part112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part114 : scan hit5 (downCost.drop 9) 1 18464711 21110486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part115 : scan hit5 (downCost.drop 8) 2 27587734 11987463 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 27587734 11987463 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 27587734 11987463
    (by decide) (by decide) checkDown5Part113 checkDown5Part114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part116 : scan hit5 (downCost.drop 8) 1 19537962 20037235 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part117 : scan hit5 (downCost.drop 7) 2 27587734 11987463 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 27587734 11987463 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 27587734 11987463
    (by decide) (by decide) checkDown5Part115 checkDown5Part116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part118 : scan hit5 (downCost.drop 7) 1 19773898 19801299 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part119 : scan hit5 (downCost.drop 6) 2 27587734 11987463 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 27587734 11987463 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 27587734 11987463
    (by decide) (by decide) checkDown5Part117 checkDown5Part118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part120 : scan hit5 (downCost.drop 5) 3 34907193 4668004 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 3 34907193 4668004 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 3 34907193 4668004
    (by decide) (by decide) checkDown5Part104 checkDown5Part119

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part121 : scan hit5 (downCost.drop 13) 2 27846487 11728710 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part122 : scan hit5 (downCost.drop 13) 1 17192750 22382447 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part123 : scan hit5 (downCost.drop 12) 2 27846487 11728710 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 27846487 11728710 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 27846487 11728710
    (by decide) (by decide) checkDown5Part121 checkDown5Part122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part124 : scan hit5 (downCost.drop 12) 1 17492269 22082928 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part125 : scan hit5 (downCost.drop 11) 2 27846487 11728710 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 27846487 11728710 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 27846487 11728710
    (by decide) (by decide) checkDown5Part123 checkDown5Part124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part126 : scan hit5 (downCost.drop 11) 1 17983722 21591475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part127 : scan hit5 (downCost.drop 10) 2 27846487 11728710 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 27846487 11728710 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 27846487 11728710
    (by decide) (by decide) checkDown5Part125 checkDown5Part126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part128 : scan hit5 (downCost.drop 10) 1 18529058 21046139 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part129 : scan hit5 (downCost.drop 9) 2 27846487 11728710 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 27846487 11728710 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 27846487 11728710
    (by decide) (by decide) checkDown5Part127 checkDown5Part128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part130 : scan hit5 (downCost.drop 9) 1 18723464 20851733 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part131 : scan hit5 (downCost.drop 8) 2 27846487 11728710 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 27846487 11728710 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 27846487 11728710
    (by decide) (by decide) checkDown5Part129 checkDown5Part130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part132 : scan hit5 (downCost.drop 8) 1 19796715 19778482 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part133 : scan hit5 (downCost.drop 7) 2 27846487 11728710 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 27846487 11728710 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 27846487 11728710
    (by decide) (by decide) checkDown5Part131 checkDown5Part132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part134 : scan hit5 (downCost.drop 7) 1 20032651 19542546 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part135 : scan hit5 (downCost.drop 6) 2 27846487 11728710 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 27846487 11728710 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 27846487 11728710
    (by decide) (by decide) checkDown5Part133 checkDown5Part134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part136 : scan hit5 (downCost.drop 6) 1 20527028 19048169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part137 : scan hit5 (downCost.drop 5) 2 27846487 11728710 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 2 27846487 11728710 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 2 27846487 11728710
    (by decide) (by decide) checkDown5Part135 checkDown5Part136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part138 : scan hit5 (downCost.drop 4) 3 34907193 4668004 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 3 34907193 4668004 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 3 34907193 4668004
    (by decide) (by decide) checkDown5Part120 checkDown5Part137

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part139 : scan hit5 (downCost.drop 13) 2 29570988 10004209 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part140 : scan hit5 (downCost.drop 13) 1 18917251 20657946 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part141 : scan hit5 (downCost.drop 12) 2 29570988 10004209 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 29570988 10004209 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 29570988 10004209
    (by decide) (by decide) checkDown5Part139 checkDown5Part140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part142 : scan hit5 (downCost.drop 12) 1 19216770 20358427 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part143 : scan hit5 (downCost.drop 11) 2 29570988 10004209 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 29570988 10004209 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 29570988 10004209
    (by decide) (by decide) checkDown5Part141 checkDown5Part142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part144 : scan hit5 (downCost.drop 11) 1 19708223 19866974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part145 : scan hit5 (downCost.drop 10) 2 29570988 10004209 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 29570988 10004209 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 29570988 10004209
    (by decide) (by decide) checkDown5Part143 checkDown5Part144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part146 : scan hit5 (downCost.drop 10) 1 20253559 19321638 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part147 : scan hit5 (downCost.drop 9) 2 29570988 10004209 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 29570988 10004209 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 29570988 10004209
    (by decide) (by decide) checkDown5Part145 checkDown5Part146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part148 : scan hit5 (downCost.drop 9) 1 20447965 19127232 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part149 : scan hit5 (downCost.drop 8) 2 29570988 10004209 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 29570988 10004209 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 29570988 10004209
    (by decide) (by decide) checkDown5Part147 checkDown5Part148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part150 : scan hit5 (downCost.drop 8) 1 21521216 18053981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part151 : scan hit5 (downCost.drop 7) 2 29570988 10004209 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 29570988 10004209 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 29570988 10004209
    (by decide) (by decide) checkDown5Part149 checkDown5Part150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part152 : scan hit5 (downCost.drop 7) 1 21757152 17818045 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part153 : scan hit5 (downCost.drop 6) 2 29570988 10004209 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 29570988 10004209 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 29570988 10004209
    (by decide) (by decide) checkDown5Part151 checkDown5Part152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part154 : scan hit5 (downCost.drop 6) 1 22251529 17323668 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part155 : scan hit5 (downCost.drop 5) 2 29570988 10004209 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 2 29570988 10004209 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 2 29570988 10004209
    (by decide) (by decide) checkDown5Part153 checkDown5Part154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part156 : scan hit5 (downCost.drop 5) 1 22510282 17064915 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part157 : scan hit5 (downCost.drop 4) 2 29570988 10004209 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 2 29570988 10004209 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 2 29570988 10004209
    (by decide) (by decide) checkDown5Part155 checkDown5Part156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part158 : scan hit5 (downCost.drop 3) 3 34907193 4668004 = false := by
  change scan hit5 (5336205 :: downCost.drop 4) 3 34907193 4668004 = false
  exact scan_reassemble hit5 5336205 (downCost.drop 4) 3 34907193 4668004
    (by decide) (by decide) checkDown5Part138 checkDown5Part157

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part159 : scan hit5 (downCost.drop 13) 2 31616213 7958984 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part160 : scan hit5 (downCost.drop 13) 1 20962476 18612721 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part161 : scan hit5 (downCost.drop 12) 2 31616213 7958984 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 31616213 7958984 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 31616213 7958984
    (by decide) (by decide) checkDown5Part159 checkDown5Part160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part162 : scan hit5 (downCost.drop 12) 1 21261995 18313202 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part163 : scan hit5 (downCost.drop 11) 2 31616213 7958984 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 31616213 7958984 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 31616213 7958984
    (by decide) (by decide) checkDown5Part161 checkDown5Part162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part164 : scan hit5 (downCost.drop 11) 1 21753448 17821749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part165 : scan hit5 (downCost.drop 10) 2 31616213 7958984 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 31616213 7958984 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 31616213 7958984
    (by decide) (by decide) checkDown5Part163 checkDown5Part164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part166 : scan hit5 (downCost.drop 10) 1 22298784 17276413 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part167 : scan hit5 (downCost.drop 9) 2 31616213 7958984 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 31616213 7958984 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 31616213 7958984
    (by decide) (by decide) checkDown5Part165 checkDown5Part166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part168 : scan hit5 (downCost.drop 9) 1 22493190 17082007 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part169 : scan hit5 (downCost.drop 8) 2 31616213 7958984 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 31616213 7958984 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 31616213 7958984
    (by decide) (by decide) checkDown5Part167 checkDown5Part168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part170 : scan hit5 (downCost.drop 8) 1 23566441 16008756 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part171 : scan hit5 (downCost.drop 7) 2 31616213 7958984 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 31616213 7958984 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 31616213 7958984
    (by decide) (by decide) checkDown5Part169 checkDown5Part170

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part172 : scan hit5 (downCost.drop 7) 1 23802377 15772820 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part173 : scan hit5 (downCost.drop 6) 2 31616213 7958984 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 31616213 7958984 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 31616213 7958984
    (by decide) (by decide) checkDown5Part171 checkDown5Part172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part174 : scan hit5 (downCost.drop 6) 1 24296754 15278443 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part175 : scan hit5 (downCost.drop 5) 2 31616213 7958984 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 2 31616213 7958984 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 2 31616213 7958984
    (by decide) (by decide) checkDown5Part173 checkDown5Part174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part176 : scan hit5 (downCost.drop 5) 1 24555507 15019690 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part177 : scan hit5 (downCost.drop 4) 2 31616213 7958984 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 2 31616213 7958984 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 2 31616213 7958984
    (by decide) (by decide) checkDown5Part175 checkDown5Part176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part178 : scan hit5 (downCost.drop 4) 1 26280008 13295189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part179 : scan hit5 (downCost.drop 3) 2 31616213 7958984 = false := by
  change scan hit5 (5336205 :: downCost.drop 4) 2 31616213 7958984 = false
  exact scan_reassemble hit5 5336205 (downCost.drop 4) 2 31616213 7958984
    (by decide) (by decide) checkDown5Part177 checkDown5Part178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part180 : scan hit5 (downCost.drop 2) 3 34907193 4668004 = false := by
  change scan hit5 (3290980 :: downCost.drop 3) 3 34907193 4668004 = false
  exact scan_reassemble hit5 3290980 (downCost.drop 3) 3 34907193 4668004
    (by decide) (by decide) checkDown5Part158 checkDown5Part179

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part181 : scan hit5 (downCost.drop 1) 4 37438738 2136459 = false := by
  change scan hit5 (2531545 :: downCost.drop 2) 4 37438738 2136459 = false
  exact scan_reassemble hit5 2531545 (downCost.drop 2) 4 37438738 2136459
    (by decide) (by decide) checkDown5Part93 checkDown5Part180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5 : scan hit5 (downCost.drop 0) 5 39575197 0 = false := by
  change scan hit5 (2136459 :: downCost.drop 1) 5 39575197 0 = false
  exact scan_reassemble hit5 2136459 (downCost.drop 1) 5 39575197 0
    (by decide) (by decide) checkDown5Part46 checkDown5Part181

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=5) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    q ≠ 126065450 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludes 126065450 62122783 5 5 20355895 22547586
      downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([2136459,2531545,3290980,5336205,7060706] : List ℕ).toFinset downCost.toFinset 5 7060706 20355895
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([460808,2942989,4581924,6339758,8222107] : List ℕ).toFinset upCost.toFinset 5 8222107 22547586
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact checkUp5
  · simpa only [List.drop_zero] using checkDown5
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

private def hit6 (q : ℕ) : Bool := (if q < 28639652 then (q == 27983543) else (if q < 30696981 then (q == 28639652) else (q == 30696981)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkUp6 : scan (rejectedDemand queries 126065450 27675354 hit6) upCost 6 34447429 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown6 : scan hit6 (downCost.drop 0) 6 30696981 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem row6 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=6) (cy : y.card=6) {q : ℕ} (hq : q∈queries) :
    q ≠ 126065450 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludes 126065450 62122783 6 6 27675354 31425802
      downCost upCost queries hit6 downOrder upOrder qBound
  · exact floor ([2136459,2531545,3290980,5336205,7060706,7319459] : List ℕ).toFinset downCost.toFinset 6 7319459 27675354
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([460808,2942989,4581924,6339758,8222107,8878216] : List ℕ).toFinset upCost.toFinset 6 8878216 31425802
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact checkUp6
  · simpa only [List.drop_zero] using checkDown6
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro q hq x y hx hy same part
  have cases : y.card=5 ∨ y.card=6 := by omega
  rcases cases with c5 | c6
  · exact row5 x y hx hy (by omega) c5 hq
  · exact row6 x y hx hy (by omega) c6 hq
end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := SparseExchangePoints.answer
