import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1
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



private def downCost : List ℕ := [14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 251230664+95790819 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 53108231 then (if q < 49329307 then (if q < 47942655 then (if q < 47260506 then (if q < 46683069 then (if q < 46615359 then (if q < 46512971 then (q == 46510361) else (q == 46512971)) else (if q < 46634200 then (q == 46615359) else (q == 46634200))) else (if q < 46911530 then (if q < 46794712 then (q == 46683069) else (q == 46794712)) else (if q < 46930267 then (q == 46911530) else (if q < 47195120 then (q == 46930267) else (q == 47195120))))) else (if q < 47627747 then (if q < 47362894 then (if q < 47362316 then (q == 47260506) else (q == 47362316)) else (if q < 47400185 then (q == 47362894) else (if q < 47430604 then (q == 47400185) else (q == 47430604)))) else (if q < 47695457 then (if q < 47692847 then (q == 47627747) else (q == 47692847)) else (if q < 47696035 then (q == 47695457) else (if q < 47797845 then (q == 47696035) else (q == 47797845)))))) else (if q < 48529427 then (if q < 48147720 then (if q < 48039018 then (if q < 47958278 then (q == 47942655) else (q == 47958278)) else (if q < 48146821 then (q == 48039018) else (q == 48146821))) else (if q < 48375282 then (if q < 48263639 then (q == 48147720) else (q == 48263639)) else (if q < 48378184 then (q == 48375282) else (if q < 48442992 then (q == 48378184) else (q == 48442992))))) else (if q < 48878521 then (if q < 48705813 then (if q < 48545380 then (q == 48529427) else (q == 48545380)) else (if q < 48708423 then (q == 48705813) else (if q < 48810233 then (q == 48708423) else (q == 48810233)))) else (if q < 49140764 then (if q < 48962054 then (q == 48878521) else (q == 48962054)) else (if q < 49162111 then (q == 49140764) else (if q < 49278929 then (q == 49162111) else (q == 49278929))))))) else (if q < 51243018 then (if q < 49977344 then (if q < 49594738 then (if q < 49446125 then (if q < 49390572 then (q == 49329307) else (q == 49390572)) else (if q < 49557768 then (q == 49446125) else (q == 49557768))) else (if q < 49888299 then (if q < 49711556 then (q == 49594738) else (q == 49711556)) else (if q < 49890909 then (q == 49888299) else (if q < 49909646 then (q == 49890909) else (q == 49909646))))) else (if q < 50459091 then (if q < 50144540 then (if q < 50026464 then (q == 49977344) else (q == 50026464)) else (if q < 50230630 then (q == 50144540) else (if q < 50342273 then (q == 50230630) else (q == 50342273)))) else (if q < 50777224 then (if q < 50724879 then (q == 50459091) else (q == 50724879)) else (if q < 50894042 then (q == 50777224) else (if q < 50912779 then (q == 50894042) else (q == 50912779)))))) else (if q < 51993455 then (if q < 51474381 then (if q < 51357563 then (if q < 51245920 then (q == 51243018) else (q == 51245920)) else (if q < 51413116 then (q == 51357563) else (q == 51413116))) else (if q < 51641577 then (if q < 51524759 then (q == 51474381) else (q == 51524759)) else (if q < 51678547 then (q == 51641577) else (if q < 51925167 then (q == 51678547) else (q == 51925167))))) else (if q < 52426082 then (if q < 52258308 then (if q < 52255698 then (q == 51993455) else (q == 52255698)) else (if q < 52360696 then (q == 52258308) else (if q < 52425504 then (q == 52360696) else (q == 52425504)))) else (if q < 52690935 then (if q < 52688325 then (q == 52426082) else (q == 52688325)) else (if q < 52861033 then (q == 52690935) else (if q < 53005843 then (q == 52861033) else (q == 53005843)))))))) else (if q < 59164463 then (if q < 55898168 then (if q < 54008976 then (if q < 53608568 then (if q < 53438470 then (if q < 53373084 then (q == 53108231) else (q == 53373084)) else (if q < 53441372 then (q == 53438470) else (q == 53441372))) else (if q < 53870811 then (if q < 53703615 then (q == 53608568) else (q == 53703615)) else (if q < 53873421 then (q == 53870811) else (if q < 53892158 then (q == 53873421) else (q == 53892158))))) else (if q < 54620956 then (if q < 54450251 then (if q < 54120619 then (q == 54008976) else (q == 54120619)) else (if q < 54451150 then (q == 54450251) else (if q < 54453760 then (q == 54451150) else (q == 54453760)))) else (if q < 55340075 then (if q < 54707391 then (q == 54620956) else (q == 54707391)) else (if q < 55456893 then (q == 55340075) else (if q < 55632737 then (q == 55456893) else (q == 55632737)))))) else (if q < 57546448 then (if q < 56534060 then (if q < 56087610 then (if q < 55975967 then (q == 55898168) else (q == 55975967)) else (if q < 56204428 then (q == 56087610) else (q == 56204428))) else (if q < 56988355 then (if q < 56645703 then (q == 56534060) else (q == 56645703)) else (if q < 57080654 then (q == 56988355) else (if q < 57423884 then (q == 57080654) else (q == 57423884))))) else (if q < 58433662 then (if q < 57828189 then (if q < 57716546 then (q == 57546448) else (q == 57716546)) else (if q < 57981977 then (q == 57828189) else (if q < 58171419 then (q == 57981977) else (q == 58171419)))) else (if q < 58728934 then (if q < 58436272 then (q == 58433662) else (q == 58436272)) else (if q < 58729512 then (q == 58728934) else (if q < 58994365 then (q == 58729512) else (q == 58994365))))))) else (if q < 63291785 then (if q < 60924386 then (if q < 59911998 then (if q < 59513439 then (if q < 59183807 then (q == 59164463) else (q == 59183807)) else (if q < 59741900 then (q == 59513439) else (q == 59741900))) else (if q < 60195588 then (if q < 60176851 then (q == 59911998) else (q == 60176851)) else (if q < 60628215 then (q == 60195588) else (if q < 60695925 then (q == 60628215) else (q == 60695925))))) else (if q < 62143842 then (if q < 61643505 then (if q < 60961356 then (q == 60924386) else (q == 60961356)) else (if q < 61708891 then (q == 61643505) else (if q < 61810701 then (q == 61708891) else (q == 61810701)))) else (if q < 62391040 then (if q < 62279397 then (q == 62143842) else (q == 62279397)) else (if q < 62712024 then (q == 62391040) else (if q < 62891377 then (q == 62712024) else (q == 62891377)))))) else (if q < 66373552 then (if q < 64739702 then (if q < 63727314 then (if q < 63724412 then (q == 63291785) else (q == 63724412)) else (if q < 63894510 then (q == 63727314) else (if q < 64474849 then (q == 63894510) else (q == 64474849)))) else (if q < 65258776 then (if q < 64906898 then (q == 64739702) else (q == 64906898)) else (if q < 65487237 then (q == 65258776) else (if q < 65691403 then (q == 65487237) else (q == 65691403))))) else (if q < 69469749 then (if q < 66873889 then (if q < 66706693 then (q == 66373552) else (q == 66706693)) else (if q < 67454228 then (q == 66873889) else (if q < 68457361 then (q == 67454228) else (q == 68457361)))) else (if q < 71994833 then (if q < 71436740 then (q == 69469749) else (q == 71436740)) else (if q < 73177319 then (q == 71994833) else (if q < 77740170 then (q == 73177319) else (q == 77740170)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 251230664 46351018 hit4) (upCost.drop 0) 4 49439801 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 29) 3 77740170 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 29) 2 55350881 22389289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 28) 3 77740170 0 = false := by
  change scan (hit4) (22389289 :: downCost.drop 29) 3 77740170 0 = false
  exact scan_reassemble (hit4) 22389289 (downCost.drop 29) 3 77740170 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 28) 2 55372800 22367370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 27) 3 77740170 0 = false := by
  change scan (hit4) (22367370 :: downCost.drop 28) 3 77740170 0 = false
  exact scan_reassemble (hit4) 22367370 (downCost.drop 28) 3 77740170 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 27) 2 55385244 22354926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 26) 3 77740170 0 = false := by
  change scan (hit4) (22354926 :: downCost.drop 27) 3 77740170 0 = false
  exact scan_reassemble (hit4) 22354926 (downCost.drop 27) 3 77740170 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 26) 2 55429210 22310960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 25) 3 77740170 0 = false := by
  change scan (hit4) (22310960 :: downCost.drop 26) 3 77740170 0 = false
  exact scan_reassemble (hit4) 22310960 (downCost.drop 26) 3 77740170 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 25) 2 55464661 22275509 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 24) 3 77740170 0 = false := by
  change scan (hit4) (22275509 :: downCost.drop 25) 3 77740170 0 = false
  exact scan_reassemble (hit4) 22275509 (downCost.drop 25) 3 77740170 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 24) 2 55528344 22211826 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 23) 3 77740170 0 = false := by
  change scan (hit4) (22211826 :: downCost.drop 24) 3 77740170 0 = false
  exact scan_reassemble (hit4) 22211826 (downCost.drop 24) 3 77740170 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 23) 2 55635790 22104380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 22) 3 77740170 0 = false := by
  change scan (hit4) (22104380 :: downCost.drop 23) 3 77740170 0 = false
  exact scan_reassemble (hit4) 22104380 (downCost.drop 23) 3 77740170 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 22) 2 55700503 22039667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 21) 3 77740170 0 = false := by
  change scan (hit4) (22039667 :: downCost.drop 22) 3 77740170 0 = false
  exact scan_reassemble (hit4) 22039667 (downCost.drop 22) 3 77740170 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 21) 2 55735880 22004290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 20) 3 77740170 0 = false := by
  change scan (hit4) (22004290 :: downCost.drop 21) 3 77740170 0 = false
  exact scan_reassemble (hit4) 22004290 (downCost.drop 21) 3 77740170 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 20) 2 55813083 21927087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 19) 3 77740170 0 = false := by
  change scan (hit4) (21927087 :: downCost.drop 20) 3 77740170 0 = false
  exact scan_reassemble (hit4) 21927087 (downCost.drop 20) 3 77740170 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 19) 2 55855077 21885093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 18) 3 77740170 0 = false := by
  change scan (hit4) (21885093 :: downCost.drop 19) 3 77740170 0 = false
  exact scan_reassemble (hit4) 21885093 (downCost.drop 19) 3 77740170 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 18) 2 55946282 21793888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 17) 3 77740170 0 = false := by
  change scan (hit4) (21793888 :: downCost.drop 18) 3 77740170 0 = false
  exact scan_reassemble (hit4) 21793888 (downCost.drop 18) 3 77740170 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 17) 2 56350854 21389316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 16) 3 77740170 0 = false := by
  change scan (hit4) (21389316 :: downCost.drop 17) 3 77740170 0 = false
  exact scan_reassemble (hit4) 21389316 (downCost.drop 17) 3 77740170 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 16) 2 56494001 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 15) 3 77740170 0 = false := by
  change scan (hit4) (21246169 :: downCost.drop 16) 3 77740170 0 = false
  exact scan_reassemble (hit4) 21246169 (downCost.drop 16) 3 77740170 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 15) 2 56734732 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 14) 3 77740170 0 = false := by
  change scan (hit4) (21005438 :: downCost.drop 15) 3 77740170 0 = false
  exact scan_reassemble (hit4) 21005438 (downCost.drop 15) 3 77740170 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 14) 2 56822339 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 13) 3 77740170 0 = false := by
  change scan (hit4) (20917831 :: downCost.drop 14) 3 77740170 0 = false
  exact scan_reassemble (hit4) 20917831 (downCost.drop 14) 3 77740170 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 13) 2 57320603 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 12) 3 77740170 0 = false := by
  change scan (hit4) (20419567 :: downCost.drop 13) 3 77740170 0 = false
  exact scan_reassemble (hit4) 20419567 (downCost.drop 13) 3 77740170 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 12) 2 57433108 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 11) 3 77740170 0 = false := by
  change scan (hit4) (20307062 :: downCost.drop 12) 3 77740170 0 = false
  exact scan_reassemble (hit4) 20307062 (downCost.drop 12) 3 77740170 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 11) 2 57798473 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 10) 3 77740170 0 = false := by
  change scan (hit4) (19941697 :: downCost.drop 11) 3 77740170 0 = false
  exact scan_reassemble (hit4) 19941697 (downCost.drop 11) 3 77740170 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 10) 2 58208217 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 9) 3 77740170 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 10) 3 77740170 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 10) 3 77740170 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 10) 2 58507736 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 10) 1 38975783 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 9) 2 58507736 19232434 = false := by
  change scan (hit4) (19531953 :: downCost.drop 10) 2 58507736 19232434 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 10) 2 58507736 19232434
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 8) 3 77740170 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 9) 3 77740170 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 9) 3 77740170 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 10) 2 58999189 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 10) 1 39467236 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 9) 2 58999189 18740981 = false := by
  change scan (hit4) (19531953 :: downCost.drop 10) 2 58999189 18740981 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 10) 2 58999189 18740981
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 9) 1 39766755 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 8) 2 58999189 18740981 = false := by
  change scan (hit4) (19232434 :: downCost.drop 9) 2 58999189 18740981 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 9) 2 58999189 18740981
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 7) 3 77740170 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 8) 3 77740170 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 8) 3 77740170 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 10) 2 59544525 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 10) 1 40012572 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 9) 2 59544525 18195645 = false := by
  change scan (hit4) (19531953 :: downCost.drop 10) 2 59544525 18195645 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 10) 2 59544525 18195645
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 9) 1 40312091 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 8) 2 59544525 18195645 = false := by
  change scan (hit4) (19232434 :: downCost.drop 9) 2 59544525 18195645 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 9) 2 59544525 18195645
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 8) 1 40803544 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 7) 2 59544525 18195645 = false := by
  change scan (hit4) (18740981 :: downCost.drop 8) 2 59544525 18195645 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 8) 2 59544525 18195645
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 6) 3 77740170 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 7) 3 77740170 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 7) 3 77740170 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 10) 2 59738931 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 10) 1 40206978 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 9) 2 59738931 18001239 = false := by
  change scan (hit4) (19531953 :: downCost.drop 10) 2 59738931 18001239 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 10) 2 59738931 18001239
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 9) 1 40506497 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 8) 2 59738931 18001239 = false := by
  change scan (hit4) (19232434 :: downCost.drop 9) 2 59738931 18001239 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 9) 2 59738931 18001239
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 8) 1 40997950 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 7) 2 59738931 18001239 = false := by
  change scan (hit4) (18740981 :: downCost.drop 8) 2 59738931 18001239 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 8) 2 59738931 18001239
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 7) 1 41543286 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 6) 2 59738931 18001239 = false := by
  change scan (hit4) (18195645 :: downCost.drop 7) 2 59738931 18001239 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 7) 2 59738931 18001239
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 5) 3 77740170 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 6) 3 77740170 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 6) 3 77740170 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 10) 2 60812182 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 10) 1 41280229 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 9) 2 60812182 16927988 = false := by
  change scan (hit4) (19531953 :: downCost.drop 10) 2 60812182 16927988 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 10) 2 60812182 16927988
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 9) 1 41579748 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 8) 2 60812182 16927988 = false := by
  change scan (hit4) (19232434 :: downCost.drop 9) 2 60812182 16927988 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 9) 2 60812182 16927988
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 8) 1 42071201 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 7) 2 60812182 16927988 = false := by
  change scan (hit4) (18740981 :: downCost.drop 8) 2 60812182 16927988 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 8) 2 60812182 16927988
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 7) 1 42616537 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 6) 2 60812182 16927988 = false := by
  change scan (hit4) (18195645 :: downCost.drop 7) 2 60812182 16927988 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 7) 2 60812182 16927988
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 6) 1 42810943 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 5) 2 60812182 16927988 = false := by
  change scan (hit4) (18001239 :: downCost.drop 6) 2 60812182 16927988 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 6) 2 60812182 16927988
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 4) 3 77740170 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 5) 3 77740170 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 5) 3 77740170 0
    (by decide) (by decide) down4Chunk68 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 10) 2 61048118 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 10) 1 41516165 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 9) 2 61048118 16692052 = false := by
  change scan (hit4) (19531953 :: downCost.drop 10) 2 61048118 16692052 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 10) 2 61048118 16692052
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 9) 1 41815684 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 8) 2 61048118 16692052 = false := by
  change scan (hit4) (19232434 :: downCost.drop 9) 2 61048118 16692052 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 9) 2 61048118 16692052
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 8) 1 42307137 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 7) 2 61048118 16692052 = false := by
  change scan (hit4) (18740981 :: downCost.drop 8) 2 61048118 16692052 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 8) 2 61048118 16692052
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 7) 1 42852473 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 6) 2 61048118 16692052 = false := by
  change scan (hit4) (18195645 :: downCost.drop 7) 2 61048118 16692052 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 7) 2 61048118 16692052
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 6) 1 43046879 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 5) 2 61048118 16692052 = false := by
  change scan (hit4) (18001239 :: downCost.drop 6) 2 61048118 16692052 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 6) 2 61048118 16692052
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 5) 1 44120130 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 4) 2 61048118 16692052 = false := by
  change scan (hit4) (16927988 :: downCost.drop 5) 2 61048118 16692052 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 5) 2 61048118 16692052
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 3) 3 77740170 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 4) 3 77740170 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 4) 3 77740170 0
    (by decide) (by decide) down4Chunk80 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 10) 2 61542495 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 10) 1 42010542 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 9) 2 61542495 16197675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 10) 2 61542495 16197675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 10) 2 61542495 16197675
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 9) 1 42310061 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 8) 2 61542495 16197675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 9) 2 61542495 16197675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 9) 2 61542495 16197675
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 8) 1 42801514 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 7) 2 61542495 16197675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 8) 2 61542495 16197675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 8) 2 61542495 16197675
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 7) 1 43346850 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 6) 2 61542495 16197675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 7) 2 61542495 16197675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 7) 2 61542495 16197675
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 6) 1 43541256 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 5) 2 61542495 16197675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 6) 2 61542495 16197675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 6) 2 61542495 16197675
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 5) 1 44614507 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 4) 2 61542495 16197675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 5) 2 61542495 16197675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 5) 2 61542495 16197675
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 4) 1 44850443 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 3) 2 61542495 16197675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 4) 2 61542495 16197675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 4) 2 61542495 16197675
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 2) 3 77740170 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 3) 3 77740170 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 3) 3 77740170 0
    (by decide) (by decide) down4Chunk94 down4Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 10) 2 61801248 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 10) 1 42269295 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 9) 2 61801248 15938922 = false := by
  change scan (hit4) (19531953 :: downCost.drop 10) 2 61801248 15938922 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 10) 2 61801248 15938922
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 9) 1 42568814 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 8) 2 61801248 15938922 = false := by
  change scan (hit4) (19232434 :: downCost.drop 9) 2 61801248 15938922 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 9) 2 61801248 15938922
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 8) 1 43060267 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 7) 2 61801248 15938922 = false := by
  change scan (hit4) (18740981 :: downCost.drop 8) 2 61801248 15938922 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 8) 2 61801248 15938922
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 7) 1 43605603 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 6) 2 61801248 15938922 = false := by
  change scan (hit4) (18195645 :: downCost.drop 7) 2 61801248 15938922 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 7) 2 61801248 15938922
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 6) 1 43800009 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 5) 2 61801248 15938922 = false := by
  change scan (hit4) (18001239 :: downCost.drop 6) 2 61801248 15938922 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 6) 2 61801248 15938922
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan (hit4) (downCost.drop 5) 1 44873260 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan (hit4) (downCost.drop 4) 2 61801248 15938922 = false := by
  change scan (hit4) (16927988 :: downCost.drop 5) 2 61801248 15938922 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 5) 2 61801248 15938922
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan (hit4) (downCost.drop 4) 1 45109196 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan (hit4) (downCost.drop 3) 2 61801248 15938922 = false := by
  change scan (hit4) (16692052 :: downCost.drop 4) 2 61801248 15938922 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 4) 2 61801248 15938922
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan (hit4) (downCost.drop 3) 1 45603573 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan (hit4) (downCost.drop 2) 2 61801248 15938922 = false := by
  change scan (hit4) (16197675 :: downCost.drop 3) 2 61801248 15938922 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 3) 2 61801248 15938922
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk128 : scan (hit4) (downCost.drop 1) 3 77740170 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 2) 3 77740170 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 2) 3 77740170 0
    (by decide) (by decide) down4Chunk110 down4Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk129 : scan (hit4) (downCost.drop 10) 2 63525749 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk130 : scan (hit4) (downCost.drop 10) 1 43993796 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk131 : scan (hit4) (downCost.drop 9) 2 63525749 14214421 = false := by
  change scan (hit4) (19531953 :: downCost.drop 10) 2 63525749 14214421 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 10) 2 63525749 14214421
    (by decide) (by decide) down4Chunk129 down4Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk132 : scan (hit4) (downCost.drop 9) 1 44293315 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk133 : scan (hit4) (downCost.drop 8) 2 63525749 14214421 = false := by
  change scan (hit4) (19232434 :: downCost.drop 9) 2 63525749 14214421 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 9) 2 63525749 14214421
    (by decide) (by decide) down4Chunk131 down4Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk134 : scan (hit4) (downCost.drop 8) 1 44784768 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk135 : scan (hit4) (downCost.drop 7) 2 63525749 14214421 = false := by
  change scan (hit4) (18740981 :: downCost.drop 8) 2 63525749 14214421 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 8) 2 63525749 14214421
    (by decide) (by decide) down4Chunk133 down4Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk136 : scan (hit4) (downCost.drop 7) 1 45330104 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk137 : scan (hit4) (downCost.drop 6) 2 63525749 14214421 = false := by
  change scan (hit4) (18195645 :: downCost.drop 7) 2 63525749 14214421 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 7) 2 63525749 14214421
    (by decide) (by decide) down4Chunk135 down4Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk138 : scan (hit4) (downCost.drop 6) 1 45524510 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk139 : scan (hit4) (downCost.drop 5) 2 63525749 14214421 = false := by
  change scan (hit4) (18001239 :: downCost.drop 6) 2 63525749 14214421 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 6) 2 63525749 14214421
    (by decide) (by decide) down4Chunk137 down4Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk140 : scan (hit4) (downCost.drop 5) 1 46597761 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk141 : scan (hit4) (downCost.drop 4) 2 63525749 14214421 = false := by
  change scan (hit4) (16927988 :: downCost.drop 5) 2 63525749 14214421 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 5) 2 63525749 14214421
    (by decide) (by decide) down4Chunk139 down4Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk142 : scan (hit4) (downCost.drop 4) 1 46833697 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk143 : scan (hit4) (downCost.drop 3) 2 63525749 14214421 = false := by
  change scan (hit4) (16692052 :: downCost.drop 4) 2 63525749 14214421 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 4) 2 63525749 14214421
    (by decide) (by decide) down4Chunk141 down4Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk144 : scan (hit4) (downCost.drop 3) 1 47328074 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk145 : scan (hit4) (downCost.drop 2) 2 63525749 14214421 = false := by
  change scan (hit4) (16197675 :: downCost.drop 3) 2 63525749 14214421 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 3) 2 63525749 14214421
    (by decide) (by decide) down4Chunk143 down4Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk146 : scan (hit4) (downCost.drop 2) 1 47586827 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk147 : scan (hit4) (downCost.drop 1) 2 63525749 14214421 = false := by
  change scan (hit4) (15938922 :: downCost.drop 2) 2 63525749 14214421 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 2) 2 63525749 14214421
    (by decide) (by decide) down4Chunk145 down4Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 77740170 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 1) 3 77740170 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 1) 3 77740170 0
    (by decide) (by decide) down4Chunk128 down4Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 251230664 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 251230664 95790819 3 4 46351018 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([14214421,15938922,16197675] : List ℕ).toFinset downCost.toFinset 3 16197675 46351018
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2057329,3505246,4252781,8235293] : List ℕ).toFinset upCost.toFinset 4 8235293 18050649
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H2 := SparseExchangePoints.answer
