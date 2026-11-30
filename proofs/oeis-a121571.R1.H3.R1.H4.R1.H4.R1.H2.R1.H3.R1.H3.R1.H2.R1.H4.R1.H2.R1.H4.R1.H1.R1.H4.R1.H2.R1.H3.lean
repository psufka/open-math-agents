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
private theorem qBound : ∀ q ∈ queries, q ≤ 255189549+91831934 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 40496757 then (if q < 37400560 then (if q < 35952643 then (if q < 35373203 then (if q < 35168138 then (if q < 34872866 then (q == 34610623) else (if q < 34875476 then (q == 34872866) else (q == 34875476))) else (if q < 35168716 then (q == 35168138) else (if q < 35206007 then (q == 35168716) else (q == 35206007)))) else (if q < 35603667 then (if q < 35433569 then (q == 35373203) else (if q < 35511368 then (q == 35433569) else (q == 35511368))) else (if q < 35623011 then (q == 35603667) else (if q < 35844840 then (q == 35623011) else (q == 35844840))))) else (if q < 36616055 then (if q < 36181104 then (if q < 35953542 then (q == 35952643) else (if q < 36069461 then (q == 35953542) else (q == 36069461))) else (if q < 36209783 then (q == 36181104) else (if q < 36351202 then (q == 36209783) else (q == 36351202)))) else (if q < 36959285 then (if q < 36767876 then (q == 36616055) else (if q < 36956675 then (q == 36767876) else (q == 36956675))) else (if q < 37251947 then (if q < 37135129 then (q == 36959285) else (q == 37135129)) else (if q < 37363590 then (q == 37251947) else (q == 37363590)))))) else (if q < 39151228 then (if q < 38148095 then (if q < 37950362 then (if q < 37517378 then (q == 37400560) else (if q < 37706820 then (q == 37517378) else (q == 37706820))) else (if q < 37969063 then (q == 37950362) else (if q < 38036452 then (q == 37969063) else (q == 38036452)))) else (if q < 38699864 then (if q < 38264913 then (q == 38148095) else (if q < 38583046 then (q == 38264913) else (q == 38583046))) else (if q < 38718601 then (q == 38699864) else (if q < 39048840 then (q == 38718601) else (q == 39048840))))) else (if q < 39936054 then (if q < 39447399 then (if q < 39218938 then (q == 39151228) else (if q < 39330581 then (q == 39218938) else (q == 39330581))) else (if q < 39484369 then (q == 39447399) else (if q < 39730989 then (q == 39484369) else (q == 39730989)))) else (if q < 40231326 then (if q < 40163616 then (q == 39936054) else (if q < 40166518 then (q == 40163616) else (q == 40166518))) else (if q < 40333714 then (if q < 40231904 then (q == 40231326) else (q == 40231904)) else (if q < 40494147 then (q == 40333714) else (q == 40494147))))))) else (if q < 44896565 then (if q < 42130607 then (if q < 41414390 then (if q < 41178906 then (if q < 40666855 then (q == 40496757) else (if q < 40914053 then (q == 40666855) else (q == 40914053))) else (if q < 41244292 then (q == 41178906) else (if q < 41346102 then (q == 41244292) else (q == 41346102)))) else (if q < 41697980 then (if q < 41676633 then (q == 41414390) else (if q < 41679243 then (q == 41676633) else (q == 41679243))) else (if q < 41814798 then (q == 41697980) else (if q < 41926441 then (q == 41814798) else (q == 41926441))))) else (if q < 43313093 then (if q < 42513213 then (if q < 42247425 then (q == 42130607) else (if q < 42426778 then (q == 42247425) else (q == 42426778))) else (if q < 43145897 then (q == 42513213) else (if q < 43262715 then (q == 43145897) else (q == 43262715)))) else (if q < 43893432 then (if q < 43429911 then (q == 43313093) else (if q < 43781789 then (q == 43429911) else (q == 43781789))) else (if q < 44214416 then (if q < 44010250 then (q == 43893432) else (q == 44010250)) else (if q < 44794177 then (q == 44214416) else (q == 44794177)))))) else (if q < 49616523 then (if q < 46239484 then (if q < 45396902 then (if q < 45226804 then (q == 44896565) else (if q < 45229706 then (q == 45226804) else (q == 45229706))) else (if q < 45908953 then (q == 45396902) else (if q < 45977241 then (q == 45908953) else (q == 45977241)))) else (if q < 46989629 then (if q < 46242094 then (q == 46239484) else (if q < 46409290 then (q == 46242094) else (q == 46409290))) else (if q < 47992762 then (if q < 47875944 then (q == 46989629) else (q == 47875944)) else (if q < 48434037 then (q == 47992762) else (q == 48434037))))) else (if q < 52712720 then (if q < 50972141 then (if q < 49959753 then (q == 49616523) else (if q < 50517846 then (q == 49959753) else (q == 50517846))) else (if q < 51530234 then (q == 50972141) else (if q < 51700332 then (q == 51530234) else (q == 51700332)))) else (if q < 54679711 then (if q < 53497225 then (q == 52712720) else (if q < 54179374 then (q == 53497225) else (q == 54179374))) else (if q < 57275571 then (if q < 56263183 then (q == 54679711) else (q == 56263183)) else (if q < 59242562 then (q == 57275571) else (q == 59242562))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 255189549 34593632 hit5) (upCost.drop 0) 5 57238302 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 7) 3 59242562 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 7) 2 42550510 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 6) 3 59242562 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 3 59242562 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 3 59242562 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 6) 2 43044887 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 5) 3 59242562 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 3 59242562 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 3 59242562 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 5) 2 43303640 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 4) 3 59242562 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 3 59242562 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 3 59242562 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 13) 2 45028141 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 13) 1 25496188 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 12) 2 45028141 14214421 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 45028141 14214421 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 45028141 14214421
    (by decide) (by decide) down5Chunk7 down5Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 12) 1 25795707 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 11) 2 45028141 14214421 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 45028141 14214421 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 45028141 14214421
    (by decide) (by decide) down5Chunk9 down5Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 11) 1 26287160 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 10) 2 45028141 14214421 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 45028141 14214421 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 45028141 14214421
    (by decide) (by decide) down5Chunk11 down5Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 10) 1 26832496 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 9) 2 45028141 14214421 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 45028141 14214421 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 45028141 14214421
    (by decide) (by decide) down5Chunk13 down5Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 9) 1 27026902 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 8) 2 45028141 14214421 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 45028141 14214421 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 45028141 14214421
    (by decide) (by decide) down5Chunk15 down5Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 8) 1 28100153 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 7) 2 45028141 14214421 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 45028141 14214421 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 45028141 14214421
    (by decide) (by decide) down5Chunk17 down5Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 7) 1 28336089 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 6) 2 45028141 14214421 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 45028141 14214421 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 45028141 14214421
    (by decide) (by decide) down5Chunk19 down5Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 6) 1 28830466 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 5) 2 45028141 14214421 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 45028141 14214421 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 45028141 14214421
    (by decide) (by decide) down5Chunk21 down5Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 5) 1 29089219 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 4) 2 45028141 14214421 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 2 45028141 14214421 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 2 45028141 14214421
    (by decide) (by decide) down5Chunk23 down5Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 3) 3 59242562 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 4) 3 59242562 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 4) 3 59242562 0
    (by decide) (by decide) down5Chunk6 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 13) 2 47073366 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 13) 1 27541413 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 12) 2 47073366 12169196 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 47073366 12169196 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 47073366 12169196
    (by decide) (by decide) down5Chunk27 down5Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 12) 1 27840932 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 11) 2 47073366 12169196 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 47073366 12169196 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 47073366 12169196
    (by decide) (by decide) down5Chunk29 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 11) 1 28332385 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 10) 2 47073366 12169196 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 47073366 12169196 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 47073366 12169196
    (by decide) (by decide) down5Chunk31 down5Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 10) 1 28877721 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 9) 2 47073366 12169196 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 47073366 12169196 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 47073366 12169196
    (by decide) (by decide) down5Chunk33 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 9) 1 29072127 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 8) 2 47073366 12169196 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 47073366 12169196 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 47073366 12169196
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 8) 1 30145378 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 7) 2 47073366 12169196 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 47073366 12169196 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 47073366 12169196
    (by decide) (by decide) down5Chunk37 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 7) 1 30381314 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 6) 2 47073366 12169196 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 47073366 12169196 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 47073366 12169196
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 6) 1 30875691 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 5) 2 47073366 12169196 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 47073366 12169196 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 47073366 12169196
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 5) 1 31134444 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 4) 2 47073366 12169196 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 2 47073366 12169196 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 2 47073366 12169196
    (by decide) (by decide) down5Chunk43 down5Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 4) 1 32858945 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 3) 2 47073366 12169196 = false := by
  change scan (hit5) (14214421 :: downCost.drop 4) 2 47073366 12169196 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 4) 2 47073366 12169196
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 2) 3 59242562 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 3) 3 59242562 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 3) 3 59242562 0
    (by decide) (by decide) down5Chunk26 down5Chunk47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 13) 2 47832801 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 13) 1 28300848 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 12) 2 47832801 11409761 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 47832801 11409761 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 47832801 11409761
    (by decide) (by decide) down5Chunk49 down5Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 12) 1 28600367 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 11) 2 47832801 11409761 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 47832801 11409761 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 47832801 11409761
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 11) 1 29091820 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 10) 2 47832801 11409761 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 47832801 11409761 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 47832801 11409761
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 10) 1 29637156 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 9) 2 47832801 11409761 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 47832801 11409761 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 47832801 11409761
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 9) 1 29831562 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 8) 2 47832801 11409761 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 47832801 11409761 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 47832801 11409761
    (by decide) (by decide) down5Chunk57 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 8) 1 30904813 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 7) 2 47832801 11409761 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 47832801 11409761 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 47832801 11409761
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 7) 1 31140749 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 6) 2 47832801 11409761 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 47832801 11409761 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 47832801 11409761
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 6) 1 31635126 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 5) 2 47832801 11409761 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 47832801 11409761 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 47832801 11409761
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 5) 1 31893879 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 4) 2 47832801 11409761 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 2 47832801 11409761 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 2 47832801 11409761
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 4) 1 33618380 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 3) 2 47832801 11409761 = false := by
  change scan (hit5) (14214421 :: downCost.drop 4) 2 47832801 11409761 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 4) 2 47832801 11409761
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 3) 1 35663605 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 2) 2 47832801 11409761 = false := by
  change scan (hit5) (12169196 :: downCost.drop 3) 2 47832801 11409761 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 3) 2 47832801 11409761
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 1) 3 59242562 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 2) 3 59242562 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 2) 3 59242562 0
    (by decide) (by decide) down5Chunk48 down5Chunk71

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 13) 2 48227887 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 13) 1 28695934 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 12) 2 48227887 11014675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 48227887 11014675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 48227887 11014675
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 12) 1 28995453 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 11) 2 48227887 11014675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 48227887 11014675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 48227887 11014675
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 11) 1 29486906 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 10) 2 48227887 11014675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 48227887 11014675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 48227887 11014675
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 10) 1 30032242 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 9) 2 48227887 11014675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 48227887 11014675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 48227887 11014675
    (by decide) (by decide) down5Chunk79 down5Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 9) 1 30226648 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 8) 2 48227887 11014675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 48227887 11014675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 48227887 11014675
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 8) 1 31299899 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 7) 2 48227887 11014675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 48227887 11014675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 48227887 11014675
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 7) 1 31535835 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 6) 2 48227887 11014675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 48227887 11014675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 48227887 11014675
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 6) 1 32030212 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 5) 2 48227887 11014675 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 48227887 11014675 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 48227887 11014675
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 5) 1 32288965 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 4) 2 48227887 11014675 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 2 48227887 11014675 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 2 48227887 11014675
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 4) 1 34013466 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 3) 2 48227887 11014675 = false := by
  change scan (hit5) (14214421 :: downCost.drop 4) 2 48227887 11014675 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 4) 2 48227887 11014675
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 3) 1 36058691 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 2) 2 48227887 11014675 = false := by
  change scan (hit5) (12169196 :: downCost.drop 3) 2 48227887 11014675 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 3) 2 48227887 11014675
    (by decide) (by decide) down5Chunk93 down5Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 2) 1 36818126 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 1) 2 48227887 11014675 = false := by
  change scan (hit5) (11409761 :: downCost.drop 2) 2 48227887 11014675 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 2) 2 48227887 11014675
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 59242562 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 1) 3 59242562 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 1) 3 59242562 0
    (by decide) (by decide) down5Chunk72 down5Chunk97

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 255189549 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 255189549 91831934 3 5 34593632 32589372 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := SparseExchangePoints.answer
