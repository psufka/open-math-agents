import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 241599926+105421557 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 57599873 then (if q < 55268866 then (if q < 54256478 then (if q < 53821527 then (if q < 53756141 then (q == 53753239) else (if q < 53820949 then (q == 53756141) else (q == 53820949))) else (if q < 54083770 then (if q < 53923337 then (q == 53821527) else (q == 53923337)) else (if q < 54086380 then (q == 54083770) else (q == 54086380)))) else (if q < 54833915 then (if q < 54503676 then (q == 54256478) else (if q < 54768529 then (q == 54503676) else (q == 54768529))) else (if q < 55004013 then (if q < 54935725 then (q == 54833915) else (q == 54935725)) else (if q < 55266256 then (q == 55004013) else (q == 55266256))))) else (if q < 56102836 then (if q < 55516064 then (if q < 55287603 then (q == 55268866) else (if q < 55404421 then (q == 55287603) else (q == 55404421))) else (if q < 55837048 then (if q < 55720230 then (q == 55516064) else (q == 55720230)) else (if q < 56016401 then (q == 55837048) else (q == 56016401)))) else (if q < 56902716 then (if q < 56735520 then (q == 56102836) else (if q < 56852338 then (q == 56735520) else (q == 56852338))) else (if q < 57371412 then (if q < 57019534 then (q == 56902716) else (q == 57019534)) else (if q < 57483055 then (q == 57371412) else (q == 57483055)))))) else (if q < 61582385 then (if q < 59498576 then (if q < 58486188 then (if q < 57804039 then (q == 57599873) else (if q < 58383800 then (q == 57804039) else (q == 58383800))) else (if q < 58819329 then (if q < 58816427 then (q == 58486188) else (q == 58816427)) else (if q < 58986525 then (q == 58819329) else (q == 58986525)))) else (if q < 59831717 then (if q < 59566864 then (q == 59498576) else (if q < 59829107 then (q == 59566864) else (q == 59829107))) else (if q < 60579252 then (if q < 59998913 then (q == 59831717) else (q == 59998913)) else (if q < 61465567 then (q == 60579252) else (q == 61465567))))) else (if q < 65289955 then (if q < 63549376 then (if q < 62023660 then (q == 61582385) else (if q < 63206146 then (q == 62023660) else (q == 63206146))) else (if q < 64561764 then (if q < 64107469 then (q == 63549376) else (q == 64107469)) else (if q < 65119857 then (q == 64561764) else (q == 65119857)))) else (if q < 68269334 then (if q < 67086848 then (if q < 66302343 then (q == 65289955) else (q == 66302343)) else (if q < 67768997 then (q == 67086848) else (q == 67768997))) else (if q < 70865194 then (if q < 69852806 then (q == 68269334) else (q == 69852806)) else (if q < 72832185 then (q == 70865194) else (q == 72832185)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 241599926 53732300 hit5) (upCost.drop 0) 5 51689257 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 3) 4 72832185 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 5) 3 58617764 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 5) 2 42420089 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 4) 3 58617764 14214421 = false := by
  change scan (hit5) (16197675 :: downCost.drop 5) 3 58617764 14214421 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 5) 3 58617764 14214421
    (by decide) (by decide) down5Chunk1 down5Chunk2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 4) 2 42678842 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 3) 3 58617764 14214421 = false := by
  change scan (hit5) (15938922 :: downCost.drop 4) 3 58617764 14214421 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 4) 3 58617764 14214421
    (by decide) (by decide) down5Chunk3 down5Chunk4

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 2) 4 72832185 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 3) 4 72832185 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 3) 4 72832185 0
    (by decide) (by decide) down5Chunk0 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 7) 3 60662989 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 7) 2 43735001 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 6) 3 60662989 12169196 = false := by
  change scan (hit5) (16927988 :: downCost.drop 7) 3 60662989 12169196 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 7) 3 60662989 12169196
    (by decide) (by decide) down5Chunk7 down5Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 6) 2 43970937 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 5) 3 60662989 12169196 = false := by
  change scan (hit5) (16692052 :: downCost.drop 6) 3 60662989 12169196 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 6) 3 60662989 12169196
    (by decide) (by decide) down5Chunk9 down5Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 5) 2 44465314 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 4) 3 60662989 12169196 = false := by
  change scan (hit5) (16197675 :: downCost.drop 5) 3 60662989 12169196 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 5) 3 60662989 12169196
    (by decide) (by decide) down5Chunk11 down5Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 6) 2 44724067 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 6) 1 28032015 44800170 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 5) 2 44724067 28108118 = false := by
  change scan (hit5) (16692052 :: downCost.drop 6) 2 44724067 28108118 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 6) 2 44724067 28108118
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 5) 1 28526392 44305793 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 4) 2 44724067 28108118 = false := by
  change scan (hit5) (16197675 :: downCost.drop 5) 2 44724067 28108118 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 5) 2 44724067 28108118
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 3) 3 60662989 12169196 = false := by
  change scan (hit5) (15938922 :: downCost.drop 4) 3 60662989 12169196 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 4) 3 60662989 12169196
    (by decide) (by decide) down5Chunk13 down5Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 12) 2 46448568 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 12) 1 26916615 45915570 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 11) 2 46448568 26383617 = false := by
  change scan (hit5) (19531953 :: downCost.drop 12) 2 46448568 26383617 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 12) 2 46448568 26383617
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 11) 1 27216134 45616051 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 10) 2 46448568 26383617 = false := by
  change scan (hit5) (19232434 :: downCost.drop 11) 2 46448568 26383617 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 11) 2 46448568 26383617
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 10) 1 27707587 45124598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 9) 2 46448568 26383617 = false := by
  change scan (hit5) (18740981 :: downCost.drop 10) 2 46448568 26383617 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 10) 2 46448568 26383617
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 9) 1 28252923 44579262 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 8) 2 46448568 26383617 = false := by
  change scan (hit5) (18195645 :: downCost.drop 9) 2 46448568 26383617 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 9) 2 46448568 26383617
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 8) 1 28447329 44384856 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 7) 2 46448568 26383617 = false := by
  change scan (hit5) (18001239 :: downCost.drop 8) 2 46448568 26383617 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 8) 2 46448568 26383617
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 7) 1 29520580 43311605 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 6) 2 46448568 26383617 = false := by
  change scan (hit5) (16927988 :: downCost.drop 7) 2 46448568 26383617 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 7) 2 46448568 26383617
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 6) 1 29756516 43075669 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 5) 2 46448568 26383617 = false := by
  change scan (hit5) (16692052 :: downCost.drop 6) 2 46448568 26383617 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 6) 2 46448568 26383617
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 5) 1 30250893 42581292 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 4) 2 46448568 26383617 = false := by
  change scan (hit5) (16197675 :: downCost.drop 5) 2 46448568 26383617 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 5) 2 46448568 26383617
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 4) 1 30509646 42322539 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 3) 2 46448568 26383617 = false := by
  change scan (hit5) (15938922 :: downCost.drop 4) 2 46448568 26383617 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 4) 2 46448568 26383617
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 2) 3 60662989 12169196 = false := by
  change scan (hit5) (14214421 :: downCost.drop 3) 3 60662989 12169196 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 3) 3 60662989 12169196
    (by decide) (by decide) down5Chunk19 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 1) 4 72832185 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 2) 4 72832185 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 2) 4 72832185 0
    (by decide) (by decide) down5Chunk6 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 8) 3 61422424 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 8) 2 43421185 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 7) 3 61422424 11409761 = false := by
  change scan (hit5) (18001239 :: downCost.drop 8) 3 61422424 11409761 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 8) 3 61422424 11409761
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 7) 2 44494436 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 6) 3 61422424 11409761 = false := by
  change scan (hit5) (16927988 :: downCost.drop 7) 3 61422424 11409761 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 7) 3 61422424 11409761
    (by decide) (by decide) down5Chunk43 down5Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 7) 2 44730372 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 7) 1 27802384 45029801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 6) 2 44730372 28101813 = false := by
  change scan (hit5) (16927988 :: downCost.drop 7) 2 44730372 28101813 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 7) 2 44730372 28101813
    (by decide) (by decide) down5Chunk46 down5Chunk47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 5) 3 61422424 11409761 = false := by
  change scan (hit5) (16692052 :: downCost.drop 6) 3 61422424 11409761 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 6) 3 61422424 11409761
    (by decide) (by decide) down5Chunk45 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 12) 2 45224749 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 12) 1 25692796 47139389 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 11) 2 45224749 27607436 = false := by
  change scan (hit5) (19531953 :: downCost.drop 12) 2 45224749 27607436 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 12) 2 45224749 27607436
    (by decide) (by decide) down5Chunk50 down5Chunk51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 11) 1 25992315 46839870 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 10) 2 45224749 27607436 = false := by
  change scan (hit5) (19232434 :: downCost.drop 11) 2 45224749 27607436 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 11) 2 45224749 27607436
    (by decide) (by decide) down5Chunk52 down5Chunk53

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 10) 1 26483768 46348417 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 9) 2 45224749 27607436 = false := by
  change scan (hit5) (18740981 :: downCost.drop 10) 2 45224749 27607436 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 10) 2 45224749 27607436
    (by decide) (by decide) down5Chunk54 down5Chunk55

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 9) 1 27029104 45803081 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 8) 2 45224749 27607436 = false := by
  change scan (hit5) (18195645 :: downCost.drop 9) 2 45224749 27607436 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 9) 2 45224749 27607436
    (by decide) (by decide) down5Chunk56 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 8) 1 27223510 45608675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 7) 2 45224749 27607436 = false := by
  change scan (hit5) (18001239 :: downCost.drop 8) 2 45224749 27607436 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 8) 2 45224749 27607436
    (by decide) (by decide) down5Chunk58 down5Chunk59

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 7) 1 28296761 44535424 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 6) 2 45224749 27607436 = false := by
  change scan (hit5) (16927988 :: downCost.drop 7) 2 45224749 27607436 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 7) 2 45224749 27607436
    (by decide) (by decide) down5Chunk60 down5Chunk61

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 6) 1 28532697 44299488 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 5) 2 45224749 27607436 = false := by
  change scan (hit5) (16692052 :: downCost.drop 6) 2 45224749 27607436 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 6) 2 45224749 27607436
    (by decide) (by decide) down5Chunk62 down5Chunk63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 4) 3 61422424 11409761 = false := by
  change scan (hit5) (16197675 :: downCost.drop 5) 3 61422424 11409761 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 5) 3 61422424 11409761
    (by decide) (by decide) down5Chunk49 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 12) 2 45483502 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 12) 1 25951549 46880636 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 11) 2 45483502 27348683 = false := by
  change scan (hit5) (19531953 :: downCost.drop 12) 2 45483502 27348683 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 12) 2 45483502 27348683
    (by decide) (by decide) down5Chunk66 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 11) 1 26251068 46581117 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 10) 2 45483502 27348683 = false := by
  change scan (hit5) (19232434 :: downCost.drop 11) 2 45483502 27348683 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 11) 2 45483502 27348683
    (by decide) (by decide) down5Chunk68 down5Chunk69

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 10) 1 26742521 46089664 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 9) 2 45483502 27348683 = false := by
  change scan (hit5) (18740981 :: downCost.drop 10) 2 45483502 27348683 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 10) 2 45483502 27348683
    (by decide) (by decide) down5Chunk70 down5Chunk71

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 9) 1 27287857 45544328 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 8) 2 45483502 27348683 = false := by
  change scan (hit5) (18195645 :: downCost.drop 9) 2 45483502 27348683 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 9) 2 45483502 27348683
    (by decide) (by decide) down5Chunk72 down5Chunk73

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 8) 1 27482263 45349922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 7) 2 45483502 27348683 = false := by
  change scan (hit5) (18001239 :: downCost.drop 8) 2 45483502 27348683 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 8) 2 45483502 27348683
    (by decide) (by decide) down5Chunk74 down5Chunk75

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 7) 1 28555514 44276671 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 6) 2 45483502 27348683 = false := by
  change scan (hit5) (16927988 :: downCost.drop 7) 2 45483502 27348683 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 7) 2 45483502 27348683
    (by decide) (by decide) down5Chunk76 down5Chunk77

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 6) 1 28791450 44040735 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 5) 2 45483502 27348683 = false := by
  change scan (hit5) (16692052 :: downCost.drop 6) 2 45483502 27348683 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 6) 2 45483502 27348683
    (by decide) (by decide) down5Chunk78 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 5) 1 29285827 43546358 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 4) 2 45483502 27348683 = false := by
  change scan (hit5) (16197675 :: downCost.drop 5) 2 45483502 27348683 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 5) 2 45483502 27348683
    (by decide) (by decide) down5Chunk80 down5Chunk81

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 3) 3 61422424 11409761 = false := by
  change scan (hit5) (15938922 :: downCost.drop 4) 3 61422424 11409761 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 4) 3 61422424 11409761
    (by decide) (by decide) down5Chunk65 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 12) 2 47208003 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 12) 1 27676050 45156135 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 11) 2 47208003 25624182 = false := by
  change scan (hit5) (19531953 :: downCost.drop 12) 2 47208003 25624182 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 12) 2 47208003 25624182
    (by decide) (by decide) down5Chunk84 down5Chunk85

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 11) 1 27975569 44856616 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 10) 2 47208003 25624182 = false := by
  change scan (hit5) (19232434 :: downCost.drop 11) 2 47208003 25624182 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 11) 2 47208003 25624182
    (by decide) (by decide) down5Chunk86 down5Chunk87

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 10) 1 28467022 44365163 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 9) 2 47208003 25624182 = false := by
  change scan (hit5) (18740981 :: downCost.drop 10) 2 47208003 25624182 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 10) 2 47208003 25624182
    (by decide) (by decide) down5Chunk88 down5Chunk89

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 9) 1 29012358 43819827 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 8) 2 47208003 25624182 = false := by
  change scan (hit5) (18195645 :: downCost.drop 9) 2 47208003 25624182 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 9) 2 47208003 25624182
    (by decide) (by decide) down5Chunk90 down5Chunk91

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 8) 1 29206764 43625421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 7) 2 47208003 25624182 = false := by
  change scan (hit5) (18001239 :: downCost.drop 8) 2 47208003 25624182 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 8) 2 47208003 25624182
    (by decide) (by decide) down5Chunk92 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 7) 1 30280015 42552170 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 6) 2 47208003 25624182 = false := by
  change scan (hit5) (16927988 :: downCost.drop 7) 2 47208003 25624182 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 7) 2 47208003 25624182
    (by decide) (by decide) down5Chunk94 down5Chunk95

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 6) 1 30515951 42316234 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 5) 2 47208003 25624182 = false := by
  change scan (hit5) (16692052 :: downCost.drop 6) 2 47208003 25624182 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 6) 2 47208003 25624182
    (by decide) (by decide) down5Chunk96 down5Chunk97

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 5) 1 31010328 41821857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 4) 2 47208003 25624182 = false := by
  change scan (hit5) (16197675 :: downCost.drop 5) 2 47208003 25624182 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 5) 2 47208003 25624182
    (by decide) (by decide) down5Chunk98 down5Chunk99

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 4) 1 31269081 41563104 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 3) 2 47208003 25624182 = false := by
  change scan (hit5) (15938922 :: downCost.drop 4) 2 47208003 25624182 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 4) 2 47208003 25624182
    (by decide) (by decide) down5Chunk100 down5Chunk101

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 2) 3 61422424 11409761 = false := by
  change scan (hit5) (14214421 :: downCost.drop 3) 3 61422424 11409761 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 3) 3 61422424 11409761
    (by decide) (by decide) down5Chunk83 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 12) 2 49253228 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 12) 1 29721275 43110910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 11) 2 49253228 23578957 = false := by
  change scan (hit5) (19531953 :: downCost.drop 12) 2 49253228 23578957 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 12) 2 49253228 23578957
    (by decide) (by decide) down5Chunk104 down5Chunk105

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 11) 1 30020794 42811391 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 10) 2 49253228 23578957 = false := by
  change scan (hit5) (19232434 :: downCost.drop 11) 2 49253228 23578957 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 11) 2 49253228 23578957
    (by decide) (by decide) down5Chunk106 down5Chunk107

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 10) 1 30512247 42319938 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 9) 2 49253228 23578957 = false := by
  change scan (hit5) (18740981 :: downCost.drop 10) 2 49253228 23578957 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 10) 2 49253228 23578957
    (by decide) (by decide) down5Chunk108 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 9) 1 31057583 41774602 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 8) 2 49253228 23578957 = false := by
  change scan (hit5) (18195645 :: downCost.drop 9) 2 49253228 23578957 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 9) 2 49253228 23578957
    (by decide) (by decide) down5Chunk110 down5Chunk111

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 8) 1 31251989 41580196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 7) 2 49253228 23578957 = false := by
  change scan (hit5) (18001239 :: downCost.drop 8) 2 49253228 23578957 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 8) 2 49253228 23578957
    (by decide) (by decide) down5Chunk112 down5Chunk113

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 7) 1 32325240 40506945 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 6) 2 49253228 23578957 = false := by
  change scan (hit5) (16927988 :: downCost.drop 7) 2 49253228 23578957 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 7) 2 49253228 23578957
    (by decide) (by decide) down5Chunk114 down5Chunk115

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 6) 1 32561176 40271009 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 5) 2 49253228 23578957 = false := by
  change scan (hit5) (16692052 :: downCost.drop 6) 2 49253228 23578957 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 6) 2 49253228 23578957
    (by decide) (by decide) down5Chunk116 down5Chunk117

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 5) 1 33055553 39776632 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 4) 2 49253228 23578957 = false := by
  change scan (hit5) (16197675 :: downCost.drop 5) 2 49253228 23578957 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 5) 2 49253228 23578957
    (by decide) (by decide) down5Chunk118 down5Chunk119

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 4) 1 33314306 39517879 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 3) 2 49253228 23578957 = false := by
  change scan (hit5) (15938922 :: downCost.drop 4) 2 49253228 23578957 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 4) 2 49253228 23578957
    (by decide) (by decide) down5Chunk120 down5Chunk121

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 3) 1 35038807 37793378 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 2) 2 49253228 23578957 = false := by
  change scan (hit5) (14214421 :: downCost.drop 3) 2 49253228 23578957 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 3) 2 49253228 23578957
    (by decide) (by decide) down5Chunk122 down5Chunk123

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 1) 3 61422424 11409761 = false := by
  change scan (hit5) (12169196 :: downCost.drop 2) 3 61422424 11409761 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 2) 3 61422424 11409761
    (by decide) (by decide) down5Chunk103 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 4 72832185 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 1) 4 72832185 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 1) 4 72832185 0
    (by decide) (by decide) down5Chunk40 down5Chunk125

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 241599926 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 241599926 105421557 4 5 53732300 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([11409761,12169196,14214421,15938922] : List ℕ).toFinset downCost.toFinset 4 15938922 53732300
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1.H4 := SparseExchangePoints.answer
