import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1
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
private def hit4 (q : ℕ) : Bool := (if q < 58187179 then (if q < 56027047 then (if q < 54665504 then (if q < 54260594 then (if q < 53950819 then (if q < 53925736 then (q == 53917969) else (if q < 53943238 then (q == 53925736) else (q == 53943238))) else (if q < 54151160 then (if q < 54079201 then (q == 53950819) else (q == 54079201)) else (if q < 54179280 then (q == 54151160) else (q == 54179280)))) else (if q < 54291404 then (if q < 54262803 then (q == 54260594) else (if q < 54276379 then (q == 54262803) else (q == 54276379))) else (if q < 54403047 then (if q < 54372237 then (q == 54291404) else (q == 54372237)) else (if q < 54553861 then (q == 54403047) else (q == 54553861))))) else (if q < 55303792 then (if q < 55065595 then (if q < 54937517 then (q == 54665504) else (if q < 55023914 then (q == 54937517) else (q == 55023914))) else (if q < 55163548 then (if q < 55090982 then (q == 55065595) else (q == 55090982)) else (if q < 55272982 then (q == 55163548) else (q == 55272982)))) else (if q < 55599077 then (if q < 55398736 then (q == 55303792) else (if q < 55566249 then (q == 55398736) else (q == 55566249))) else (if q < 55739321 then (if q < 55708511 then (q == 55599077) else (q == 55708511)) else (if q < 56001778 then (q == 55739321) else (q == 56001778)))))) else (if q < 57130539 then (if q < 56611465 then (if q < 56385434 then (if q < 56146271 then (q == 56027047) else (if q < 56346612 then (q == 56146271) else (q == 56346612))) else (if q < 56486856 then (if q < 56456046 then (q == 56385434) else (q == 56456046)) else (if q < 56538899 then (q == 56486856) else (q == 56538899)))) else (if q < 56751709 then (if q < 56720899 then (q == 56611465) else (if q < 56749313 then (q == 56720899) else (q == 56749313))) else (if q < 57021326 then (if q < 57014166 then (q == 56751709) else (q == 57014166)) else (if q < 57039435 then (q == 57021326) else (q == 57039435))))) else (if q < 57359000 then (if q < 57174791 then (if q < 57132969 then (q == 57130539) else (if q < 57149404 then (q == 57132969) else (q == 57149404))) else (if q < 57270783 then (if q < 57239973 then (q == 57174791) else (q == 57239973)) else (if q < 57286434 then (q == 57270783) else (q == 57286434)))) else (if q < 57533240 then (if q < 57468434 then (q == 57359000) else (if q < 57499244 then (q == 57468434) else (q == 57499244))) else (if q < 58033714 then (if q < 57761701 then (q == 57533240) else (q == 57761701)) else (if q < 58161792 then (q == 58033714) else (q == 58161792))))))) else (if q < 60731825 then (if q < 59370243 then (if q < 58648016 then (if q < 58385559 then (if q < 58245315 then (q == 58187179) else (if q < 58354749 then (q == 58245315) else (q == 58354749))) else (if q < 58578456 then (if q < 58469243 then (q == 58385559) else (q == 58469243)) else (if q < 58622708 then (q == 58578456) else (q == 58622708)))) else (if q < 58981157 then (if q < 58687890 then (q == 58648016) else (if q < 58718700 then (q == 58687890) else (q == 58718700))) else (if q < 59216778 then (if q < 59006426 then (q == 58981157) else (q == 59006426)) else (if q < 59325991 then (q == 59216778) else (q == 59325991))))) else (if q < 60128783 then (if q < 59481631 then (if q < 59435425 then (q == 59370243) else (if q < 59466235 then (q == 59435425) else (q == 59466235))) else (if q < 59728692 then (if q < 59635096 then (q == 59481631) else (q == 59635096)) else (if q < 60000705 then (q == 59728692) else (q == 60000705)))) else (if q < 60329124 then (if q < 60154170 then (q == 60128783) else (if q < 60229166 then (q == 60154170) else (q == 60229166))) else (if q < 60438558 then (if q < 60382631 then (q == 60329124) else (q == 60382631)) else (if q < 60469368 then (q == 60438558) else (q == 60469368)))))) else (if q < 63417937 then (if q < 61602087 then (if q < 61341512 then (if q < 61115481 then (q == 60731825) else (if q < 61268946 then (q == 61115481) else (q == 61268946))) else (if q < 61450946 then (if q < 61448622 then (q == 61341512) else (q == 61448622)) else (if q < 61481756 then (q == 61450946) else (q == 61481756)))) else (if q < 62349622 then (if q < 61744213 then (q == 61602087) else (if q < 62196157 then (q == 61744213) else (q == 62196157))) else (if q < 63308503 then (if q < 63199290 then (q == 62349622) else (q == 63199290)) else (if q < 63352755 then (q == 63308503) else (q == 63352755))))) else (if q < 66332134 then (if q < 64211678 then (if q < 63448747 then (q == 63417937) else (if q < 63711204 then (q == 63448747) else (q == 63711204))) else (if q < 65309856 then (if q < 64365143 then (q == 64211678) else (q == 64365143)) else (if q < 66178669 then (q == 65309856) else (q == 66178669)))) else (if q < 69752177 then (if q < 69611933 then (if q < 66432213 then (q == 66332134) else (q == 66432213)) else (if q < 69721367 then (q == 69611933) else (q == 69721367))) else (if q < 72482099 then (if q < 70014634 then (q == 69752177) else (q == 70014634)) else (if q < 72635564 then (q == 72482099) else (q == 72635564))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 239061468 53732300 hit4) (upCost.drop 0) 4 36953913 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 3) 4 72635564 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 5) 3 58421143 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 5) 2 42223468 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 4) 3 58421143 14214421 = false := by
  change scan (hit4) (16197675 :: downCost.drop 5) 3 58421143 14214421 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 5) 3 58421143 14214421
    (by decide) (by decide) down4Chunk1 down4Chunk2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 4) 2 42482221 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 3) 3 58421143 14214421 = false := by
  change scan (hit4) (15938922 :: downCost.drop 4) 3 58421143 14214421 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 4) 3 58421143 14214421
    (by decide) (by decide) down4Chunk3 down4Chunk4

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 2) 4 72635564 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 3) 4 72635564 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 3) 4 72635564 0
    (by decide) (by decide) down4Chunk0 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 7) 3 60466368 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 7) 2 43538380 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 6) 3 60466368 12169196 = false := by
  change scan (hit4) (16927988 :: downCost.drop 7) 3 60466368 12169196 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 7) 3 60466368 12169196
    (by decide) (by decide) down4Chunk7 down4Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 6) 2 43774316 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 5) 3 60466368 12169196 = false := by
  change scan (hit4) (16692052 :: downCost.drop 6) 3 60466368 12169196 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 6) 3 60466368 12169196
    (by decide) (by decide) down4Chunk9 down4Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 5) 2 44268693 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 4) 3 60466368 12169196 = false := by
  change scan (hit4) (16197675 :: downCost.drop 5) 3 60466368 12169196 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 5) 3 60466368 12169196
    (by decide) (by decide) down4Chunk11 down4Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 5) 2 44527446 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 5) 1 28329771 44305793 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 4) 2 44527446 28108118 = false := by
  change scan (hit4) (16197675 :: downCost.drop 5) 2 44527446 28108118 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 5) 2 44527446 28108118
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 3) 3 60466368 12169196 = false := by
  change scan (hit4) (15938922 :: downCost.drop 4) 3 60466368 12169196 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 4) 3 60466368 12169196
    (by decide) (by decide) down4Chunk13 down4Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 12) 2 46251947 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 12) 1 26719994 45915570 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 11) 2 46251947 26383617 = false := by
  change scan (hit4) (19531953 :: downCost.drop 12) 2 46251947 26383617 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 12) 2 46251947 26383617
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 11) 1 27019513 45616051 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 10) 2 46251947 26383617 = false := by
  change scan (hit4) (19232434 :: downCost.drop 11) 2 46251947 26383617 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 11) 2 46251947 26383617
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 10) 1 27510966 45124598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 9) 2 46251947 26383617 = false := by
  change scan (hit4) (18740981 :: downCost.drop 10) 2 46251947 26383617 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 10) 2 46251947 26383617
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 9) 1 28056302 44579262 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 8) 2 46251947 26383617 = false := by
  change scan (hit4) (18195645 :: downCost.drop 9) 2 46251947 26383617 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 9) 2 46251947 26383617
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 8) 1 28250708 44384856 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 7) 2 46251947 26383617 = false := by
  change scan (hit4) (18001239 :: downCost.drop 8) 2 46251947 26383617 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 8) 2 46251947 26383617
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 7) 1 29323959 43311605 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 6) 2 46251947 26383617 = false := by
  change scan (hit4) (16927988 :: downCost.drop 7) 2 46251947 26383617 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 7) 2 46251947 26383617
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 6) 1 29559895 43075669 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 5) 2 46251947 26383617 = false := by
  change scan (hit4) (16692052 :: downCost.drop 6) 2 46251947 26383617 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 6) 2 46251947 26383617
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 5) 1 30054272 42581292 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 4) 2 46251947 26383617 = false := by
  change scan (hit4) (16197675 :: downCost.drop 5) 2 46251947 26383617 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 5) 2 46251947 26383617
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 4) 1 30313025 42322539 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 3) 2 46251947 26383617 = false := by
  change scan (hit4) (15938922 :: downCost.drop 4) 2 46251947 26383617 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 4) 2 46251947 26383617
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 2) 3 60466368 12169196 = false := by
  change scan (hit4) (14214421 :: downCost.drop 3) 3 60466368 12169196 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 3) 3 60466368 12169196
    (by decide) (by decide) down4Chunk17 down4Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 1) 4 72635564 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 2) 4 72635564 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 2) 4 72635564 0
    (by decide) (by decide) down4Chunk6 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 8) 3 61225803 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 8) 2 43224564 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 7) 3 61225803 11409761 = false := by
  change scan (hit4) (18001239 :: downCost.drop 8) 3 61225803 11409761 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 8) 3 61225803 11409761
    (by decide) (by decide) down4Chunk39 down4Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 7) 2 44297815 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 6) 3 61225803 11409761 = false := by
  change scan (hit4) (16927988 :: downCost.drop 7) 3 61225803 11409761 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 7) 3 61225803 11409761
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 6) 2 44533751 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 5) 3 61225803 11409761 = false := by
  change scan (hit4) (16692052 :: downCost.drop 6) 3 61225803 11409761 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 6) 3 61225803 11409761
    (by decide) (by decide) down4Chunk43 down4Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 12) 2 45028128 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 12) 1 25496175 47139389 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 11) 2 45028128 27607436 = false := by
  change scan (hit4) (19531953 :: downCost.drop 12) 2 45028128 27607436 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 12) 2 45028128 27607436
    (by decide) (by decide) down4Chunk46 down4Chunk47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 11) 1 25795694 46839870 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 10) 2 45028128 27607436 = false := by
  change scan (hit4) (19232434 :: downCost.drop 11) 2 45028128 27607436 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 11) 2 45028128 27607436
    (by decide) (by decide) down4Chunk48 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 10) 1 26287147 46348417 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 9) 2 45028128 27607436 = false := by
  change scan (hit4) (18740981 :: downCost.drop 10) 2 45028128 27607436 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 10) 2 45028128 27607436
    (by decide) (by decide) down4Chunk50 down4Chunk51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 9) 1 26832483 45803081 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 8) 2 45028128 27607436 = false := by
  change scan (hit4) (18195645 :: downCost.drop 9) 2 45028128 27607436 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 9) 2 45028128 27607436
    (by decide) (by decide) down4Chunk52 down4Chunk53

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 8) 1 27026889 45608675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 7) 2 45028128 27607436 = false := by
  change scan (hit4) (18001239 :: downCost.drop 8) 2 45028128 27607436 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 8) 2 45028128 27607436
    (by decide) (by decide) down4Chunk54 down4Chunk55

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 7) 1 28100140 44535424 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 6) 2 45028128 27607436 = false := by
  change scan (hit4) (16927988 :: downCost.drop 7) 2 45028128 27607436 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 7) 2 45028128 27607436
    (by decide) (by decide) down4Chunk56 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 6) 1 28336076 44299488 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 5) 2 45028128 27607436 = false := by
  change scan (hit4) (16692052 :: downCost.drop 6) 2 45028128 27607436 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 6) 2 45028128 27607436
    (by decide) (by decide) down4Chunk58 down4Chunk59

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 4) 3 61225803 11409761 = false := by
  change scan (hit4) (16197675 :: downCost.drop 5) 3 61225803 11409761 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 5) 3 61225803 11409761
    (by decide) (by decide) down4Chunk45 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 12) 2 45286881 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 12) 1 25754928 46880636 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 11) 2 45286881 27348683 = false := by
  change scan (hit4) (19531953 :: downCost.drop 12) 2 45286881 27348683 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 12) 2 45286881 27348683
    (by decide) (by decide) down4Chunk62 down4Chunk63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 11) 1 26054447 46581117 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 10) 2 45286881 27348683 = false := by
  change scan (hit4) (19232434 :: downCost.drop 11) 2 45286881 27348683 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 11) 2 45286881 27348683
    (by decide) (by decide) down4Chunk64 down4Chunk65

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 10) 1 26545900 46089664 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 9) 2 45286881 27348683 = false := by
  change scan (hit4) (18740981 :: downCost.drop 10) 2 45286881 27348683 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 10) 2 45286881 27348683
    (by decide) (by decide) down4Chunk66 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 9) 1 27091236 45544328 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 8) 2 45286881 27348683 = false := by
  change scan (hit4) (18195645 :: downCost.drop 9) 2 45286881 27348683 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 9) 2 45286881 27348683
    (by decide) (by decide) down4Chunk68 down4Chunk69

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 8) 1 27285642 45349922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 7) 2 45286881 27348683 = false := by
  change scan (hit4) (18001239 :: downCost.drop 8) 2 45286881 27348683 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 8) 2 45286881 27348683
    (by decide) (by decide) down4Chunk70 down4Chunk71

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 7) 1 28358893 44276671 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 6) 2 45286881 27348683 = false := by
  change scan (hit4) (16927988 :: downCost.drop 7) 2 45286881 27348683 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 7) 2 45286881 27348683
    (by decide) (by decide) down4Chunk72 down4Chunk73

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 6) 1 28594829 44040735 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 5) 2 45286881 27348683 = false := by
  change scan (hit4) (16692052 :: downCost.drop 6) 2 45286881 27348683 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 6) 2 45286881 27348683
    (by decide) (by decide) down4Chunk74 down4Chunk75

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 5) 1 29089206 43546358 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 4) 2 45286881 27348683 = false := by
  change scan (hit4) (16197675 :: downCost.drop 5) 2 45286881 27348683 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 5) 2 45286881 27348683
    (by decide) (by decide) down4Chunk76 down4Chunk77

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 3) 3 61225803 11409761 = false := by
  change scan (hit4) (15938922 :: downCost.drop 4) 3 61225803 11409761 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 4) 3 61225803 11409761
    (by decide) (by decide) down4Chunk61 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 12) 2 47011382 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 12) 1 27479429 45156135 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 11) 2 47011382 25624182 = false := by
  change scan (hit4) (19531953 :: downCost.drop 12) 2 47011382 25624182 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 12) 2 47011382 25624182
    (by decide) (by decide) down4Chunk80 down4Chunk81

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 11) 1 27778948 44856616 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 10) 2 47011382 25624182 = false := by
  change scan (hit4) (19232434 :: downCost.drop 11) 2 47011382 25624182 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 11) 2 47011382 25624182
    (by decide) (by decide) down4Chunk82 down4Chunk83

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 10) 1 28270401 44365163 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 9) 2 47011382 25624182 = false := by
  change scan (hit4) (18740981 :: downCost.drop 10) 2 47011382 25624182 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 10) 2 47011382 25624182
    (by decide) (by decide) down4Chunk84 down4Chunk85

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 9) 1 28815737 43819827 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 8) 2 47011382 25624182 = false := by
  change scan (hit4) (18195645 :: downCost.drop 9) 2 47011382 25624182 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 9) 2 47011382 25624182
    (by decide) (by decide) down4Chunk86 down4Chunk87

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 8) 1 29010143 43625421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 7) 2 47011382 25624182 = false := by
  change scan (hit4) (18001239 :: downCost.drop 8) 2 47011382 25624182 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 8) 2 47011382 25624182
    (by decide) (by decide) down4Chunk88 down4Chunk89

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 7) 1 30083394 42552170 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 6) 2 47011382 25624182 = false := by
  change scan (hit4) (16927988 :: downCost.drop 7) 2 47011382 25624182 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 7) 2 47011382 25624182
    (by decide) (by decide) down4Chunk90 down4Chunk91

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 6) 1 30319330 42316234 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 5) 2 47011382 25624182 = false := by
  change scan (hit4) (16692052 :: downCost.drop 6) 2 47011382 25624182 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 6) 2 47011382 25624182
    (by decide) (by decide) down4Chunk92 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 5) 1 30813707 41821857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 4) 2 47011382 25624182 = false := by
  change scan (hit4) (16197675 :: downCost.drop 5) 2 47011382 25624182 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 5) 2 47011382 25624182
    (by decide) (by decide) down4Chunk94 down4Chunk95

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 4) 1 31072460 41563104 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 3) 2 47011382 25624182 = false := by
  change scan (hit4) (15938922 :: downCost.drop 4) 2 47011382 25624182 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 4) 2 47011382 25624182
    (by decide) (by decide) down4Chunk96 down4Chunk97

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 2) 3 61225803 11409761 = false := by
  change scan (hit4) (14214421 :: downCost.drop 3) 3 61225803 11409761 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 3) 3 61225803 11409761
    (by decide) (by decide) down4Chunk79 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 12) 2 49056607 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 12) 1 29524654 43110910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 11) 2 49056607 23578957 = false := by
  change scan (hit4) (19531953 :: downCost.drop 12) 2 49056607 23578957 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 12) 2 49056607 23578957
    (by decide) (by decide) down4Chunk100 down4Chunk101

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 11) 1 29824173 42811391 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 10) 2 49056607 23578957 = false := by
  change scan (hit4) (19232434 :: downCost.drop 11) 2 49056607 23578957 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 11) 2 49056607 23578957
    (by decide) (by decide) down4Chunk102 down4Chunk103

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 10) 1 30315626 42319938 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 9) 2 49056607 23578957 = false := by
  change scan (hit4) (18740981 :: downCost.drop 10) 2 49056607 23578957 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 10) 2 49056607 23578957
    (by decide) (by decide) down4Chunk104 down4Chunk105

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 9) 1 30860962 41774602 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 8) 2 49056607 23578957 = false := by
  change scan (hit4) (18195645 :: downCost.drop 9) 2 49056607 23578957 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 9) 2 49056607 23578957
    (by decide) (by decide) down4Chunk106 down4Chunk107

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 8) 1 31055368 41580196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 7) 2 49056607 23578957 = false := by
  change scan (hit4) (18001239 :: downCost.drop 8) 2 49056607 23578957 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 8) 2 49056607 23578957
    (by decide) (by decide) down4Chunk108 down4Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 7) 1 32128619 40506945 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 6) 2 49056607 23578957 = false := by
  change scan (hit4) (16927988 :: downCost.drop 7) 2 49056607 23578957 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 7) 2 49056607 23578957
    (by decide) (by decide) down4Chunk110 down4Chunk111

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 6) 1 32364555 40271009 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 5) 2 49056607 23578957 = false := by
  change scan (hit4) (16692052 :: downCost.drop 6) 2 49056607 23578957 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 6) 2 49056607 23578957
    (by decide) (by decide) down4Chunk112 down4Chunk113

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 5) 1 32858932 39776632 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 4) 2 49056607 23578957 = false := by
  change scan (hit4) (16197675 :: downCost.drop 5) 2 49056607 23578957 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 5) 2 49056607 23578957
    (by decide) (by decide) down4Chunk114 down4Chunk115

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 4) 1 33117685 39517879 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 3) 2 49056607 23578957 = false := by
  change scan (hit4) (15938922 :: downCost.drop 4) 2 49056607 23578957 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 4) 2 49056607 23578957
    (by decide) (by decide) down4Chunk116 down4Chunk117

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 3) 1 34842186 37793378 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 2) 2 49056607 23578957 = false := by
  change scan (hit4) (14214421 :: downCost.drop 3) 2 49056607 23578957 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 3) 2 49056607 23578957
    (by decide) (by decide) down4Chunk118 down4Chunk119

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 1) 3 61225803 11409761 = false := by
  change scan (hit4) (12169196 :: downCost.drop 2) 3 61225803 11409761 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 2) 3 61225803 11409761
    (by decide) (by decide) down4Chunk99 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 4 72635564 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 1) 4 72635564 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 1) 4 72635564 0
    (by decide) (by decide) down4Chunk38 down4Chunk121

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239061468 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239061468 90686213 4 4 53732300 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([11409761,12169196,14214421,15938922] : List ℕ).toFinset downCost.toFinset 4 15938922 53732300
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1.H4 := SparseExchangePoints.answer
