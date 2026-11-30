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



private def downCost : List ℕ := [12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 251127338+95894145 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 47208108 then (if q < 44556358 then (if q < 43509610 then (if q < 43111051 then (if q < 42762075 then (if q < 42645257 then (q == 42327124) else (q == 42645257)) else (if q < 42780812 then (q == 42762075) else (q == 42780812))) else (if q < 43281149 then (if q < 43213439 then (q == 43111051) else (q == 43213439)) else (if q < 43392792 then (q == 43281149) else (q == 43392792)))) else (if q < 44225827 then (if q < 43793200 then (if q < 43546580 then (q == 43509610) else (q == 43546580)) else (if q < 43998265 then (q == 43793200) else (q == 43998265))) else (if q < 44293537 then (if q < 44228729 then (q == 44225827) else (q == 44228729)) else (if q < 44294115 then (q == 44293537) else (if q < 44395925 then (q == 44294115) else (q == 44395925)))))) else (if q < 45738844 then (if q < 45241117 then (if q < 44729066 then (if q < 44558968 then (q == 44556358) else (q == 44558968)) else (if q < 44976264 then (q == 44729066) else (q == 44976264))) else (if q < 45408313 then (if q < 45306503 then (q == 45241117) else (q == 45306503)) else (if q < 45476601 then (q == 45408313) else (q == 45476601)))) else (if q < 45988652 then (if q < 45760191 then (if q < 45741454 then (q == 45738844) else (q == 45741454)) else (if q < 45877009 then (q == 45760191) else (q == 45877009))) else (if q < 46309636 then (if q < 46192818 then (q == 45988652) else (q == 46192818)) else (if q < 46488989 then (q == 46309636) else (if q < 46575424 then (q == 46488989) else (q == 46575424))))))) else (if q < 50471501 then (if q < 48856388 then (if q < 47844000 then (if q < 47375304 then (if q < 47324926 then (q == 47208108) else (q == 47324926)) else (if q < 47492122 then (q == 47375304) else (q == 47492122))) else (if q < 48072461 then (if q < 47955643 then (q == 47844000) else (q == 47955643)) else (if q < 48276627 then (q == 48072461) else (q == 48276627)))) else (if q < 49459113 then (if q < 49289015 then (if q < 48958776 then (q == 48856388) else (q == 48958776)) else (if q < 49291917 then (q == 49289015) else (q == 49291917))) else (if q < 50039452 then (if q < 49971164 then (q == 49459113) else (q == 49971164)) else (if q < 50301695 then (q == 50039452) else (if q < 50304305 then (q == 50301695) else (q == 50304305)))))) else (if q < 55592445 then (if q < 52496248 then (if q < 51938155 then (if q < 51051840 then (q == 50471501) else (q == 51051840)) else (if q < 52054973 then (q == 51938155) else (q == 52054973))) else (if q < 54021964 then (if q < 53678734 then (q == 52496248) else (q == 53678734)) else (if q < 54580057 then (q == 54021964) else (if q < 55034352 then (q == 54580057) else (q == 55034352))))) else (if q < 58241585 then (if q < 56774931 then (if q < 55762543 then (q == 55592445) else (q == 55762543)) else (if q < 57559436 then (q == 56774931) else (q == 57559436))) else (if q < 60325394 then (if q < 58741922 then (q == 58241585) else (q == 58741922)) else (if q < 61337782 then (q == 60325394) else (if q < 63304773 then (q == 61337782) else (q == 63304773))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 251127338 42322539 hit5) (upCost.drop 0) 5 53571606 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 10) 3 63304773 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 10) 2 44072339 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 9) 3 63304773 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 10) 3 63304773 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 10) 3 63304773 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 9) 2 44563792 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 8) 3 63304773 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 9) 3 63304773 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 9) 3 63304773 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 11) 2 45109128 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 11) 1 25577175 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 10) 2 45109128 18195645 = false := by
  change scan (hit5) (19531953 :: downCost.drop 11) 2 45109128 18195645 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 11) 2 45109128 18195645
    (by decide) (by decide) down5Chunk5 down5Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 10) 1 25876694 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 9) 2 45109128 18195645 = false := by
  change scan (hit5) (19232434 :: downCost.drop 10) 2 45109128 18195645 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 10) 2 45109128 18195645
    (by decide) (by decide) down5Chunk7 down5Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 9) 1 26368147 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 8) 2 45109128 18195645 = false := by
  change scan (hit5) (18740981 :: downCost.drop 9) 2 45109128 18195645 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 9) 2 45109128 18195645
    (by decide) (by decide) down5Chunk9 down5Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 7) 3 63304773 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 8) 3 63304773 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 8) 3 63304773 0
    (by decide) (by decide) down5Chunk4 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 11) 2 45303534 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 11) 1 25771581 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 10) 2 45303534 18001239 = false := by
  change scan (hit5) (19531953 :: downCost.drop 11) 2 45303534 18001239 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 11) 2 45303534 18001239
    (by decide) (by decide) down5Chunk13 down5Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 10) 1 26071100 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 9) 2 45303534 18001239 = false := by
  change scan (hit5) (19232434 :: downCost.drop 10) 2 45303534 18001239 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 10) 2 45303534 18001239
    (by decide) (by decide) down5Chunk15 down5Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 9) 1 26562553 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 8) 2 45303534 18001239 = false := by
  change scan (hit5) (18740981 :: downCost.drop 9) 2 45303534 18001239 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 9) 2 45303534 18001239
    (by decide) (by decide) down5Chunk17 down5Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 8) 1 27107889 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 7) 2 45303534 18001239 = false := by
  change scan (hit5) (18195645 :: downCost.drop 8) 2 45303534 18001239 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 8) 2 45303534 18001239
    (by decide) (by decide) down5Chunk19 down5Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 6) 3 63304773 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 7) 3 63304773 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 7) 3 63304773 0
    (by decide) (by decide) down5Chunk12 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 11) 2 46376785 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 11) 1 26844832 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 10) 2 46376785 16927988 = false := by
  change scan (hit5) (19531953 :: downCost.drop 11) 2 46376785 16927988 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 11) 2 46376785 16927988
    (by decide) (by decide) down5Chunk23 down5Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 10) 1 27144351 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 9) 2 46376785 16927988 = false := by
  change scan (hit5) (19232434 :: downCost.drop 10) 2 46376785 16927988 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 10) 2 46376785 16927988
    (by decide) (by decide) down5Chunk25 down5Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 9) 1 27635804 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 8) 2 46376785 16927988 = false := by
  change scan (hit5) (18740981 :: downCost.drop 9) 2 46376785 16927988 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 9) 2 46376785 16927988
    (by decide) (by decide) down5Chunk27 down5Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 8) 1 28181140 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 7) 2 46376785 16927988 = false := by
  change scan (hit5) (18195645 :: downCost.drop 8) 2 46376785 16927988 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 8) 2 46376785 16927988
    (by decide) (by decide) down5Chunk29 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 7) 1 28375546 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 6) 2 46376785 16927988 = false := by
  change scan (hit5) (18001239 :: downCost.drop 7) 2 46376785 16927988 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 7) 2 46376785 16927988
    (by decide) (by decide) down5Chunk31 down5Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 5) 3 63304773 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 6) 3 63304773 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 6) 3 63304773 0
    (by decide) (by decide) down5Chunk22 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 11) 2 46612721 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 11) 1 27080768 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 10) 2 46612721 16692052 = false := by
  change scan (hit5) (19531953 :: downCost.drop 11) 2 46612721 16692052 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 11) 2 46612721 16692052
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 10) 1 27380287 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 9) 2 46612721 16692052 = false := by
  change scan (hit5) (19232434 :: downCost.drop 10) 2 46612721 16692052 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 10) 2 46612721 16692052
    (by decide) (by decide) down5Chunk37 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 9) 1 27871740 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 8) 2 46612721 16692052 = false := by
  change scan (hit5) (18740981 :: downCost.drop 9) 2 46612721 16692052 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 9) 2 46612721 16692052
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 8) 1 28417076 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 7) 2 46612721 16692052 = false := by
  change scan (hit5) (18195645 :: downCost.drop 8) 2 46612721 16692052 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 8) 2 46612721 16692052
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 7) 1 28611482 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 6) 2 46612721 16692052 = false := by
  change scan (hit5) (18001239 :: downCost.drop 7) 2 46612721 16692052 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 7) 2 46612721 16692052
    (by decide) (by decide) down5Chunk43 down5Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 6) 1 29684733 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 5) 2 46612721 16692052 = false := by
  change scan (hit5) (16927988 :: downCost.drop 6) 2 46612721 16692052 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 6) 2 46612721 16692052
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 4) 3 63304773 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 5) 3 63304773 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 5) 3 63304773 0
    (by decide) (by decide) down5Chunk34 down5Chunk47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 11) 2 47107098 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 11) 1 27575145 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 10) 2 47107098 16197675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 11) 2 47107098 16197675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 11) 2 47107098 16197675
    (by decide) (by decide) down5Chunk49 down5Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 10) 1 27874664 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 9) 2 47107098 16197675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 10) 2 47107098 16197675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 10) 2 47107098 16197675
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 9) 1 28366117 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 8) 2 47107098 16197675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 9) 2 47107098 16197675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 9) 2 47107098 16197675
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 8) 1 28911453 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 7) 2 47107098 16197675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 8) 2 47107098 16197675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 8) 2 47107098 16197675
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 7) 1 29105859 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 6) 2 47107098 16197675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 7) 2 47107098 16197675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 7) 2 47107098 16197675
    (by decide) (by decide) down5Chunk57 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 6) 1 30179110 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 5) 2 47107098 16197675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 6) 2 47107098 16197675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 6) 2 47107098 16197675
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 5) 1 30415046 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 4) 2 47107098 16197675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 5) 2 47107098 16197675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 5) 2 47107098 16197675
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 3) 3 63304773 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 4) 3 63304773 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 4) 3 63304773 0
    (by decide) (by decide) down5Chunk48 down5Chunk63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 11) 2 47365851 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 11) 1 27833898 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 10) 2 47365851 15938922 = false := by
  change scan (hit5) (19531953 :: downCost.drop 11) 2 47365851 15938922 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 11) 2 47365851 15938922
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 10) 1 28133417 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 9) 2 47365851 15938922 = false := by
  change scan (hit5) (19232434 :: downCost.drop 10) 2 47365851 15938922 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 10) 2 47365851 15938922
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 9) 1 28624870 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 8) 2 47365851 15938922 = false := by
  change scan (hit5) (18740981 :: downCost.drop 9) 2 47365851 15938922 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 9) 2 47365851 15938922
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 8) 1 29170206 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 7) 2 47365851 15938922 = false := by
  change scan (hit5) (18195645 :: downCost.drop 8) 2 47365851 15938922 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 8) 2 47365851 15938922
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 7) 1 29364612 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 6) 2 47365851 15938922 = false := by
  change scan (hit5) (18001239 :: downCost.drop 7) 2 47365851 15938922 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 7) 2 47365851 15938922
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 6) 1 30437863 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 5) 2 47365851 15938922 = false := by
  change scan (hit5) (16927988 :: downCost.drop 6) 2 47365851 15938922 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 6) 2 47365851 15938922
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 5) 1 30673799 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 4) 2 47365851 15938922 = false := by
  change scan (hit5) (16692052 :: downCost.drop 5) 2 47365851 15938922 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 5) 2 47365851 15938922
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 4) 1 31168176 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 3) 2 47365851 15938922 = false := by
  change scan (hit5) (16197675 :: downCost.drop 4) 2 47365851 15938922 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 4) 2 47365851 15938922
    (by decide) (by decide) down5Chunk79 down5Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 2) 3 63304773 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 3) 3 63304773 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 3) 3 63304773 0
    (by decide) (by decide) down5Chunk64 down5Chunk81

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 11) 2 49090352 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 11) 1 29558399 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 10) 2 49090352 14214421 = false := by
  change scan (hit5) (19531953 :: downCost.drop 11) 2 49090352 14214421 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 11) 2 49090352 14214421
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 10) 1 29857918 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 9) 2 49090352 14214421 = false := by
  change scan (hit5) (19232434 :: downCost.drop 10) 2 49090352 14214421 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 10) 2 49090352 14214421
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 9) 1 30349371 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 8) 2 49090352 14214421 = false := by
  change scan (hit5) (18740981 :: downCost.drop 9) 2 49090352 14214421 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 9) 2 49090352 14214421
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 8) 1 30894707 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 7) 2 49090352 14214421 = false := by
  change scan (hit5) (18195645 :: downCost.drop 8) 2 49090352 14214421 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 8) 2 49090352 14214421
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 7) 1 31089113 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 6) 2 49090352 14214421 = false := by
  change scan (hit5) (18001239 :: downCost.drop 7) 2 49090352 14214421 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 7) 2 49090352 14214421
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 6) 1 32162364 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 5) 2 49090352 14214421 = false := by
  change scan (hit5) (16927988 :: downCost.drop 6) 2 49090352 14214421 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 6) 2 49090352 14214421
    (by decide) (by decide) down5Chunk93 down5Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 5) 1 32398300 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 4) 2 49090352 14214421 = false := by
  change scan (hit5) (16692052 :: downCost.drop 5) 2 49090352 14214421 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 5) 2 49090352 14214421
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 4) 1 32892677 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 3) 2 49090352 14214421 = false := by
  change scan (hit5) (16197675 :: downCost.drop 4) 2 49090352 14214421 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 4) 2 49090352 14214421
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 3) 1 33151430 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 2) 2 49090352 14214421 = false := by
  change scan (hit5) (15938922 :: downCost.drop 3) 2 49090352 14214421 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 3) 2 49090352 14214421
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 1) 3 63304773 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 2) 3 63304773 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 2) 3 63304773 0
    (by decide) (by decide) down5Chunk82 down5Chunk101

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 11) 2 51135577 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 11) 1 31603624 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 10) 2 51135577 12169196 = false := by
  change scan (hit5) (19531953 :: downCost.drop 11) 2 51135577 12169196 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 11) 2 51135577 12169196
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 10) 1 31903143 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 9) 2 51135577 12169196 = false := by
  change scan (hit5) (19232434 :: downCost.drop 10) 2 51135577 12169196 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 10) 2 51135577 12169196
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 9) 1 32394596 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 8) 2 51135577 12169196 = false := by
  change scan (hit5) (18740981 :: downCost.drop 9) 2 51135577 12169196 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 9) 2 51135577 12169196
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 8) 1 32939932 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 7) 2 51135577 12169196 = false := by
  change scan (hit5) (18195645 :: downCost.drop 8) 2 51135577 12169196 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 8) 2 51135577 12169196
    (by decide) (by decide) down5Chunk109 down5Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 7) 1 33134338 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 6) 2 51135577 12169196 = false := by
  change scan (hit5) (18001239 :: downCost.drop 7) 2 51135577 12169196 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 7) 2 51135577 12169196
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 6) 1 34207589 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 5) 2 51135577 12169196 = false := by
  change scan (hit5) (16927988 :: downCost.drop 6) 2 51135577 12169196 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 6) 2 51135577 12169196
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 5) 1 34443525 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 4) 2 51135577 12169196 = false := by
  change scan (hit5) (16692052 :: downCost.drop 5) 2 51135577 12169196 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 5) 2 51135577 12169196
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 4) 1 34937902 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 3) 2 51135577 12169196 = false := by
  change scan (hit5) (16197675 :: downCost.drop 4) 2 51135577 12169196 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 4) 2 51135577 12169196
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 3) 1 35196655 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 2) 2 51135577 12169196 = false := by
  change scan (hit5) (15938922 :: downCost.drop 3) 2 51135577 12169196 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 3) 2 51135577 12169196
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 2) 1 36921156 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 1) 2 51135577 12169196 = false := by
  change scan (hit5) (14214421 :: downCost.drop 2) 2 51135577 12169196 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 2) 2 51135577 12169196
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 63304773 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 1) 3 63304773 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 1) 3 63304773 0
    (by decide) (by decide) down5Chunk102 down5Chunk123

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 251127338 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 251127338 95894145 3 5 42322539 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([12169196,14214421,15938922] : List ℕ).toFinset downCost.toFinset 3 15938922 42322539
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := SparseExchangePoints.answer
