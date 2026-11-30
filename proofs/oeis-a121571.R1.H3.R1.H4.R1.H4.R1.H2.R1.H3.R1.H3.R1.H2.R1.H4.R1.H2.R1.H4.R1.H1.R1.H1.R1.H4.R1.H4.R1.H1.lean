import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 249254322+97767161 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 41888769 then (if q < 37414963 then (if q < 35967046 then (if q < 35235464 then (if q < 34799935 then (if q < 34629912 then (if q < 34611392 then (q == 34602780) else (q == 34611392)) else (if q < 34630129 then (q == 34629912) else (if q < 34632739 then (q == 34630129) else (q == 34632739)))) else (if q < 35065366 then (if q < 34800513 then (q == 34799935) else (if q < 35062756 then (q == 34800513) else (q == 35062756))) else (if q < 35130466 then (q == 35065366) else (if q < 35183119 then (q == 35130466) else (q == 35183119))))) else (if q < 35476637 then (if q < 35380274 then (if q < 35358927 then (q == 35235464) else (q == 35358927)) else (if q < 35395897 then (q == 35380274) else (if q < 35447972 then (q == 35395897) else (q == 35447972)))) else (if q < 35812398 then (if q < 35615168 then (q == 35476637) else (if q < 35701258 then (q == 35615168) else (q == 35701258))) else (if q < 35812901 then (q == 35812398) else (if q < 35815803 then (q == 35812901) else (q == 35815803)))))) else (if q < 36713938 then (if q < 36195507 then (if q < 36034730 then (if q < 35982999 then (q == 35967046) else (q == 35982999)) else (if q < 36078046 then (q == 36034730) else (if q < 36143432 then (q == 36078046) else (q == 36143432)))) else (if q < 36383407 then (if q < 36245242 then (q == 36195507) else (if q < 36247852 then (q == 36245242) else (q == 36247852))) else (if q < 36399673 then (q == 36383407) else (if q < 36578383 then (q == 36399673) else (q == 36578383))))) else (if q < 36995387 then (if q < 36825581 then (if q < 36716548 then (q == 36713938) else (q == 36716548)) else (if q < 36828191 then (q == 36825581) else (if q < 36883744 then (q == 36828191) else (q == 36883744)))) else (if q < 37149175 then (if q < 37081822 then (q == 36995387) else (if q < 37146565 then (q == 37081822) else (q == 37146565))) else (if q < 37217216 then (q == 37149175) else (if q < 37325918 then (q == 37217216) else (q == 37325918))))))) else (if q < 39693317 then (if q < 38331661 then (if q < 37831324 then (if q < 37492252 then (if q < 37464083 then (q == 37414963) else (q == 37464083)) else (if q < 37582159 then (q == 37492252) else (if q < 37726326 then (q == 37582159) else (q == 37726326)))) else (if q < 38161855 then (if q < 37896710 then (q == 37831324) else (if q < 38158953 then (q == 37896710) else (q == 38158953))) else (if q < 38162498 then (q == 38161855) else (if q < 38329051 then (q == 38162498) else (q == 38329051))))) else (if q < 38912000 then (if q < 38578859 then (if q < 38350398 then (q == 38331661) else (q == 38350398)) else (if q < 38908491 then (q == 38578859) else (if q < 38909390 then (q == 38908491) else (q == 38909390)))) else (if q < 39174243 then (if q < 39079196 then (q == 38912000) else (if q < 39165631 then (q == 39079196) else (q == 39165631))) else (if q < 39341439 then (q == 39174243) else (if q < 39362786 then (q == 39341439) else (q == 39362786)))))) else (if q < 40810703 then (if q < 40125944 then (if q < 39920879 then (if q < 39798315 then (q == 39693317) else (q == 39798315)) else (if q < 39921778 then (q == 39920879) else (if q < 40090977 then (q == 39921778) else (q == 40090977)))) else (if q < 40375249 then (if q < 40178019 then (q == 40125944) else (if q < 40356408 then (q == 40178019) else (q == 40356408))) else (if q < 40545850 then (q == 40375249) else (if q < 40808093 then (q == 40545850) else (q == 40808093))))) else (if q < 41368796 then (if q < 41103943 then (if q < 41103365 then (q == 40810703) else (q == 41103365)) else (if q < 41141234 then (q == 41103943) else (if q < 41308430 then (q == 41141234) else (q == 41308430)))) else (if q < 41558238 then (if q < 41446595 then (q == 41368796) else (if q < 41538894 then (q == 41446595) else (q == 41538894))) else (if q < 41780067 then (q == 41558238) else (if q < 41887870 then (q == 41780067) else (q == 41887870)))))))) else (if q < 47611860 then (if q < 44653828 then (if q < 43298817 then (if q < 42551282 then (if q < 42116331 then (if q < 42004688 then (q == 41888769) else (q == 42004688)) else (if q < 42145010 then (q == 42116331) else (if q < 42286429 then (q == 42145010) else (q == 42286429)))) else (if q < 42894512 then (if q < 42703103 then (q == 42551282) else (if q < 42891902 then (q == 42703103) else (q == 42891902))) else (if q < 43070356 then (q == 42894512) else (if q < 43187174 then (q == 43070356) else (q == 43187174))))) else (if q < 43904290 then (if q < 43452605 then (if q < 43335787 then (q == 43298817) else (q == 43335787)) else (if q < 43642047 then (q == 43452605) else (if q < 43885589 then (q == 43642047) else (q == 43885589)))) else (if q < 44200140 then (if q < 43971679 then (q == 43904290) else (if q < 44083322 then (q == 43971679) else (q == 44083322))) else (if q < 44518273 then (q == 44200140) else (if q < 44635091 then (q == 44518273) else (q == 44635091)))))) else (if q < 46166553 then (if q < 45382626 then (if q < 45086455 then (if q < 44984067 then (q == 44653828) else (q == 44984067)) else (if q < 45154165 then (q == 45086455) else (if q < 45265808 then (q == 45154165) else (q == 45265808)))) else (if q < 45871281 then (if q < 45419596 then (q == 45382626) else (if q < 45666216 then (q == 45419596) else (q == 45666216))) else (if q < 46098843 then (q == 45871281) else (if q < 46101745 then (q == 46098843) else (q == 46101745))))) else (if q < 46602082 then (if q < 46268941 then (if q < 46167131 then (q == 46166553) else (q == 46167131)) else (if q < 46429374 then (q == 46268941) else (if q < 46431984 then (q == 46429374) else (q == 46431984)))) else (if q < 47179519 then (if q < 46849280 then (q == 46602082) else (if q < 47114133 then (q == 46849280) else (q == 47114133))) else (if q < 47281329 then (q == 47179519) else (if q < 47349617 then (q == 47281329) else (q == 47349617))))))) else (if q < 51844180 then (if q < 49248320 then (if q < 48065834 then (if q < 47633207 then (if q < 47614470 then (q == 47611860) else (q == 47614470)) else (if q < 47750025 then (q == 47633207) else (if q < 47861668 then (q == 47750025) else (q == 47861668)))) else (if q < 48448440 then (if q < 48182652 then (q == 48065834) else (if q < 48362005 then (q == 48182652) else (q == 48362005))) else (if q < 49081124 then (q == 48448440) else (if q < 49197942 then (q == 49081124) else (q == 49197942))))) else (if q < 50149643 then (if q < 49717016 then (if q < 49365138 then (q == 49248320) else (q == 49365138)) else (if q < 49828659 then (q == 49717016) else (if q < 49945477 then (q == 49828659) else (q == 49945477)))) else (if q < 51162031 then (if q < 50729404 then (q == 50149643) else (if q < 50831792 then (q == 50729404) else (q == 50831792))) else (if q < 51164933 then (q == 51162031) else (if q < 51332129 then (q == 51164933) else (q == 51332129)))))) else (if q < 56453073 then (if q < 52924856 then (if q < 52174711 then (if q < 51912468 then (q == 51844180) else (q == 51912468)) else (if q < 52177321 then (q == 52174711) else (if q < 52344517 then (q == 52177321) else (q == 52344517)))) else (if q < 54369264 then (if q < 53811171 then (q == 52924856) else (if q < 53927989 then (q == 53811171) else (q == 53927989))) else (if q < 55551750 then (q == 54369264) else (if q < 55894980 then (q == 55551750) else (q == 55894980))))) else (if q < 59432452 then (if q < 57465461 then (if q < 56907368 then (q == 56453073) else (q == 56907368)) else (if q < 57635559 then (q == 57465461) else (if q < 58647947 then (q == 57635559) else (q == 58647947)))) else (if q < 62198410 then (if q < 60114601 then (q == 59432452) else (if q < 60614938 then (q == 60114601) else (q == 60614938))) else (if q < 63210798 then (q == 62198410) else (if q < 65177789 then (q == 63210798) else (q == 65177789)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 249254322 34593632 hit5) (upCost.drop 0) 5 63173529 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 15) 3 65177789 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 15) 2 44870727 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 14) 3 65177789 0 = false := by
  change scan (hit5) (20307062 :: downCost.drop 15) 3 65177789 0 = false
  exact scan_reassemble (hit5) 20307062 (downCost.drop 15) 3 65177789 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 14) 2 45236092 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 13) 3 65177789 0 = false := by
  change scan (hit5) (19941697 :: downCost.drop 14) 3 65177789 0 = false
  exact scan_reassemble (hit5) 19941697 (downCost.drop 14) 3 65177789 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 13) 2 45645836 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 12) 3 65177789 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 3 65177789 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 3 65177789 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 13) 2 45945355 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 13) 1 26413402 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 12) 2 45945355 19232434 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 45945355 19232434 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 45945355 19232434
    (by decide) (by decide) down5Chunk7 down5Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 11) 3 65177789 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 3 65177789 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 3 65177789 0
    (by decide) (by decide) down5Chunk6 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 13) 2 46436808 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 13) 1 26904855 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 12) 2 46436808 18740981 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 46436808 18740981 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 46436808 18740981
    (by decide) (by decide) down5Chunk11 down5Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 12) 1 27204374 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 11) 2 46436808 18740981 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 46436808 18740981 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 46436808 18740981
    (by decide) (by decide) down5Chunk13 down5Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 10) 3 65177789 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 3 65177789 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 3 65177789 0
    (by decide) (by decide) down5Chunk10 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 13) 2 46982144 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 13) 1 27450191 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 12) 2 46982144 18195645 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 46982144 18195645 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 46982144 18195645
    (by decide) (by decide) down5Chunk17 down5Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 12) 1 27749710 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 11) 2 46982144 18195645 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 46982144 18195645 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 46982144 18195645
    (by decide) (by decide) down5Chunk19 down5Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 11) 1 28241163 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 10) 2 46982144 18195645 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 46982144 18195645 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 46982144 18195645
    (by decide) (by decide) down5Chunk21 down5Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 9) 3 65177789 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 3 65177789 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 3 65177789 0
    (by decide) (by decide) down5Chunk16 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 13) 2 47176550 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 13) 1 27644597 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 12) 2 47176550 18001239 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 47176550 18001239 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 47176550 18001239
    (by decide) (by decide) down5Chunk25 down5Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 12) 1 27944116 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 11) 2 47176550 18001239 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 47176550 18001239 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 47176550 18001239
    (by decide) (by decide) down5Chunk27 down5Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 11) 1 28435569 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 10) 2 47176550 18001239 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 47176550 18001239 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 47176550 18001239
    (by decide) (by decide) down5Chunk29 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 10) 1 28980905 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 9) 2 47176550 18001239 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 47176550 18001239 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 47176550 18001239
    (by decide) (by decide) down5Chunk31 down5Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 8) 3 65177789 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 3 65177789 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 3 65177789 0
    (by decide) (by decide) down5Chunk24 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 13) 2 48249801 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 13) 1 28717848 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 12) 2 48249801 16927988 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 48249801 16927988 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 48249801 16927988
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 12) 1 29017367 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 11) 2 48249801 16927988 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 48249801 16927988 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 48249801 16927988
    (by decide) (by decide) down5Chunk37 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 11) 1 29508820 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 10) 2 48249801 16927988 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 48249801 16927988 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 48249801 16927988
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 10) 1 30054156 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 9) 2 48249801 16927988 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 48249801 16927988 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 48249801 16927988
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 9) 1 30248562 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 8) 2 48249801 16927988 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 48249801 16927988 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 48249801 16927988
    (by decide) (by decide) down5Chunk43 down5Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 7) 3 65177789 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 3 65177789 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 3 65177789 0
    (by decide) (by decide) down5Chunk34 down5Chunk45

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 13) 2 48485737 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 13) 1 28953784 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 12) 2 48485737 16692052 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 48485737 16692052 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 48485737 16692052
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 12) 1 29253303 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 11) 2 48485737 16692052 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 48485737 16692052 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 48485737 16692052
    (by decide) (by decide) down5Chunk49 down5Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 11) 1 29744756 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 10) 2 48485737 16692052 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 48485737 16692052 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 48485737 16692052
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 10) 1 30290092 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 9) 2 48485737 16692052 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 48485737 16692052 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 48485737 16692052
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 9) 1 30484498 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 8) 2 48485737 16692052 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 48485737 16692052 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 48485737 16692052
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 8) 1 31557749 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 7) 2 48485737 16692052 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 48485737 16692052 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 48485737 16692052
    (by decide) (by decide) down5Chunk57 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 6) 3 65177789 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 3 65177789 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 3 65177789 0
    (by decide) (by decide) down5Chunk46 down5Chunk59

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 13) 2 48980114 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 13) 1 29448161 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 12) 2 48980114 16197675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 48980114 16197675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 48980114 16197675
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 12) 1 29747680 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 11) 2 48980114 16197675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 48980114 16197675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 48980114 16197675
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 11) 1 30239133 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 10) 2 48980114 16197675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 48980114 16197675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 48980114 16197675
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 10) 1 30784469 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 9) 2 48980114 16197675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 48980114 16197675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 48980114 16197675
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 9) 1 30978875 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 8) 2 48980114 16197675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 48980114 16197675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 48980114 16197675
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 8) 1 32052126 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 7) 2 48980114 16197675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 48980114 16197675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 48980114 16197675
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 7) 1 32288062 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 6) 2 48980114 16197675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 48980114 16197675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 48980114 16197675
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 5) 3 65177789 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 3 65177789 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 3 65177789 0
    (by decide) (by decide) down5Chunk60 down5Chunk75

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 13) 2 49238867 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 13) 1 29706914 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 12) 2 49238867 15938922 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 49238867 15938922 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 49238867 15938922
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 12) 1 30006433 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 11) 2 49238867 15938922 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 49238867 15938922 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 49238867 15938922
    (by decide) (by decide) down5Chunk79 down5Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 11) 1 30497886 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 10) 2 49238867 15938922 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 49238867 15938922 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 49238867 15938922
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 10) 1 31043222 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 9) 2 49238867 15938922 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 49238867 15938922 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 49238867 15938922
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 9) 1 31237628 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 8) 2 49238867 15938922 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 49238867 15938922 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 49238867 15938922
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 8) 1 32310879 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 7) 2 49238867 15938922 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 49238867 15938922 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 49238867 15938922
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 7) 1 32546815 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 6) 2 49238867 15938922 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 49238867 15938922 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 49238867 15938922
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 6) 1 33041192 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 5) 2 49238867 15938922 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 49238867 15938922 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 49238867 15938922
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 4) 3 65177789 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 3 65177789 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 3 65177789 0
    (by decide) (by decide) down5Chunk76 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 13) 2 50963368 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 13) 1 31431415 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 12) 2 50963368 14214421 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 50963368 14214421 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 50963368 14214421
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 12) 1 31730934 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 11) 2 50963368 14214421 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 50963368 14214421 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 50963368 14214421
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 11) 1 32222387 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 10) 2 50963368 14214421 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 50963368 14214421 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 50963368 14214421
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 10) 1 32767723 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 9) 2 50963368 14214421 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 50963368 14214421 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 50963368 14214421
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 9) 1 32962129 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 8) 2 50963368 14214421 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 50963368 14214421 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 50963368 14214421
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 8) 1 34035380 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 7) 2 50963368 14214421 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 50963368 14214421 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 50963368 14214421
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 7) 1 34271316 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 6) 2 50963368 14214421 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 50963368 14214421 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 50963368 14214421
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 6) 1 34765693 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 5) 2 50963368 14214421 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 50963368 14214421 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 50963368 14214421
    (by decide) (by decide) down5Chunk109 down5Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 5) 1 35024446 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 4) 2 50963368 14214421 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 2 50963368 14214421 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 2 50963368 14214421
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 3) 3 65177789 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 4) 3 65177789 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 4) 3 65177789 0
    (by decide) (by decide) down5Chunk94 down5Chunk113

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 13) 2 53008593 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 13) 1 33476640 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 12) 2 53008593 12169196 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 53008593 12169196 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 53008593 12169196
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 12) 1 33776159 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 11) 2 53008593 12169196 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 53008593 12169196 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 53008593 12169196
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 11) 1 34267612 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 10) 2 53008593 12169196 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 53008593 12169196 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 53008593 12169196
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 10) 1 34812948 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 9) 2 53008593 12169196 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 53008593 12169196 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 53008593 12169196
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 9) 1 35007354 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 8) 2 53008593 12169196 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 53008593 12169196 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 53008593 12169196
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 8) 1 36080605 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 7) 2 53008593 12169196 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 53008593 12169196 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 53008593 12169196
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 7) 1 36316541 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 6) 2 53008593 12169196 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 53008593 12169196 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 53008593 12169196
    (by decide) (by decide) down5Chunk127 down5Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 6) 1 36810918 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 5) 2 53008593 12169196 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 53008593 12169196 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 53008593 12169196
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 5) 1 37069671 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 4) 2 53008593 12169196 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 2 53008593 12169196 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 2 53008593 12169196
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 4) 1 38794172 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 3) 2 53008593 12169196 = false := by
  change scan (hit5) (14214421 :: downCost.drop 4) 2 53008593 12169196 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 4) 2 53008593 12169196
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 2) 3 65177789 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 3) 3 65177789 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 3) 3 65177789 0
    (by decide) (by decide) down5Chunk114 down5Chunk135

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 13) 2 53768028 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 13) 1 34236075 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 12) 2 53768028 11409761 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 53768028 11409761 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 53768028 11409761
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 12) 1 34535594 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 11) 2 53768028 11409761 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 53768028 11409761 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 53768028 11409761
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 11) 1 35027047 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 10) 2 53768028 11409761 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 53768028 11409761 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 53768028 11409761
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 10) 1 35572383 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 9) 2 53768028 11409761 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 53768028 11409761 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 53768028 11409761
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 9) 1 35766789 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 8) 2 53768028 11409761 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 53768028 11409761 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 53768028 11409761
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 8) 1 36840040 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 7) 2 53768028 11409761 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 53768028 11409761 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 53768028 11409761
    (by decide) (by decide) down5Chunk147 down5Chunk148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 7) 1 37075976 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 6) 2 53768028 11409761 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 53768028 11409761 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 53768028 11409761
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 6) 1 37570353 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 5) 2 53768028 11409761 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 53768028 11409761 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 53768028 11409761
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 5) 1 37829106 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 4) 2 53768028 11409761 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 2 53768028 11409761 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 2 53768028 11409761
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 4) 1 39553607 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 3) 2 53768028 11409761 = false := by
  change scan (hit5) (14214421 :: downCost.drop 4) 2 53768028 11409761 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 4) 2 53768028 11409761
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 3) 1 41598832 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 2) 2 53768028 11409761 = false := by
  change scan (hit5) (12169196 :: downCost.drop 3) 2 53768028 11409761 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 3) 2 53768028 11409761
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 1) 3 65177789 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 2) 3 65177789 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 2) 3 65177789 0
    (by decide) (by decide) down5Chunk136 down5Chunk159

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 13) 2 54163114 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 13) 1 34631161 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 12) 2 54163114 11014675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 54163114 11014675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 54163114 11014675
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 12) 1 34930680 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 11) 2 54163114 11014675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 54163114 11014675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 54163114 11014675
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 11) 1 35422133 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 10) 2 54163114 11014675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 54163114 11014675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 54163114 11014675
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 10) 1 35967469 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 9) 2 54163114 11014675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 54163114 11014675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 54163114 11014675
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 9) 1 36161875 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 8) 2 54163114 11014675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 54163114 11014675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 54163114 11014675
    (by decide) (by decide) down5Chunk169 down5Chunk170

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 8) 1 37235126 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 7) 2 54163114 11014675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 54163114 11014675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 54163114 11014675
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 7) 1 37471062 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 6) 2 54163114 11014675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 54163114 11014675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 54163114 11014675
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 6) 1 37965439 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 5) 2 54163114 11014675 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 54163114 11014675 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 54163114 11014675
    (by decide) (by decide) down5Chunk175 down5Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 5) 1 38224192 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 4) 2 54163114 11014675 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 2 54163114 11014675 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 2 54163114 11014675
    (by decide) (by decide) down5Chunk177 down5Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 4) 1 39948693 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 3) 2 54163114 11014675 = false := by
  change scan (hit5) (14214421 :: downCost.drop 4) 2 54163114 11014675 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 4) 2 54163114 11014675
    (by decide) (by decide) down5Chunk179 down5Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan (hit5) (downCost.drop 3) 1 41993918 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan (hit5) (downCost.drop 2) 2 54163114 11014675 = false := by
  change scan (hit5) (12169196 :: downCost.drop 3) 2 54163114 11014675 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 3) 2 54163114 11014675
    (by decide) (by decide) down5Chunk181 down5Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan (hit5) (downCost.drop 2) 1 42753353 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan (hit5) (downCost.drop 1) 2 54163114 11014675 = false := by
  change scan (hit5) (11409761 :: downCost.drop 2) 2 54163114 11014675 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 2) 2 54163114 11014675
    (by decide) (by decide) down5Chunk183 down5Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 65177789 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 1) 3 65177789 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 1) 3 65177789 0
    (by decide) (by decide) down5Chunk160 down5Chunk185

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 249254322 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 249254322 97767161 3 5 34593632 32589372 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := SparseExchangePoints.answer
