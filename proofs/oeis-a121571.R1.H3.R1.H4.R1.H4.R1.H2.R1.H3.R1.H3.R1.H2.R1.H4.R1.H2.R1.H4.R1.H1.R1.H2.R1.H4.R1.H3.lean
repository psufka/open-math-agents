import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 249910431+97111052 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 42046994 then (if q < 37506389 then (if q < 35922274 then (if q < 35310937 then (if q < 34959059 then (if q < 34739788 then (if q < 34724165 then (q == 34702818) else (q == 34724165)) else (if q < 34791863 then (q == 34739788) else (if q < 34820528 then (q == 34791863) else (q == 34820528)))) else (if q < 35156289 then (if q < 35045149 then (q == 34959059) else (q == 35045149)) else (if q < 35156792 then (q == 35156289) else (if q < 35159694 then (q == 35156792) else (q == 35159694))))) else (if q < 35539398 then (if q < 35378621 then (if q < 35326890 then (q == 35310937) else (q == 35326890)) else (if q < 35421937 then (q == 35378621) else (if q < 35487323 then (q == 35421937) else (q == 35487323)))) else (if q < 35591743 then (if q < 35589133 then (q == 35539398) else (q == 35589133)) else (if q < 35727298 then (q == 35591743) else (if q < 35743564 then (q == 35727298) else (q == 35743564)))))) else (if q < 36561107 then (if q < 36227635 then (if q < 36060439 then (if q < 36057829 then (q == 35922274) else (q == 36057829)) else (if q < 36169472 then (q == 36060439) else (if q < 36172082 then (q == 36169472) else (q == 36172082)))) else (if q < 36425713 then (if q < 36339278 then (q == 36227635) else (q == 36339278)) else (if q < 36490456 then (q == 36425713) else (if q < 36493066 then (q == 36490456) else (q == 36493066))))) else (if q < 36926050 then (if q < 36758854 then (if q < 36669809 then (q == 36561107) else (q == 36669809)) else (if q < 36807974 then (q == 36758854) else (if q < 36836143 then (q == 36807974) else (q == 36836143)))) else (if q < 37240601 then (if q < 37070217 then (q == 36926050) else (if q < 37175215 then (q == 37070217) else (q == 37175215))) else (if q < 37502844 then (q == 37240601) else (if q < 37505746 then (q == 37502844) else (q == 37505746))))))) else (if q < 39700299 then (if q < 38518134 then (if q < 38252382 then (if q < 37675552 then (if q < 37672942 then (q == 37506389) else (q == 37672942)) else (if q < 37694289 then (q == 37675552) else (if q < 37922750 then (q == 37694289) else (q == 37922750)))) else (if q < 38255891 then (if q < 38253281 then (q == 38252382) else (q == 38253281)) else (if q < 38423087 then (q == 38255891) else (if q < 38509522 then (q == 38423087) else (q == 38509522))))) else (if q < 39264770 then (if q < 38706677 then (if q < 38685330 then (q == 38518134) else (q == 38685330)) else (if q < 39037208 then (q == 38706677) else (if q < 39142206 then (q == 39037208) else (q == 39142206)))) else (if q < 39434868 then (if q < 39265669 then (q == 39264770) else (q == 39265669)) else (if q < 39469835 then (q == 39434868) else (if q < 39521910 then (q == 39469835) else (q == 39521910)))))) else (if q < 40790486 then (if q < 40447256 then (if q < 39889741 then (if q < 39719140 then (q == 39700299) else (q == 39719140)) else (if q < 40151984 then (q == 39889741) else (if q < 40154594 then (q == 40151984) else (q == 40154594)))) else (if q < 40485125 then (if q < 40447834 then (q == 40447256) else (q == 40447834)) else (if q < 40652321 then (q == 40485125) else (if q < 40712687 then (q == 40652321) else (q == 40712687))))) else (if q < 41232660 then (if q < 40902129 then (if q < 40882785 then (q == 40790486) else (q == 40882785)) else (if q < 41123958 then (q == 40902129) else (if q < 41231761 then (q == 41123958) else (q == 41231761)))) else (if q < 41488901 then (if q < 41348579 then (q == 41232660) else (if q < 41460222 then (q == 41348579) else (q == 41460222))) else (if q < 41630320 then (q == 41488901) else (if q < 41895173 then (q == 41630320) else (q == 41895173)))))))) else (if q < 47093916 then (if q < 44609699 then (if q < 43248181 then (if q < 42642708 then (if q < 42238403 then (if q < 42235793 then (q == 42046994) else (q == 42235793)) else (if q < 42414247 then (q == 42238403) else (if q < 42531065 then (q == 42414247) else (q == 42531065)))) else (if q < 42796496 then (if q < 42679678 then (q == 42642708) else (q == 42679678)) else (if q < 42985938 then (q == 42796496) else (if q < 43229480 then (q == 42985938) else (q == 43229480))))) else (if q < 43978982 then (if q < 43427213 then (if q < 43315570 then (q == 43248181) else (q == 43315570)) else (if q < 43544031 then (q == 43427213) else (if q < 43862164 then (q == 43544031) else (q == 43862164)))) else (if q < 44327958 then (if q < 43997719 then (q == 43978982) else (q == 43997719)) else (if q < 44430346 then (q == 44327958) else (if q < 44498056 then (q == 44430346) else (q == 44498056)))))) else (if q < 45773265 then (if q < 45442734 then (if q < 44763487 then (if q < 44726517 then (q == 44609699) else (q == 44726517)) else (if q < 45010107 then (q == 44763487) else (if q < 45215172 then (q == 45010107) else (q == 45215172)))) else (if q < 45510444 then (if q < 45445636 then (q == 45442734) else (q == 45445636)) else (if q < 45511022 then (q == 45510444) else (if q < 45612832 then (q == 45511022) else (q == 45612832))))) else (if q < 46523410 then (if q < 45945973 then (if q < 45775875 then (q == 45773265) else (q == 45775875)) else (if q < 46193171 then (q == 45945973) else (if q < 46458024 then (q == 46193171) else (q == 46458024)))) else (if q < 46955751 then (if q < 46625220 then (q == 46523410) else (if q < 46693508 then (q == 46625220) else (q == 46693508))) else (if q < 46958361 then (q == 46955751) else (if q < 46977098 then (q == 46958361) else (q == 46977098))))))) else (if q < 51256359 then (if q < 49060907 then (if q < 47792331 then (if q < 47409725 then (if q < 47205559 then (q == 47093916) else (q == 47205559)) else (if q < 47526543 then (q == 47409725) else (if q < 47705896 then (q == 47526543) else (q == 47705896)))) else (if q < 48541833 then (if q < 48425015 then (q == 47792331) else (q == 48425015)) else (if q < 48592211 then (q == 48541833) else (if q < 48709029 then (q == 48592211) else (q == 48709029))))) else (if q < 50175683 then (if q < 49289368 then (if q < 49172550 then (q == 49060907) else (q == 49172550)) else (if q < 49493534 then (q == 49289368) else (if q < 50073295 then (q == 49493534) else (q == 50073295)))) else (if q < 50508824 then (if q < 50505922 then (q == 50175683) else (q == 50505922)) else (if q < 50676020 then (q == 50508824) else (if q < 51188071 then (q == 50676020) else (q == 51188071)))))) else (if q < 55796964 then (if q < 53155062 then (if q < 51521212 then (if q < 51518602 then (q == 51256359) else (q == 51518602)) else (if q < 51688408 then (q == 51521212) else (if q < 52268747 then (q == 51688408) else (q == 52268747)))) else (if q < 53713155 then (if q < 53271880 then (q == 53155062) else (q == 53271880)) else (if q < 54895641 then (q == 53713155) else (if q < 55238871 then (q == 54895641) else (q == 55238871))))) else (if q < 58776343 then (if q < 56809352 then (if q < 56251259 then (q == 55796964) else (q == 56251259)) else (if q < 56979450 then (q == 56809352) else (if q < 57991838 then (q == 56979450) else (q == 57991838)))) else (if q < 61542301 then (if q < 59458492 then (q == 58776343) else (if q < 59958829 then (q == 59458492) else (q == 59958829))) else (if q < 62554689 then (q == 61542301) else (if q < 64521680 then (q == 62554689) else (q == 64521680)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 249910431 34593632 hit5) (upCost.drop 0) 5 62517420 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 14) 3 64521680 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 14) 2 44579983 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 13) 3 64521680 0 = false := by
  change scan (hit5) (19941697 :: downCost.drop 14) 3 64521680 0 = false
  exact scan_reassemble (hit5) 19941697 (downCost.drop 14) 3 64521680 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 13) 2 44989727 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 12) 3 64521680 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 3 64521680 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 3 64521680 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 13) 2 45289246 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 13) 1 25757293 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 12) 2 45289246 19232434 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 45289246 19232434 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 45289246 19232434
    (by decide) (by decide) down5Chunk5 down5Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 11) 3 64521680 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 3 64521680 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 3 64521680 0
    (by decide) (by decide) down5Chunk4 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 13) 2 45780699 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 13) 1 26248746 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 12) 2 45780699 18740981 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 45780699 18740981 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 45780699 18740981
    (by decide) (by decide) down5Chunk9 down5Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 12) 1 26548265 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 11) 2 45780699 18740981 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 45780699 18740981 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 45780699 18740981
    (by decide) (by decide) down5Chunk11 down5Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 10) 3 64521680 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 3 64521680 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 3 64521680 0
    (by decide) (by decide) down5Chunk8 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 13) 2 46326035 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 13) 1 26794082 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 12) 2 46326035 18195645 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 46326035 18195645 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 46326035 18195645
    (by decide) (by decide) down5Chunk15 down5Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 12) 1 27093601 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 11) 2 46326035 18195645 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 46326035 18195645 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 46326035 18195645
    (by decide) (by decide) down5Chunk17 down5Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 11) 1 27585054 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 10) 2 46326035 18195645 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 46326035 18195645 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 46326035 18195645
    (by decide) (by decide) down5Chunk19 down5Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 9) 3 64521680 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 3 64521680 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 3 64521680 0
    (by decide) (by decide) down5Chunk14 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 13) 2 46520441 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 13) 1 26988488 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 12) 2 46520441 18001239 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 46520441 18001239 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 46520441 18001239
    (by decide) (by decide) down5Chunk23 down5Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 12) 1 27288007 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 11) 2 46520441 18001239 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 46520441 18001239 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 46520441 18001239
    (by decide) (by decide) down5Chunk25 down5Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 11) 1 27779460 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 10) 2 46520441 18001239 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 46520441 18001239 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 46520441 18001239
    (by decide) (by decide) down5Chunk27 down5Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 10) 1 28324796 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 9) 2 46520441 18001239 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 46520441 18001239 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 46520441 18001239
    (by decide) (by decide) down5Chunk29 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 8) 3 64521680 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 3 64521680 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 3 64521680 0
    (by decide) (by decide) down5Chunk22 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 13) 2 47593692 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 13) 1 28061739 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 12) 2 47593692 16927988 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 47593692 16927988 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 47593692 16927988
    (by decide) (by decide) down5Chunk33 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 12) 1 28361258 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 11) 2 47593692 16927988 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 47593692 16927988 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 47593692 16927988
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 11) 1 28852711 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 10) 2 47593692 16927988 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 47593692 16927988 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 47593692 16927988
    (by decide) (by decide) down5Chunk37 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 10) 1 29398047 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 9) 2 47593692 16927988 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 47593692 16927988 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 47593692 16927988
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 9) 1 29592453 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 8) 2 47593692 16927988 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 47593692 16927988 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 47593692 16927988
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 7) 3 64521680 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 3 64521680 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 3 64521680 0
    (by decide) (by decide) down5Chunk32 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 13) 2 47829628 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 13) 1 28297675 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 12) 2 47829628 16692052 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 47829628 16692052 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 47829628 16692052
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 12) 1 28597194 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 11) 2 47829628 16692052 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 47829628 16692052 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 47829628 16692052
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 11) 1 29088647 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 10) 2 47829628 16692052 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 47829628 16692052 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 47829628 16692052
    (by decide) (by decide) down5Chunk49 down5Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 10) 1 29633983 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 9) 2 47829628 16692052 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 47829628 16692052 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 47829628 16692052
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 9) 1 29828389 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 8) 2 47829628 16692052 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 47829628 16692052 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 47829628 16692052
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 8) 1 30901640 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 7) 2 47829628 16692052 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 47829628 16692052 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 47829628 16692052
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 6) 3 64521680 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 3 64521680 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 3 64521680 0
    (by decide) (by decide) down5Chunk44 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 13) 2 48324005 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 13) 1 28792052 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 12) 2 48324005 16197675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 48324005 16197675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 48324005 16197675
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 12) 1 29091571 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 11) 2 48324005 16197675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 48324005 16197675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 48324005 16197675
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 11) 1 29583024 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 10) 2 48324005 16197675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 48324005 16197675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 48324005 16197675
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 10) 1 30128360 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 9) 2 48324005 16197675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 48324005 16197675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 48324005 16197675
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 9) 1 30322766 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 8) 2 48324005 16197675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 48324005 16197675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 48324005 16197675
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 8) 1 31396017 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 7) 2 48324005 16197675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 48324005 16197675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 48324005 16197675
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 7) 1 31631953 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 6) 2 48324005 16197675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 48324005 16197675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 48324005 16197675
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 5) 3 64521680 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 3 64521680 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 3 64521680 0
    (by decide) (by decide) down5Chunk58 down5Chunk73

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 13) 2 48582758 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 13) 1 29050805 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 12) 2 48582758 15938922 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 48582758 15938922 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 48582758 15938922
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 12) 1 29350324 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 11) 2 48582758 15938922 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 48582758 15938922 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 48582758 15938922
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 11) 1 29841777 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 10) 2 48582758 15938922 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 48582758 15938922 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 48582758 15938922
    (by decide) (by decide) down5Chunk79 down5Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 10) 1 30387113 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 9) 2 48582758 15938922 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 48582758 15938922 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 48582758 15938922
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 9) 1 30581519 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 8) 2 48582758 15938922 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 48582758 15938922 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 48582758 15938922
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 8) 1 31654770 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 7) 2 48582758 15938922 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 48582758 15938922 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 48582758 15938922
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 7) 1 31890706 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 6) 2 48582758 15938922 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 48582758 15938922 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 48582758 15938922
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 6) 1 32385083 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 5) 2 48582758 15938922 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 48582758 15938922 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 48582758 15938922
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 4) 3 64521680 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 3 64521680 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 3 64521680 0
    (by decide) (by decide) down5Chunk74 down5Chunk91

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 13) 2 50307259 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 13) 1 30775306 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 12) 2 50307259 14214421 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 50307259 14214421 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 50307259 14214421
    (by decide) (by decide) down5Chunk93 down5Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 12) 1 31074825 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 11) 2 50307259 14214421 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 50307259 14214421 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 50307259 14214421
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 11) 1 31566278 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 10) 2 50307259 14214421 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 50307259 14214421 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 50307259 14214421
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 10) 1 32111614 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 9) 2 50307259 14214421 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 50307259 14214421 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 50307259 14214421
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 9) 1 32306020 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 8) 2 50307259 14214421 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 50307259 14214421 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 50307259 14214421
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 8) 1 33379271 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 7) 2 50307259 14214421 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 50307259 14214421 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 50307259 14214421
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 7) 1 33615207 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 6) 2 50307259 14214421 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 50307259 14214421 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 50307259 14214421
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 6) 1 34109584 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 5) 2 50307259 14214421 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 50307259 14214421 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 50307259 14214421
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 5) 1 34368337 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 4) 2 50307259 14214421 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 2 50307259 14214421 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 2 50307259 14214421
    (by decide) (by decide) down5Chunk109 down5Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 3) 3 64521680 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 4) 3 64521680 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 4) 3 64521680 0
    (by decide) (by decide) down5Chunk92 down5Chunk111

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 13) 2 52352484 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 13) 1 32820531 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 12) 2 52352484 12169196 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 52352484 12169196 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 52352484 12169196
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 12) 1 33120050 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 11) 2 52352484 12169196 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 52352484 12169196 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 52352484 12169196
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 11) 1 33611503 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 10) 2 52352484 12169196 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 52352484 12169196 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 52352484 12169196
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 10) 1 34156839 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 9) 2 52352484 12169196 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 52352484 12169196 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 52352484 12169196
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 9) 1 34351245 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 8) 2 52352484 12169196 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 52352484 12169196 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 52352484 12169196
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 8) 1 35424496 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 7) 2 52352484 12169196 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 52352484 12169196 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 52352484 12169196
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 7) 1 35660432 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 6) 2 52352484 12169196 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 52352484 12169196 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 52352484 12169196
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 6) 1 36154809 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 5) 2 52352484 12169196 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 52352484 12169196 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 52352484 12169196
    (by decide) (by decide) down5Chunk127 down5Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 5) 1 36413562 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 4) 2 52352484 12169196 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 2 52352484 12169196 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 2 52352484 12169196
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 4) 1 38138063 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 3) 2 52352484 12169196 = false := by
  change scan (hit5) (14214421 :: downCost.drop 4) 2 52352484 12169196 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 4) 2 52352484 12169196
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 2) 3 64521680 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 3) 3 64521680 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 3) 3 64521680 0
    (by decide) (by decide) down5Chunk112 down5Chunk133

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 13) 2 53111919 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 13) 1 33579966 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 12) 2 53111919 11409761 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 53111919 11409761 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 53111919 11409761
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 12) 1 33879485 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 11) 2 53111919 11409761 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 53111919 11409761 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 53111919 11409761
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 11) 1 34370938 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 10) 2 53111919 11409761 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 53111919 11409761 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 53111919 11409761
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 10) 1 34916274 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 9) 2 53111919 11409761 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 53111919 11409761 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 53111919 11409761
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 9) 1 35110680 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 8) 2 53111919 11409761 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 53111919 11409761 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 53111919 11409761
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 8) 1 36183931 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 7) 2 53111919 11409761 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 53111919 11409761 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 53111919 11409761
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 7) 1 36419867 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 6) 2 53111919 11409761 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 53111919 11409761 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 53111919 11409761
    (by decide) (by decide) down5Chunk147 down5Chunk148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 6) 1 36914244 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 5) 2 53111919 11409761 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 53111919 11409761 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 53111919 11409761
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 5) 1 37172997 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 4) 2 53111919 11409761 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 2 53111919 11409761 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 2 53111919 11409761
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 4) 1 38897498 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 3) 2 53111919 11409761 = false := by
  change scan (hit5) (14214421 :: downCost.drop 4) 2 53111919 11409761 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 4) 2 53111919 11409761
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 3) 1 40942723 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 2) 2 53111919 11409761 = false := by
  change scan (hit5) (12169196 :: downCost.drop 3) 2 53111919 11409761 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 3) 2 53111919 11409761
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 1) 3 64521680 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 2) 3 64521680 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 2) 3 64521680 0
    (by decide) (by decide) down5Chunk134 down5Chunk157

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 13) 2 53507005 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 13) 1 33975052 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 12) 2 53507005 11014675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 53507005 11014675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 53507005 11014675
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 12) 1 34274571 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 11) 2 53507005 11014675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 53507005 11014675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 53507005 11014675
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 11) 1 34766024 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 10) 2 53507005 11014675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 53507005 11014675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 53507005 11014675
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 10) 1 35311360 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 9) 2 53507005 11014675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 53507005 11014675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 53507005 11014675
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 9) 1 35505766 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 8) 2 53507005 11014675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 53507005 11014675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 53507005 11014675
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 8) 1 36579017 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 7) 2 53507005 11014675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 53507005 11014675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 53507005 11014675
    (by decide) (by decide) down5Chunk169 down5Chunk170

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 7) 1 36814953 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 6) 2 53507005 11014675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 53507005 11014675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 53507005 11014675
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 6) 1 37309330 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 5) 2 53507005 11014675 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 53507005 11014675 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 53507005 11014675
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 5) 1 37568083 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 4) 2 53507005 11014675 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 2 53507005 11014675 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 2 53507005 11014675
    (by decide) (by decide) down5Chunk175 down5Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 4) 1 39292584 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 3) 2 53507005 11014675 = false := by
  change scan (hit5) (14214421 :: downCost.drop 4) 2 53507005 11014675 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 4) 2 53507005 11014675
    (by decide) (by decide) down5Chunk177 down5Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 3) 1 41337809 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 2) 2 53507005 11014675 = false := by
  change scan (hit5) (12169196 :: downCost.drop 3) 2 53507005 11014675 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 3) 2 53507005 11014675
    (by decide) (by decide) down5Chunk179 down5Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan (hit5) (downCost.drop 2) 1 42097244 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan (hit5) (downCost.drop 1) 2 53507005 11014675 = false := by
  change scan (hit5) (11409761 :: downCost.drop 2) 2 53507005 11014675 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 2) 2 53507005 11014675
    (by decide) (by decide) down5Chunk181 down5Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 64521680 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 1) 3 64521680 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 1) 3 64521680 0
    (by decide) (by decide) down5Chunk158 down5Chunk183

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 249910431 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 249910431 97111052 3 5 34593632 32589372 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1.H3 := SparseExchangePoints.answer
