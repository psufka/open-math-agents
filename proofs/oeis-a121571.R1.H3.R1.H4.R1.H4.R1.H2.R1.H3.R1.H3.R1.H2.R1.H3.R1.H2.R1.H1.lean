import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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



private def downCost : List ℕ := [0,656109,2538458,4296292,5935227,8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private def hit1 (q : ℕ) : Bool := (if q < 51344950 then (if q < 29591607 then (if q < 16176829 then (if q < 6773591 then (if q < 3453627 then (if q < 2507928 then (if q < 2398494 then (q == 2331270) else (q == 2398494)) else (if q < 2538738 then (q == 2507928) else (if q < 2801195 then (q == 2538738) else (q == 2801195)))) else (if q < 5422125 then (if q < 5268660 then (q == 3453627) else (q == 5268660)) else (if q < 6633347 then (q == 5422125) else (if q < 6742781 then (q == 6633347) else (q == 6742781))))) else (if q < 11547593 then (if q < 9503513 then (if q < 7036048 then (q == 6773591) else (q == 7036048)) else (if q < 9656978 then (q == 9503513) else (if q < 10425236 then (q == 9656978) else (q == 10425236)))) else (if q < 14836747 then (if q < 14727313 then (q == 11547593) else (q == 14727313)) else (if q < 14867557 then (q == 14836747) else (if q < 15130014 then (q == 14867557) else (q == 15130014)))))) else (if q < 23349072 then (if q < 20478906 then (if q < 17597479 then (if q < 17299186 then (q == 16176829) else (q == 17299186)) else (if q < 17750944 then (q == 17597479) else (if q < 19864020 then (q == 17750944) else (q == 19864020)))) else (if q < 20619150 then (if q < 20588340 then (q == 20478906) else (q == 20588340)) else (if q < 20881607 then (q == 20619150) else (if q < 20986377 then (q == 20881607) else (q == 20986377))))) else (if q < 24568798 then (if q < 24166097 then (if q < 23502537 then (q == 23349072) else (q == 23502537)) else (if q < 24275531 then (q == 24166097) else (if q < 24306341 then (q == 24275531) else (q == 24306341)))) else (if q < 27036263 then (if q < 25180096 then (q == 24568798) else (if q < 26302453 then (q == 25180096) else (q == 26302453))) else (if q < 27189728 then (q == 27036263) else (if q < 29482173 then (q == 27189728) else (q == 29482173))))))) else (if q < 43796366 then (if q < 34950507 then (if q < 32352339 then (if q < 29884874 then (if q < 29622417 then (q == 29591607) else (q == 29622417)) else (if q < 30245729 then (q == 29884874) else (if q < 31368086 then (q == 30245729) else (q == 31368086)))) else (if q < 34547806 then (if q < 32505804 then (q == 32352339) else (q == 32505804)) else (if q < 34657240 then (q == 34547806) else (if q < 34688050 then (q == 34657240) else (q == 34688050))))) else (if q < 40926200 then (if q < 37417972 then (if q < 36624123 then (q == 34950507) else (q == 36624123)) else (if q < 37571437 then (q == 37417972) else (if q < 37746480 then (q == 37571437) else (q == 37746480)))) else (if q < 41136245 then (if q < 41035634 then (q == 40926200) else (if q < 41066444 then (q == 41035634) else (q == 41066444))) else (if q < 41328901 then (q == 41136245) else (if q < 42258602 then (q == 41328901) else (q == 42258602)))))) else (if q < 48308488 then (if q < 45438322 then (if q < 44019242 then (if q < 43949831 then (q == 43796366) else (q == 43949831)) else (if q < 45141599 then (q == 44019242) else (if q < 45424060 then (q == 45141599) else (q == 45424060)))) else (if q < 45578566 then (if q < 45547756 then (q == 45438322) else (q == 45547756)) else (if q < 45841023 then (q == 45578566) else (if q < 46546417 then (q == 45841023) else (q == 46546417))))) else (if q < 48724020 then (if q < 48430753 then (if q < 48321319 then (q == 48308488) else (q == 48321319)) else (if q < 48461563 then (q == 48430753) else (if q < 48461953 then (q == 48461563) else (q == 48461953)))) else (if q < 49866381 then (if q < 49726137 then (q == 48724020) else (if q < 49835571 then (q == 49726137) else (q == 49835571))) else (if q < 50128838 then (q == 49866381) else (if q < 51191485 then (q == 50128838) else (q == 51191485)))))))) else (if q < 73014646 then (if q < 64880951 then (if q < 56941061 then (if q < 55818704 then (if q < 52596303 then (if q < 52092433 then (q == 51344950) else (q == 52092433)) else (if q < 52749768 then (q == 52596303) else (if q < 53214790 then (q == 52749768) else (q == 53214790)))) else (if q < 56503944 then (if q < 56394510 then (q == 55818704) else (q == 56394510)) else (if q < 56534754 then (q == 56503944) else (if q < 56797211 then (q == 56534754) else (q == 56797211))))) else (if q < 60261025 then (if q < 59418141 then (if q < 59264676 then (q == 56941061) else (q == 59264676)) else (if q < 60120781 then (q == 59418141) else (if q < 60230215 then (q == 60120781) else (q == 60230215)))) else (if q < 62990947 then (if q < 60523482 then (q == 60261025) else (q == 60523482)) else (if q < 63144412 then (q == 62990947) else (if q < 63758594 then (q == 63144412) else (q == 63758594)))))) else (if q < 69944139 then (if q < 68060671 then (if q < 66854791 then (if q < 65842403 then (q == 64880951) else (q == 65842403)) else (if q < 66964760 then (q == 66854791) else (if q < 67977148 then (q == 66964760) else (q == 67977148)))) else (if q < 68200915 then (if q < 68170105 then (q == 68060671) else (q == 68170105)) else (if q < 68463372 then (q == 68200915) else (if q < 68821782 then (q == 68463372) else (q == 68821782))))) else (if q < 70930837 then (if q < 70253914 then (if q < 70144480 then (q == 69944139) else (q == 70144480)) else (if q < 70284724 then (q == 70253914) else (if q < 70547181 then (q == 70284724) else (q == 70547181)))) else (if q < 71266302 then (if q < 71084302 then (q == 70930837) else (if q < 71156868 then (q == 71084302) else (q == 71156868))) else (if q < 71297112 then (q == 71266302) else (if q < 71559569 then (q == 71297112) else (q == 71559569))))))) else (if q < 82297455 then (if q < 76147490 then (if q < 73526560 then (if q < 73168111 then (if q < 73123859 then (q == 73014646) else (q == 73123859)) else (if q < 73233293 then (q == 73168111) else (if q < 73264103 then (q == 73233293) else (q == 73264103)))) else (if q < 74180499 then (if q < 74027034 then (q == 73526560) else (q == 74027034)) else (if q < 75125212 then (q == 74180499) else (if q < 75994025 then (q == 75125212) else (q == 75994025))))) else (if q < 79567533 then (if q < 79107724 then (if q < 76247569 then (q == 76147490) else (q == 76247569)) else (if q < 79427289 then (q == 79107724) else (if q < 79536723 then (q == 79427289) else (q == 79536723)))) else (if q < 80230081 then (if q < 79829990 then (q == 79567533) else (if q < 79855259 then (q == 79829990) else (q == 79855259))) else (if q < 80977616 then (q == 80230081) else (if q < 81303176 then (q == 80977616) else (q == 81303176)))))) else (if q < 84560037 then (if q < 83550045 then (if q < 82450920 then (if q < 82425533 then (q == 82297455) else (q == 82425533)) else (if q < 83409801 then (q == 82450920) else (if q < 83519235 then (q == 83409801) else (q == 83519235)))) else (if q < 84157336 then (if q < 83812502 then (q == 83550045) else (q == 83812502)) else (if q < 84266770 then (q == 84157336) else (if q < 84297580 then (q == 84266770) else (q == 84297580))))) else (if q < 86279967 then (if q < 85714687 then (if q < 85605253 then (q == 84560037) else (q == 85605253)) else (if q < 85745497 then (q == 85714687) else (if q < 86007954 then (q == 85745497) else (q == 86007954)))) else (if q < 87180967 then (if q < 86433432 then (q == 86279967) else (if q < 87027502 then (q == 86433432) else (q == 87027502))) else (if q < 88475419 then (q == 87180967) else (if q < 88628884 then (q == 88475419) else (q == 88628884)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up1 : scan (rejectedDemand queries 239061468 0 hit1) (upCost.drop 0) 1 90686213 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down1 : scan (hit1) (downCost.drop 0) 1 88628884 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row1 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=1) (cy : y.card=1) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239061468 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239061468 90686213 1 1 0 2057329 downCost upCost queries hit1 downOrder upOrder qBound
  · exact floor ([0] : List ℕ).toFinset downCost.toFinset 1 0 0
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2057329] : List ℕ).toFinset upCost.toFinset 1 2057329 2057329
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up1
  · simpa only [List.drop_zero] using down1
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def hit2 (q : ℕ) : Bool := (if q < 31815605 then (if q < 15707006 then (if q < 7599649 then (if q < 3900626 then (if q < 2380566 then (if q < 1572106 then (if q < 1169344 then (if q < 1015879 then (if q < 876995 then (if q < 793472 then (q == 743866) else (q == 793472)) else (if q < 986429 then (q == 876995) else (q == 986429))) else (if q < 1084267 then (if q < 1017239 then (q == 1015879) else (q == 1017239)) else (if q < 1091765 then (q == 1084267) else (q == 1091765)))) else (if q < 1279696 then (if q < 1245230 then (if q < 1237732 then (q == 1169344) else (q == 1237732)) else (if q < 1268220 then (q == 1245230) else (q == 1268220))) else (if q < 1396298 then (if q < 1384466 then (q == 1279696) else (q == 1384466)) else (if q < 1421685 then (q == 1396298) else (q == 1421685))))) else (if q < 1916879 then (if q < 1725181 then (if q < 1638106 then (if q < 1584937 then (q == 1572106) else (q == 1584937)) else (if q < 1694371 then (q == 1638106) else (q == 1694371))) else (if q < 1763414 then (if q < 1725571 then (q == 1725181) else (q == 1725571)) else (if q < 1794982 then (q == 1763414) else (q == 1794982)))) else (if q < 2080616 then (if q < 1987638 then (if q < 1940372 then (q == 1916879) else (q == 1940372)) else (if q < 2049806 then (q == 1987638) else (q == 2049806))) else (if q < 2343073 then (if q < 2189943 then (q == 2080616) else (q == 2189943)) else (if q < 2345918 then (q == 2343073) else (q == 2345918)))))) else (if q < 3211331 then (if q < 2989755 then (if q < 2760463 then (if q < 2520810 then (if q < 2490000 then (q == 2380566) else (q == 2490000)) else (if q < 2703928 then (q == 2520810) else (q == 2703928))) else (if q < 2917339 then (if q < 2783267 then (q == 2760463) else (q == 2783267)) else (if q < 2960804 then (q == 2917339) else (q == 2960804)))) else (if q < 3101048 then (if q < 3070238 then (if q < 3058756 then (q == 2989755) else (q == 3058756)) else (if q < 3099189 then (q == 3070238) else (q == 3099189))) else (if q < 3129999 then (if q < 3128101 then (q == 3101048) else (q == 3128101)) else (if q < 3199800 then (q == 3129999) else (q == 3199800))))) else (if q < 3364796 then (if q < 3279734 then (if q < 3237535 then (if q < 3212221 then (q == 3211331) else (q == 3212221)) else (if q < 3268345 then (q == 3237535) else (q == 3268345))) else (if q < 3358306 then (if q < 3312300 then (q == 3279734) else (q == 3312300)) else (if q < 3363505 then (q == 3358306) else (q == 3363505)))) else (if q < 3468275 then (if q < 3392456 then (if q < 3389168 then (q == 3364796) else (q == 3389168)) else (if q < 3419978 then (q == 3392456) else (q == 3419978))) else (if q < 3682435 then (if q < 3530802 then (q == 3468275) else (q == 3530802)) else (if q < 3747161 then (q == 3682435) else (if q < 3826285 then (q == 3747161) else (q == 3826285)))))))) else (if q < 6097059 then (if q < 4964003 then (if q < 4564186 then (if q < 4322157 then (if q < 4082626 then (if q < 3973192 then (q == 3900626) else (q == 3973192)) else (if q < 4113436 then (q == 4082626) else (q == 4113436))) else (if q < 4455103 then (if q < 4375893 then (q == 4322157) else (q == 4375893)) else (if q < 4480663 then (q == 4455103) else (q == 4480663)))) else (if q < 4685452 then (if q < 4608568 then (if q < 4576018 then (q == 4564186) else (q == 4576018)) else (if q < 4673620 then (q == 4608568) else (q == 4673620))) else (if q < 4716262 then (if q < 4704430 then (q == 4685452) else (q == 4704430)) else (if q < 4810538 then (q == 4716262) else (q == 4810538))))) else (if q < 5830970 then (if q < 5325297 then (if q < 4978719 then (if q < 4966887 then (q == 4964003) else (q == 4966887)) else (if q < 5250732 then (q == 4978719) else (q == 5250732))) else (if q < 5404197 then (if q < 5356051 then (q == 5325297) else (q == 5356051)) else (if q < 5578185 then (q == 5404197) else (q == 5578185)))) else (if q < 5998267 then (if q < 5940183 then (if q < 5859921 then (q == 5830970) else (q == 5859921)) else (if q < 5984435 then (q == 5940183) else (q == 5984435))) else (if q < 6049617 then (if q < 6013386 then (q == 5998267) else (q == 6013386)) else (if q < 6080427 then (q == 6049617) else (if q < 6082797 then (q == 6080427) else (q == 6082797))))))) else (if q < 6757429 then (if q < 6447654 then (if q < 6206493 then (if q < 6151732 then (if q < 6149900 then (q == 6097059) else (q == 6149900)) else (if q < 6172455 then (q == 6151732) else (q == 6172455))) else (if q < 6303365 then (if q < 6237303 then (q == 6206493) else (q == 6237303)) else (if q < 6342884 then (q == 6303365) else (q == 6342884)))) else (if q < 6601454 then (if q < 6492020 then (if q < 6478408 then (q == 6447654) else (q == 6478408)) else (if q < 6499760 then (q == 6492020) else (q == 6499760))) else (if q < 6647995 then (if q < 6632264 then (q == 6601454) else (q == 6632264)) else (if q < 6700542 then (q == 6647995) else (q == 6700542))))) else (if q < 7115439 then (if q < 6919990 then (if q < 6843358 then (if q < 6788239 then (q == 6757429) else (q == 6788239)) else (if q < 6894721 then (q == 6843358) else (q == 6894721))) else (if q < 7006005 then (if q < 6996823 then (q == 6919990) else (q == 6996823)) else (if q < 7050696 then (q == 7006005) else (q == 7050696)))) else (if q < 7408706 then (if q < 7205154 then (if q < 7146249 then (q == 7115439) else (q == 7146249)) else (if q < 7294812 then (q == 7205154) else (q == 7294812))) else (if q < 7446184 then (if q < 7434352 then (q == 7408706) else (q == 7434352)) else (if q < 7501877 then (q == 7446184) else (if q < 7587817 then (q == 7501877) else (q == 7587817))))))))) else (if q < 12073505 then (if q < 9876171 then (if q < 8967225 then (if q < 7941536 then (if q < 7661994 then (if q < 7642121 then (if q < 7611311 then (q == 7599649) else (q == 7611311)) else (if q < 7660383 then (q == 7642121) else (q == 7660383))) else (if q < 7800627 then (if q < 7769817 then (q == 7661994) else (q == 7769817)) else (if q < 7904578 then (q == 7800627) else (q == 7904578)))) else (if q < 8674382 then (if q < 8063084 then (if q < 8042347 then (q == 7941536) else (q == 8042347)) else (if q < 8367907 then (q == 8063084) else (q == 8367907))) else (if q < 8810349 then (if q < 8784351 then (q == 8674382) else (q == 8784351)) else (if q < 8963814 then (q == 8810349) else (q == 8963814))))) else (if q < 9627374 then (if q < 9362186 then (if q < 9082322 then (if q < 9063893 then (q == 8967225) else (q == 9063893)) else (if q < 9120690 then (q == 9082322) else (q == 9120690))) else (if q < 9515651 then (if q < 9490264 then (q == 9362186) else (q == 9490264)) else (if q < 9518161 then (q == 9515651) else (q == 9518161)))) else (if q < 9767562 then (if q < 9671626 then (if q < 9658128 then (q == 9627374) else (q == 9658128)) else (if q < 9736808 then (q == 9671626) else (q == 9736808))) else (if q < 9796739 then (if q < 9767618 then (q == 9767562) else (q == 9767618)) else (if q < 9798372 then (q == 9796739) else (if q < 9868173 then (q == 9798372) else (q == 9868173))))))) else (if q < 10583966 then (if q < 10282963 then (if q < 10029636 then (if q < 9989696 then (if q < 9880262 then (q == 9876171) else (q == 9880262)) else (if q < 10020506 then (q == 9989696) else (q == 10020506))) else (if q < 10060829 then (if q < 10030075 then (q == 10029636) else (q == 10030075)) else (if q < 10204679 then (q == 10060829) else (q == 10204679)))) else (if q < 10494308 then (if q < 10384874 then (if q < 10372043 then (q == 10282963) else (q == 10372043)) else (if q < 10474532 then (q == 10384874) else (q == 10474532))) else (if q < 10525508 then (if q < 10525118 then (q == 10494308) else (q == 10525118)) else (if q < 10530549 then (q == 10525508) else (q == 10530549))))) else (if q < 11222067 then (if q < 10684014 then (if q < 10641373 then (if q < 10614776 then (q == 10583966) else (q == 10614776)) else (if q < 10643818 then (q == 10641373) else (q == 10643818))) else (if q < 10877233 then (if q < 10787575 then (q == 10684014) else (q == 10787575)) else (if q < 10990530 then (q == 10877233) else (q == 10990530)))) else (if q < 11628727 then (if q < 11362311 then (if q < 11331501 then (q == 11222067) else (q == 11331501)) else (if q < 11624768 then (q == 11362311) else (q == 11624768))) else (if q < 11766175 then (if q < 11763730 then (q == 11628727) else (q == 11763730)) else (if q < 11924048 then (q == 11766175) else (if q < 11964071 then (q == 11924048) else (q == 11964071)))))))) else (if q < 13594444 then (if q < 12751170 then (if q < 12646314 then (if q < 12366772 then (if q < 12243613 then (if q < 12104315 then (q == 12073505) else (q == 12104315)) else (if q < 12353047 then (q == 12243613) else (q == 12353047))) else (if q < 12497540 then (if q < 12383857 then (q == 12366772) else (q == 12383857)) else (if q < 12528294 then (q == 12497540) else (q == 12528294)))) else (if q < 12681759 then (if q < 12669984 then (if q < 12651005 then (q == 12646314) else (q == 12651005)) else (if q < 12671583 then (q == 12669984) else (q == 12671583))) else (if q < 12750428 then (if q < 12727627 then (q == 12681759) else (q == 12727627)) else (if q < 12751084 then (q == 12750428) else (q == 12751084))))) else (if q < 13116703 then (if q < 12976459 then (if q < 12810228 then (if q < 12779418 then (q == 12751170) else (q == 12779418)) else (if q < 12903893 then (q == 12810228) else (q == 12903893))) else (if q < 13072685 then (if q < 13046405 then (q == 12976459) else (q == 13046405)) else (if q < 13085893 then (q == 13072685) else (q == 13085893)))) else (if q < 13384399 then (if q < 13344698 then (if q < 13255040 then (q == 13116703) else (q == 13255040)) else (if q < 13379160 then (q == 13344698) else (q == 13379160))) else (if q < 13493833 then (if q < 13408505 then (q == 13384399) else (q == 13408505)) else (if q < 13498163 then (q == 13493833) else (if q < 13524643 then (q == 13498163) else (q == 13524643))))))) else (if q < 14862372 then (if q < 14155988 then (if q < 13849984 then (if q < 13787100 then (if q < 13740015 then (q == 13594444) else (q == 13740015)) else (if q < 13793940 then (q == 13787100) else (q == 13793940))) else (if q < 14092233 then (if q < 13873527 then (q == 13849984) else (q == 13873527)) else (if q < 14119500 then (q == 14092233) else (q == 14119500)))) else (if q < 14310494 then (if q < 14245698 then (if q < 14170250 then (q == 14155988) else (q == 14170250)) else (if q < 14279684 then (q == 14245698) else (q == 14279684))) else (if q < 14716801 then (if q < 14572951 then (q == 14310494) else (q == 14572951)) else (if q < 14834237 then (q == 14716801) else (q == 14834237))))) else (if q < 15113779 then (if q < 15052884 then (if q < 14945895 then (if q < 14943450 then (q == 14862372) else (q == 14943450)) else (if q < 14987702 then (q == 14945895) else (q == 14987702))) else (if q < 15083694 then (if q < 15055329 then (q == 15052884) else (q == 15055329)) else (if q < 15086139 then (q == 15083694) else (q == 15086139)))) else (if q < 15346151 then (if q < 15267244 then (if q < 15241857 then (q == 15113779) else (q == 15241857)) else (if q < 15278345 then (q == 15267244) else (q == 15278345))) else (if q < 15540150 then (if q < 15348596 then (q == 15346151) else (q == 15348596)) else (if q < 15611239 then (q == 15540150) else (if q < 15693615 then (q == 15611239) else (q == 15693615)))))))))) else (if q < 23531017 then (if q < 19843826 then (if q < 17481131 then (if q < 16829363 then (if q < 16333505 then (if q < 16040238 then (if q < 15930804 then (if q < 15846625 then (q == 15707006) else (q == 15846625)) else (if q < 16000090 then (q == 15930804) else (q == 16000090))) else (if q < 16226125 then (if q < 16071048 then (q == 16040238) else (q == 16071048)) else (if q < 16254565 then (q == 16226125) else (q == 16254565)))) else (if q < 16408030 then (if q < 16358774 then (if q < 16335559 then (q == 16333505) else (q == 16335559)) else (if q < 16366369 then (q == 16358774) else (q == 16366369))) else (if q < 16628826 then (if q < 16477441 then (q == 16408030) else (q == 16477441)) else (if q < 16733596 then (q == 16628826) else (q == 16733596))))) else (if q < 17113904 then (if q < 17029704 then (if q < 16973660 then (if q < 16944803 then (q == 16829363) else (q == 16944803)) else (if q < 17022212 then (q == 16973660) else (q == 17022212))) else (if q < 17053247 then (if q < 17040416 then (q == 17029704) else (q == 17040416)) else (if q < 17083094 then (q == 17053247) else (q == 17083094)))) else (if q < 17193491 then (if q < 17162681 then (if q < 17139138 then (q == 17113904) else (q == 17139138)) else (if q < 17169948 then (q == 17162681) else (q == 17169948))) else (if q < 17376361 then (if q < 17193881 then (q == 17193491) else (q == 17193881)) else (if q < 17432405 then (q == 17376361) else (if q < 17455948 then (q == 17432405) else (q == 17455948))))))) else (if q < 18299222 then (if q < 17969526 then (if q < 17816061 then (if q < 17806691 then (if q < 17599798 then (q == 17481131) else (q == 17599798)) else (if q < 17813616 then (q == 17806691) else (q == 17813616))) else (if q < 17896521 then (if q < 17882259 then (q == 17816061) else (q == 17882259)) else (if q < 17967081 then (q == 17896521) else (q == 17967081)))) else (if q < 18067160 then (if q < 18036765 then (if q < 18005955 then (q == 17969526) else (q == 18005955)) else (if q < 18042092 then (q == 18036765) else (q == 18042092))) else (if q < 18151526 then (if q < 18144569 then (q == 18067160) else (q == 18144569)) else (if q < 18182336 then (q == 18151526) else (q == 18182336))))) else (if q < 18800970 then (if q < 18531011 then (if q < 18444793 then (if q < 18421577 then (q == 18299222) else (q == 18421577)) else (if q < 18458065 then (q == 18444793) else (q == 18458065))) else (if q < 18567499 then (if q < 18561821 then (q == 18531011) else (q == 18561821)) else (if q < 18598309 then (q == 18567499) else (q == 18598309)))) else (if q < 18954435 then (if q < 18860766 then (if q < 18824278 then (q == 18800970) else (q == 18824278)) else (if q < 18929048 then (q == 18860766) else (q == 18929048))) else (if q < 19096291 then (if q < 19004616 then (q == 18954435) else (q == 19004616)) else (if q < 19106021 then (q == 19096291) else (if q < 19249756 then (q == 19106021) else (q == 19249756)))))))) else (if q < 21328231 then (if q < 20660851 then (if q < 20053560 then (if q < 19997291 then (if q < 19913316 then (if q < 19899870 then (q == 19843826) else (q == 19899870)) else (if q < 19923413 then (q == 19913316) else (q == 19923413))) else (if q < 20022750 then (if q < 20009083 then (q == 19997291) else (q == 20009083)) else (if q < 20053335 then (q == 20022750) else (q == 20053335)))) else (if q < 20149327 then (if q < 20118409 then (if q < 20076878 then (q == 20053560) else (q == 20076878)) else (if q < 20118517 then (q == 20118409) else (q == 20118517))) else (if q < 20316017 then (if q < 20228378 then (q == 20149327) else (q == 20228378)) else (if q < 20411784 then (q == 20316017) else (q == 20411784))))) else (if q < 20920152 then (if q < 20801095 then (if q < 20770285 then (if q < 20766687 then (q == 20660851) else (q == 20766687)) else (if q < 20779518 then (q == 20770285) else (q == 20779518))) else (if q < 20912258 then (if q < 20888952 then (q == 20801095) else (q == 20888952)) else (if q < 20919762 then (q == 20912258) else (q == 20919762)))) else (if q < 21182219 then (if q < 21063552 then (if q < 20927315 then (q == 20920152) else (q == 20927315)) else (if q < 21065723 then (q == 21063552) else (q == 21065723))) else (if q < 21246880 then (if q < 21240766 then (q == 21182219) else (q == 21240766)) else (if q < 21291743 then (q == 21246880) else (if q < 21324289 then (q == 21291743) else (q == 21324289))))))) else (if q < 22218202 then (if q < 21649581 then (if q < 21445208 then (if q < 21387124 then (if q < 21356314 then (q == 21328231) else (q == 21356314)) else (if q < 21433723 then (q == 21387124) else (q == 21433723))) else (if q < 21481696 then (if q < 21464533 then (q == 21445208) else (q == 21464533)) else (if q < 21534334 then (q == 21481696) else (q == 21534334)))) else (if q < 22049672 then (if q < 21726990 then (if q < 21674850 then (q == 21649581) else (q == 21674850)) else (if q < 22010436 then (q == 21726990) else (q == 22010436))) else (if q < 22108768 then (if q < 22085400 then (q == 22049672) else (q == 22085400)) else (if q < 22184336 then (q == 22108768) else (q == 22184336))))) else (if q < 22797207 then (if q < 22511469 then (if q < 22293770 then (if q < 22249012 then (q == 22218202) else (q == 22249012)) else (if q < 22324580 then (q == 22293770) else (q == 22324580))) else (if q < 22656691 then (if q < 22587037 then (q == 22511469) else (q == 22587037)) else (if q < 22783482 then (q == 22656691) else (q == 22783482)))) else (if q < 23122767 then (if q < 22936947 then (if q < 22879249 then (q == 22797207) else (q == 22879249)) else (if q < 23032714 then (q == 22936947) else (q == 23032714))) else (if q < 23207757 then (if q < 23132793 then (q == 23122767) else (q == 23132793)) else (if q < 23408098 then (q == 23207757) else (if q < 23517532 then (q == 23408098) else (q == 23517532))))))))) else (if q < 27905958 then (if q < 25945845 then (if q < 24560730 then (if q < 24194455 then (if q < 23684482 then (if q < 23618143 then (if q < 23548342 then (q == 23531017) else (q == 23548342)) else (if q < 23649684 then (q == 23618143) else (q == 23649684))) else (if q < 23810799 then (if q < 23803149 then (q == 23684482) else (q == 23803149)) else (if q < 24117046 then (q == 23810799) else (q == 24117046)))) else (if q < 24417331 then (if q < 24270511 then (if q < 24245124 then (q == 24194455) else (q == 24245124)) else (if q < 24347920 then (q == 24270511) else (q == 24347920))) else (if q < 24529920 then (if q < 24420486 then (q == 24417331) else (q == 24420486)) else (if q < 24550632 then (q == 24529920) else (q == 24550632))))) else (if q < 25229392 then (if q < 24978934 then (if q < 24740500 then (if q < 24630531 then (q == 24560730) else (q == 24630531)) else (if q < 24823187 then (q == 24740500) else (q == 24823187))) else (if q < 25132399 then (if q < 25054502 then (q == 24978934) else (q == 25054502)) else (if q < 25207967 then (q == 25132399) else (q == 25207967)))) else (if q < 25632093 then (if q < 25369636 then (if q < 25338826 then (q == 25229392) else (q == 25338826)) else (if q < 25539688 then (q == 25369636) else (q == 25539688))) else (if q < 25752888 then (if q < 25672989 then (q == 25632093) else (q == 25672989)) else (if q < 25822149 then (q == 25752888) else (if q < 25836411 then (q == 25822149) else (q == 25836411))))))) else (if q < 26527721 then (if q < 26312513 then (if q < 26086361 then (if q < 25976927 then (if q < 25976655 then (q == 25945845) else (q == 25976655)) else (if q < 25992948 then (q == 25976927) else (q == 25992948))) else (if q < 26239112 then (if q < 26117171 then (q == 26086361) else (q == 26117171)) else (if q < 26278264 then (q == 26239112) else (q == 26278264)))) else (if q < 26431729 then (if q < 26387477 then (if q < 26379628 then (q == 26312513) else (q == 26379628)) else (if q < 26421947 then (q == 26387477) else (q == 26421947))) else (if q < 26496911 then (if q < 26452757 then (q == 26431729) else (q == 26452757)) else (if q < 26501140 then (q == 26496911) else (q == 26501140))))) else (if q < 27424844 then (if q < 26790178 then (if q < 26715214 then (if q < 26597522 then (q == 26527721) else (q == 26597522)) else (if q < 26740483 then (q == 26715214) else (q == 26740483))) else (if q < 27115305 then (if q < 26944506 then (q == 26790178) else (q == 26944506)) else (if q < 27290652 then (q == 27115305) else (q == 27290652)))) else (if q < 27565088 then (if q < 27513528 then (if q < 27444117 then (q == 27424844) else (q == 27444117)) else (if q < 27534278 then (q == 27513528) else (q == 27534278))) else (if q < 27719879 then (if q < 27623497 then (q == 27565088) else (q == 27623497)) else (if q < 27827545 then (q == 27719879) else (if q < 27862840 then (q == 27827545) else (q == 27862840)))))))) else (if q < 29480519 then (if q < 28860042 then (if q < 28388830 then (if q < 28099558 then (if q < 28029654 then (if q < 27920220 then (q == 27905958) else (q == 27920220)) else (if q < 28060464 then (q == 28029654) else (q == 28060464))) else (if q < 28253023 then (if q < 28188400 then (q == 28099558) else (q == 28188400)) else (if q < 28322921 then (q == 28253023) else (q == 28322921)))) else (if q < 28828842 then (if q < 28706577 then (if q < 28635885 then (q == 28388830) else (q == 28635885)) else (if q < 28719408 then (q == 28706577) else (q == 28719408))) else (if q < 28852709 then (if q < 28847093 then (q == 28828842) else (q == 28847093)) else (if q < 28859652 then (q == 28852709) else (q == 28859652))))) else (if q < 29072852 then (if q < 28992953 then (if q < 28932608 then (if q < 28918346 then (q == 28860042) else (q == 28918346)) else (if q < 28962143 then (q == 28932608) else (q == 28962143))) else (if q < 29028315 then (if q < 29000558 then (q == 28992953) else (q == 29000558)) else (if q < 29042042 then (q == 29028315) else (q == 29042042)))) else (if q < 29257643 then (if q < 29182679 then (if q < 29122109 then (q == 29072852) else (q == 29122109)) else (if q < 29255410 then (q == 29182679) else (q == 29255410))) else (if q < 29335309 then (if q < 29310757 then (q == 29257643) else (q == 29310757)) else (if q < 29336144 then (q == 29335309) else (if q < 29411108 then (q == 29336144) else (q == 29411108))))))) else (if q < 30885337 then (if q < 30404459 then (if q < 30233660 then (if q < 30040703 then (if q < 29511187 then (q == 29480519) else (q == 29511187)) else (if q < 30124226 then (q == 30040703) else (q == 30124226))) else (if q < 30295010 then (if q < 30264470 then (q == 30233660) else (q == 30264470)) else (if q < 30295025 then (q == 30295010) else (q == 30295025)))) else (if q < 30602876 then (if q < 30448475 then (if q < 30435269 then (q == 30404459) else (q == 30435269)) else (if q < 30526927 then (q == 30448475) else (q == 30526927))) else (if q < 30790386 then (if q < 30697726 then (q == 30602876) else (q == 30697726)) else (if q < 30803217 then (q == 30790386) else (q == 30803217))))) else (if q < 31151994 then (if q < 30943851 then (if q < 30912651 then (if q < 30899599 then (q == 30885337) else (q == 30899599)) else (if q < 30943461 then (q == 30912651) else (q == 30943461))) else (if q < 31039843 then (if q < 31009033 then (q == 30943851) else (q == 31009033)) else (if q < 31042560 then (q == 31039843) else (q == 31042560)))) else (if q < 31445261 then (if q < 31205918 then (if q < 31182804 then (q == 31151994) else (q == 31182804)) else (if q < 31302300 then (q == 31205918) else (q == 31302300))) else (if q < 31722875 then (if q < 31589574 then (q == 31445261) else (q == 31589574)) else (if q < 31743039 then (q == 31722875) else (if q < 31802774 then (q == 31743039) else (q == 31802774))))))))))) else (if q < 50945270 then (if q < 40659114 then (if q < 36244054 then (if q < 33623124 then (if q < 32690907 then (if q < 32317469 then (if q < 31956239 then (if q < 31925039 then (if q < 31876340 then (q == 31815605) else (q == 31876340)) else (if q < 31955849 then (q == 31925039) else (q == 31955849))) else (if q < 32208035 then (if q < 32007694 then (q == 31956239) else (q == 32007694)) else (if q < 32218306 then (q == 32208035) else (q == 32218306)))) else (if q < 32490522 then (if q < 32371342 then (if q < 32348279 then (q == 32317469) else (q == 32348279)) else (if q < 32490477 then (q == 32371342) else (q == 32490477))) else (if q < 32610736 then (if q < 32599911 then (q == 32490522) else (q == 32599911)) else (if q < 32630721 then (q == 32610736) else (q == 32630721))))) else (if q < 33147857 then (if q < 32900952 then (if q < 32831151 then (if q < 32800341 then (q == 32690907) else (q == 32800341)) else (if q < 32893178 then (q == 32831151) else (q == 32893178))) else (if q < 33093608 then (if q < 32994392 then (q == 32900952) else (q == 32994392)) else (if q < 33118877 then (q == 33093608) else (q == 33118877)))) else (if q < 33329857 then (if q < 33220423 then (if q < 33165191 then (q == 33147857) else (q == 33165191)) else (if q < 33318656 then (q == 33220423) else (q == 33318656))) else (if q < 33493699 then (if q < 33360667 then (q == 33329857) else (q == 33360667)) else (if q < 33612879 then (q == 33493699) else (q == 33612879)))))) else (if q < 34839236 then (if q < 33923230 then (if q < 33826848 then (if q < 33769765 then (if q < 33673383 then (q == 33623124) else (q == 33673383)) else (if q < 33782596 then (q == 33769765) else (q == 33782596))) else (if q < 33912726 then (if q < 33892030 then (q == 33826848) else (q == 33892030)) else (if q < 33922840 then (q == 33912726) else (q == 33922840)))) else (if q < 34241234 then (if q < 34066191 then (if q < 34023309 then (q == 33923230) else (q == 34023309)) else (if q < 34185297 then (q == 34066191) else (q == 34185297))) else (if q < 34574331 then (if q < 34566794 then (q == 34241234) else (q == 34566794)) else (if q < 34685771 then (q == 34574331) else (q == 34685771))))) else (if q < 35561073 then (if q < 35296848 then (if q < 35187414 then (if q < 35078201 then (q == 34839236) else (q == 35078201)) else (if q < 35231666 then (q == 35187414) else (q == 35231666))) else (if q < 35360643 then (if q < 35327658 then (q == 35296848) else (q == 35327658)) else (if q < 35514108 then (q == 35360643) else (q == 35514108)))) else (if q < 35696688 then (if q < 35590115 then (if q < 35586719 then (q == 35561073) else (q == 35586719)) else (if q < 35689151 then (q == 35590115) else (q == 35689151))) else (if q < 35783949 then (if q < 35714538 then (q == 35696688) else (q == 35714538)) else (if q < 36090589 then (q == 35783949) else (if q < 36216793 then (q == 36090589) else (q == 36216793)))))))) else (if q < 38868871 then (if q < 37312463 then (if q < 36883464 then (if q < 36782853 then (if q < 36673419 then (if q < 36652762 then (q == 36244054) else (q == 36652762)) else (if q < 36709076 then (q == 36673419) else (q == 36709076))) else (if q < 36806227 then (if q < 36792599 then (q == 36782853) else (q == 36792599)) else (if q < 36813663 then (q == 36806227) else (q == 36813663)))) else (if q < 37076120 then (if q < 36906306 then (if q < 36902033 then (q == 36883464) else (q == 36902033)) else (if q < 36932843 then (q == 36906306) else (q == 36932843))) else (if q < 37195300 then (if q < 37188767 then (q == 37076120) else (q == 37188767)) else (if q < 37203029 then (q == 37195300) else (q == 37203029))))) else (if q < 37630999 then (if q < 37530388 then (if q < 37343273 then (if q < 37339150 then (q == 37312463) else (q == 37339150)) else (if q < 37420954 then (q == 37343273) else (q == 37420954))) else (if q < 37561198 then (if q < 37553710 then (q == 37530388) else (q == 37553710)) else (if q < 37605730 then (q == 37561198) else (q == 37605730)))) else (if q < 38211045 then (if q < 38005821 then (if q < 37823655 then (q == 37630999) else (q == 37823655)) else (if q < 38057580 then (q == 38005821) else (q == 38057580))) else (if q < 38311124 then (if q < 38300602 then (q == 38211045) else (q == 38300602)) else (if q < 38676067 then (q == 38311124) else (if q < 38753356 then (q == 38676067) else (q == 38753356))))))) else (if q < 39888796 then (if q < 39279109 then (if q < 39009115 then (if q < 38978305 then (if q < 38876408 then (q == 38868871) else (q == 38876408)) else (if q < 38985842 then (q == 38978305) else (q == 38985842))) else (if q < 39078916 then (if q < 39016652 then (q == 39009115) else (q == 39016652)) else (if q < 39271572 then (q == 39078916) else (q == 39271572)))) else (if q < 39662765 then (if q < 39422959 then (if q < 39312990 then (q == 39279109) else (q == 39312990)) else (if q < 39543585 then (q == 39422959) else (q == 39543585))) else (if q < 39766461 then (if q < 39697050 then (q == 39662765) else (q == 39697050)) else (if q < 39816230 then (q == 39766461) else (q == 39816230))))) else (if q < 40226660 then (if q < 40086026 then (if q < 40029040 then (if q < 39998230 then (q == 39888796) else (q == 39998230)) else (if q < 40073195 then (q == 40029040) else (q == 40073195))) else (if q < 40201273 then (if q < 40195460 then (q == 40086026) else (q == 40195460)) else (if q < 40226270 then (q == 40201273) else (q == 40226270)))) else (if q < 40444585 then (if q < 40291497 then (if q < 40291120 then (q == 40226660) else (q == 40291120)) else (if q < 40435347 then (q == 40291497) else (q == 40435347))) else (if q < 40513996 then (if q < 40488727 then (q == 40444585) else (q == 40488727)) else (if q < 40518870 then (q == 40513996) else (if q < 40628304 then (q == 40518870) else (q == 40628304))))))))) else (if q < 44956317 then (if q < 42758962 then (if q < 41892502 then (if q < 41490844 then (if q < 41185541 then (if q < 40921571 then (if q < 40888818 then (q == 40659114) else (q == 40888818)) else (if q < 41171279 then (q == 40921571) else (q == 41171279))) else (if q < 41294975 then (if q < 41279981 then (q == 41185541) else (q == 41279981)) else (if q < 41325785 then (q == 41294975) else (q == 41325785)))) else (if q < 41636353 then (if q < 41600278 then (if q < 41588242 then (q == 41490844) else (q == 41588242)) else (if q < 41631088 then (q == 41600278) else (q == 41631088))) else (if q < 41746574 then (if q < 41739037 then (q == 41636353) else (q == 41739037)) else (if q < 41855787 then (q == 41746574) else (q == 41855787))))) else (if q < 42042510 then (if q < 41933076 then (if q < 41900039 then (if q < 41893545 then (q == 41892502) else (q == 41893545)) else (if q < 41918814 then (q == 41900039) else (q == 41918814))) else (if q < 41965221 then (if q < 41961913 then (q == 41933076) else (q == 41961913)) else (if q < 41996031 then (q == 41965221) else (q == 41996031)))) else (if q < 42335777 then (if q < 42258488 then (if q < 42073320 then (q == 42042510) else (q == 42073320)) else (if q < 42293636 then (q == 42258488) else (q == 42293636))) else (if q < 42602679 then (if q < 42402338 then (q == 42335777) else (q == 42402338)) else (if q < 42712113 then (q == 42602679) else (if q < 42742923 then (q == 42712113) else (q == 42742923))))))) else (if q < 43783694 then (if q < 43380993 then (if q < 43041171 then (if q < 42956192 then (if q < 42912427 then (q == 42758962) else (q == 42912427)) else (if q < 43005380 then (q == 42956192) else (q == 43005380))) else (if q < 43109657 then (if q < 43084270 then (q == 43041171) else (q == 43084270)) else (if q < 43366731 then (q == 43109657) else (q == 43366731)))) else (if q < 43542501 then (if q < 43490427 then (if q < 43389036 then (q == 43380993) else (q == 43389036)) else (if q < 43521237 then (q == 43490427) else (q == 43521237))) else (if q < 43724501 then (if q < 43615067 then (q == 43542501) else (q == 43615067)) else (if q < 43755311 then (q == 43724501) else (q == 43755311))))) else (if q < 44361010 then (if q < 44068538 then (if q < 44017768 then (if q < 43857140 then (q == 43783694) else (q == 43857140)) else (if q < 44055707 then (q == 44017768) else (q == 44055707))) else (if q < 44208782 then (if q < 44177972 then (q == 44068538) else (q == 44177972)) else (if q < 44209172 then (q == 44208782) else (q == 44209172)))) else (if q < 44725953 then (if q < 44489088 then (if q < 44471239 then (q == 44361010) else (q == 44471239)) else (if q < 44514475 then (q == 44489088) else (q == 44514475))) else (if q < 44816073 then (if q < 44803242 then (q == 44725953) else (q == 44803242)) else (if q < 44879418 then (q == 44816073) else (if q < 44925507 then (q == 44879418) else (q == 44925507)))))))) else (if q < 47686239 then (if q < 46251159 then (if q < 45613600 then (if q < 45472845 then (if q < 44979497 then (if q < 44956707 then (q == 44956317) else (q == 44956707)) else (if q < 45218774 then (q == 44979497) else (q == 45218774))) else (if q < 45582058 then (if q < 45473356 then (q == 45472845) else (q == 45473356)) else (if q < 45582790 then (q == 45582058) else (q == 45582790)))) else (if q < 45876057 then (if q < 45691492 then (if q < 45626310 then (q == 45613600) else (q == 45626310)) else (if q < 45722302 then (q == 45691492) else (q == 45722302))) else (if q < 46220891 then (if q < 45984759 then (q == 45876057) else (q == 45984759)) else (if q < 46240492 then (q == 46220891) else (q == 46240492))))) else (if q < 46623592 then (if q < 46373424 then (if q < 46330325 then (if q < 46263990 then (q == 46251159) else (q == 46263990)) else (if q < 46361135 then (q == 46330325) else (q == 46361135))) else (if q < 46404624 then (if q < 46404234 then (q == 46373424) else (q == 46404234)) else (if q < 46485233 then (q == 46404624) else (q == 46485233)))) else (if q < 47092169 then (if q < 46666691 then (if q < 46638698 then (q == 46623592) else (q == 46638698)) else (if q < 46938704 then (q == 46666691) else (q == 46938704))) else (if q < 47362849 then (if q < 47252880 then (q == 47092169) else (q == 47252880)) else (if q < 47583411 then (q == 47362849) else (if q < 47668808 then (q == 47583411) else (q == 47668808))))))) else (if q < 48705768 then (if q < 48299461 then (if q < 47839704 then (if q < 47809052 then (if q < 47778242 then (q == 47686239) else (q == 47778242)) else (if q < 47839652 then (q == 47809052) else (q == 47839652))) else (if q < 48159217 then (if q < 48071509 then (q == 47839704) else (q == 48071509)) else (if q < 48268651 then (q == 48159217) else (q == 48268651)))) else (if q < 48496987 then (if q < 48375237 then (if q < 48343522 then (q == 48299461) else (q == 48343522)) else (if q < 48452224 then (q == 48375237) else (q == 48452224))) else (if q < 48587187 then (if q < 48561918 then (q == 48496987) else (q == 48561918)) else (if q < 48605689 then (q == 48587187) else (q == 48605689))))) else (if q < 49709544 then (if q < 49219871 then (if q < 49091057 then (if q < 48962009 then (q == 48705768) else (q == 48962009)) else (if q < 49134156 then (q == 49091057) else (q == 49134156))) else (if q < 49287621 then (if q < 49244522 then (q == 49219871) else (q == 49244522)) else (if q < 49336689 then (q == 49287621) else (q == 49336689)))) else (if q < 50538974 then (if q < 50342228 then (if q < 50035104 then (q == 49709544) else (q == 50035104)) else (if q < 50459046 then (q == 50342228) else (q == 50459046))) else (if q < 50652003 then (if q < 50542569 then (q == 50538974) else (q == 50542569)) else (if q < 50682813 then (q == 50652003) else (if q < 50692439 then (q == 50682813) else (q == 50692439)))))))))) else (if q < 64695669 then (if q < 56645658 then (if q < 53662192 then (if q < 52288189 then (if q < 51695201 then (if q < 51303680 then (if q < 51157461 then (if q < 51029383 then (q == 50945270) else (q == 51029383)) else (if q < 51182848 then (q == 51157461) else (q == 51182848))) else (if q < 51565923 then (if q < 51554957 then (q == 51303680) else (q == 51554957)) else (if q < 51664391 then (q == 51565923) else (q == 51664391)))) else (if q < 52025732 then (if q < 51957658 then (if q < 51885488 then (q == 51695201) else (q == 51885488)) else (if q < 51994922 then (q == 51957658) else (q == 51994922))) else (if q < 52251163 then (if q < 52141729 then (q == 52025732) else (q == 52141729)) else (if q < 52281973 then (q == 52251163) else (q == 52281973))))) else (if q < 53029508 then (if q < 52544430 then (if q < 52316068 then (if q < 52313458 then (q == 52288189) else (q == 52313458)) else (if q < 52426037 then (q == 52316068) else (q == 52426037))) else (if q < 52889264 then (if q < 52688280 then (q == 52544430) else (q == 52688280)) else (if q < 52998698 then (q == 52889264) else (q == 52998698)))) else (if q < 53438425 then (if q < 53412735 then (if q < 53291965 then (q == 53029508) else (q == 53291965)) else (if q < 53435815 then (q == 53412735) else (q == 53435815))) else (if q < 53566200 then (if q < 53521948 then (q == 53438425) else (q == 53521948)) else (if q < 53631382 then (q == 53566200) else (if q < 53638766 then (q == 53631382) else (q == 53638766))))))) else (if q < 55165360 then (if q < 54446615 then (if q < 53924649 then (if q < 53761375 then (if q < 53748200 then (q == 53662192) else (q == 53748200)) else (if q < 53779010 then (q == 53761375) else (q == 53779010))) else (if q < 54337181 then (if q < 54041467 then (q == 53924649) else (q == 54041467)) else (if q < 54425123 then (q == 54337181) else (q == 54425123)))) else (if q < 54755654 then (if q < 54578588 then (if q < 54477425 then (q == 54446615) else (q == 54477425)) else (if q < 54739882 then (q == 54578588) else (q == 54739882))) else (if q < 54909119 then (if q < 54883732 then (q == 54755654) else (q == 54883732)) else (if q < 55011895 then (q == 54909119) else (q == 55011895))))) else (if q < 55977434 then (if q < 55746001 then (if q < 55605757 then (if q < 55523301 then (q == 55165360) else (q == 55523301)) else (if q < 55715191 then (q == 55605757) else (q == 55715191))) else (if q < 55868000 then (if q < 55759430 then (q == 55746001) else (q == 55759430)) else (if q < 55912895 then (q == 55868000) else (q == 55912895)))) else (if q < 56392114 then (if q < 56008458 then (if q < 56008244 then (q == 55977434) else (q == 56008244)) else (if q < 56270701 then (q == 56008458) else (q == 56270701))) else (if q < 56545579 then (if q < 56508932 then (q == 56392114) else (q == 56508932)) else (if q < 56615535 then (q == 56545579) else (if q < 56618145 then (q == 56615535) else (q == 56618145)))))))) else (if q < 60628170 then (if q < 58619498 then (if q < 57207347 then (if q < 56755779 then (if q < 56724969 then (if q < 56662397 then (q == 56645658) else (q == 56662397)) else (if q < 56727579 then (q == 56724969) else (q == 56727579))) else (if q < 57018236 then (if q < 56758389 then (q == 56755779) else (q == 56758389)) else (if q < 57020846 then (q == 57018236) else (q == 57020846)))) else (if q < 58172886 then (if q < 57607110 then (if q < 57360812 then (q == 57207347) else (q == 57360812)) else (if q < 58063452 then (q == 57607110) else (q == 58063452))) else (if q < 58466153 then (if q < 58203696 then (q == 58172886) else (q == 58203696)) else (if q < 58475923 then (q == 58466153) else (q == 58475923))))) else (if q < 59639166 then (if q < 58891631 then (if q < 58729467 then (if q < 58629388 then (q == 58619498) else (q == 58629388)) else (if q < 58738166 then (q == 58729467) else (q == 58738166))) else (if q < 59488311 then (if q < 59485701 then (q == 58891631) else (q == 59485701)) else (if q < 59505813 then (q == 59488311) else (q == 59505813)))) else (if q < 59934812 then (if q < 59741855 then (if q < 59641776 then (q == 59639166) else (q == 59641776)) else (if q < 59825378 then (q == 59741855) else (q == 59825378))) else (if q < 60228079 then (if q < 59965622 then (q == 59934812) else (q == 59965622)) else (if q < 60253348 then (q == 60228079) else (if q < 60586489 then (q == 60253348) else (q == 60586489))))))) else (if q < 62849009 then (if q < 62018621 then (if q < 61589622 then (if q < 61087083 then (if q < 60933618 then (q == 60628170) else (q == 60933618)) else (if q < 61375705 then (q == 61087083) else (q == 61375705))) else (if q < 61708846 then (if q < 61701265 then (q == 61589622) else (q == 61701265)) else (if q < 61909187 then (q == 61708846) else (q == 61909187)))) else (if q < 62602010 then (if q < 62311888 then (if q < 62049431 then (q == 62018621) else (q == 62049431)) else (if q < 62337157 then (q == 62311888) else (q == 62337157))) else (if q < 62711979 then (if q < 62695544 then (q == 62602010) else (q == 62695544)) else (if q < 62823622 then (q == 62711979) else (q == 62823622))))) else (if q < 63785074 then (if q < 63324276 then (if q < 63031009 then (if q < 62921575 then (q == 62849009) else (q == 62921575)) else (if q < 63061819 then (q == 63031009) else (q == 63061819))) else (if q < 63459514 then (if q < 63349545 then (q == 63324276) else (q == 63349545)) else (if q < 63724367 then (q == 63459514) else (q == 63724367)))) else (if q < 64210591 then (if q < 63917324 then (if q < 63807890 then (q == 63785074) else (q == 63807890)) else (if q < 63948134 then (q == 63917324) else (q == 63948134))) else (if q < 64555425 then (if q < 64471902 then (q == 64210591) else (q == 64471902)) else (if q < 64569001 then (q == 64555425) else (if q < 64664859 then (q == 64569001) else (q == 64664859))))))))) else (if q < 69927718 then (if q < 67044331 then (if q < 66001133 then (if q < 65028810 then (if q < 64907431 then (if q < 64797462 then (if q < 64779353 then (q == 64695669) else (q == 64779353)) else (if q < 64888566 then (q == 64797462) else (q == 64888566))) else (if q < 64958126 then (if q < 64932818 then (q == 64907431) else (q == 64932818)) else (if q < 64998000 then (q == 64958126) else (q == 64998000)))) else (if q < 65791741 then (if q < 65316536 then (if q < 65291267 then (q == 65028810) else (q == 65291267)) else (if q < 65691358 then (q == 65316536) else (q == 65691358))) else (if q < 65919819 then (if q < 65891699 then (q == 65791741) else (q == 65891699)) else (if q < 65945206 then (q == 65919819) else (q == 65945206))))) else (if q < 66639234 then (if q < 66143586 then (if q < 66031943 then (if q < 66003342 then (q == 66001133) else (q == 66003342)) else (if q < 66112776 then (q == 66031943) else (q == 66112776))) else (if q < 66406043 then (if q < 66294400 then (q == 66143586) else (q == 66294400)) else (if q < 66438893 then (q == 66406043) else (q == 66438893)))) else (if q < 66779478 then (if q < 66748668 then (if q < 66678056 then (q == 66639234) else (q == 66678056)) else (if q < 66764453 then (q == 66748668) else (q == 66764453))) else (if q < 66904087 then (if q < 66831521 then (q == 66779478) else (q == 66831521)) else (if q < 67013521 then (q == 66904087) else (if q < 67041935 then (q == 67013521) else (q == 67041935))))))) else (if q < 68871078 then (if q < 67886810 then (if q < 67651622 then (if q < 67425591 then (if q < 67306788 then (q == 67044331) else (q == 67306788)) else (if q < 67579056 then (q == 67425591) else (q == 67579056))) else (if q < 67761056 then (if q < 67758732 then (q == 67651622) else (q == 67758732)) else (if q < 67791866 then (q == 67761056) else (q == 67791866)))) else (if q < 68196585 then (if q < 68054323 then (if q < 67912197 then (q == 67886810) else (q == 67912197)) else (if q < 68087151 then (q == 68054323) else (q == 68087151))) else (if q < 68489852 then (if q < 68227395 then (q == 68196585) else (q == 68227395)) else (if q < 68761865 then (q == 68489852) else (q == 68761865))))) else (if q < 69239783 then (if q < 69011322 then (if q < 68915330 then (if q < 68873508 then (q == 68871078) else (q == 68873508)) else (if q < 68980512 then (q == 68915330) else (q == 68980512))) else (if q < 69099539 then (if q < 69026973 then (q == 69011322) else (q == 69026973)) else (if q < 69208973 then (q == 69099539) else (q == 69208973)))) else (if q < 69618613 then (if q < 69502240 then (if q < 69273779 then (q == 69239783) else (q == 69273779)) else (if q < 69509400 then (q == 69502240) else (q == 69509400))) else (if q < 69728047 then (if q < 69662865 then (q == 69618613) else (q == 69662865)) else (if q < 69758857 then (q == 69728047) else (if q < 69774253 then (q == 69758857) else (q == 69774253)))))))) else (if q < 76724835 then (if q < 72123170 then (if q < 71175964 then (if q < 70872431 then (if q < 70521788 then (if q < 70021314 then (q == 69927718) else (q == 70021314)) else (if q < 70675253 then (q == 70521788) else (q == 70675253))) else (if q < 71066530 then (if q < 70957317 then (q == 70872431) else (q == 70957317)) else (if q < 71110782 then (q == 71066530) else (q == 71110782)))) else (if q < 71741244 then (if q < 71469231 then (if q < 71206774 then (q == 71175964) else (q == 71206774)) else (if q < 71619966 then (q == 71469231) else (q == 71619966))) else (if q < 71969705 then (if q < 71894709 then (q == 71741244) else (q == 71894709)) else (if q < 71994788 then (q == 71969705) else (q == 71994788))))) else (if q < 75174508 then (if q < 73067883 then (if q < 72642244 then (if q < 72488779 then (q == 72123170) else (q == 72488779)) else (if q < 72742323 then (q == 72642244) else (q == 72742323))) else (if q < 74090161 then (if q < 73936696 then (q == 73067883) else (q == 73936696)) else (if q < 74190240 then (q == 74090161) else (q == 74190240)))) else (if q < 75602478 then (if q < 75314752 then (if q < 75283942 then (q == 75174508) else (q == 75283942)) else (if q < 75577209 then (q == 75314752) else (q == 75577209))) else (if q < 76031477 then (if q < 75922043 then (q == 75602478) else (q == 75922043)) else (if q < 76062287 then (q == 76031477) else (if q < 76324744 then (q == 76062287) else (q == 76324744))))))) else (if q < 80240126 then (if q < 78172752 then (if q < 77510204 then (if q < 77369960 then (if q < 77050395 then (q == 76724835) else (q == 77050395)) else (if q < 77479394 then (q == 77369960) else (q == 77479394))) else (if q < 77797930 then (if q < 77772661 then (q == 77510204) else (q == 77772661)) else (if q < 78044674 then (q == 77797930) else (q == 78044674)))) else (if q < 78945674 then (if q < 78792209 then (if q < 78198139 then (q == 78172752) else (q == 78198139)) else (if q < 78920287 then (q == 78792209) else (q == 78920287))) else (if q < 80013989 then (if q < 79904555 then (q == 78945674) else (q == 79904555)) else (if q < 80044799 then (q == 80013989) else (q == 80044799))))) else (if q < 82209441 then (if q < 81461906 then (if q < 80393591 then (if q < 80307256 then (q == 80240126) else (q == 80307256)) else (if q < 81352472 then (q == 80393591) else (q == 81352472))) else (if q < 81755173 then (if q < 81492716 then (q == 81461906) else (q == 81492716)) else (if q < 82100007 then (q == 81755173) else (q == 82100007)))) else (if q < 82928186 then (if q < 82502708 then (if q < 82240251 then (q == 82209441) else (q == 82240251)) else (if q < 82774721 then (q == 82502708) else (q == 82774721))) else (if q < 84376103 then (if q < 84222638 then (q == 82928186) else (q == 84222638)) else (if q < 84970173 then (q == 84376103) else (if q < 85123638 then (q == 84970173) else (q == 85123638))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up2 : scan (rejectedDemand queries 239061468 656109 hit2) (upCost.drop 0) 2 90030104 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk0 : scan (hit2) (downCost.drop 21) 2 85123638 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk1 : scan (hit2) (downCost.drop 21) 1 65591685 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk2 : scan (hit2) (downCost.drop 20) 2 85123638 0 = false := by
  change scan (hit2) (19531953 :: downCost.drop 21) 2 85123638 0 = false
  exact scan_reassemble (hit2) 19531953 (downCost.drop 21) 2 85123638 0
    (by decide) (by decide) down2Chunk0 down2Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk3 : scan (hit2) (downCost.drop 20) 1 65891204 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk4 : scan (hit2) (downCost.drop 19) 2 85123638 0 = false := by
  change scan (hit2) (19232434 :: downCost.drop 20) 2 85123638 0 = false
  exact scan_reassemble (hit2) 19232434 (downCost.drop 20) 2 85123638 0
    (by decide) (by decide) down2Chunk2 down2Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk5 : scan (hit2) (downCost.drop 19) 1 66382657 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk6 : scan (hit2) (downCost.drop 18) 2 85123638 0 = false := by
  change scan (hit2) (18740981 :: downCost.drop 19) 2 85123638 0 = false
  exact scan_reassemble (hit2) 18740981 (downCost.drop 19) 2 85123638 0
    (by decide) (by decide) down2Chunk4 down2Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk7 : scan (hit2) (downCost.drop 18) 1 66927993 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk8 : scan (hit2) (downCost.drop 17) 2 85123638 0 = false := by
  change scan (hit2) (18195645 :: downCost.drop 18) 2 85123638 0 = false
  exact scan_reassemble (hit2) 18195645 (downCost.drop 18) 2 85123638 0
    (by decide) (by decide) down2Chunk6 down2Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk9 : scan (hit2) (downCost.drop 17) 1 67122399 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk10 : scan (hit2) (downCost.drop 16) 2 85123638 0 = false := by
  change scan (hit2) (18001239 :: downCost.drop 17) 2 85123638 0 = false
  exact scan_reassemble (hit2) 18001239 (downCost.drop 17) 2 85123638 0
    (by decide) (by decide) down2Chunk8 down2Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk11 : scan (hit2) (downCost.drop 16) 1 68195650 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk12 : scan (hit2) (downCost.drop 15) 2 85123638 0 = false := by
  change scan (hit2) (16927988 :: downCost.drop 16) 2 85123638 0 = false
  exact scan_reassemble (hit2) 16927988 (downCost.drop 16) 2 85123638 0
    (by decide) (by decide) down2Chunk10 down2Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk13 : scan (hit2) (downCost.drop 15) 1 68431586 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk14 : scan (hit2) (downCost.drop 14) 2 85123638 0 = false := by
  change scan (hit2) (16692052 :: downCost.drop 15) 2 85123638 0 = false
  exact scan_reassemble (hit2) 16692052 (downCost.drop 15) 2 85123638 0
    (by decide) (by decide) down2Chunk12 down2Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk15 : scan (hit2) (downCost.drop 14) 1 68925963 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk16 : scan (hit2) (downCost.drop 13) 2 85123638 0 = false := by
  change scan (hit2) (16197675 :: downCost.drop 14) 2 85123638 0 = false
  exact scan_reassemble (hit2) 16197675 (downCost.drop 14) 2 85123638 0
    (by decide) (by decide) down2Chunk14 down2Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk17 : scan (hit2) (downCost.drop 13) 1 69184716 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk18 : scan (hit2) (downCost.drop 12) 2 85123638 0 = false := by
  change scan (hit2) (15938922 :: downCost.drop 13) 2 85123638 0 = false
  exact scan_reassemble (hit2) 15938922 (downCost.drop 13) 2 85123638 0
    (by decide) (by decide) down2Chunk16 down2Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk19 : scan (hit2) (downCost.drop 12) 1 70909217 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk20 : scan (hit2) (downCost.drop 11) 2 85123638 0 = false := by
  change scan (hit2) (14214421 :: downCost.drop 12) 2 85123638 0 = false
  exact scan_reassemble (hit2) 14214421 (downCost.drop 12) 2 85123638 0
    (by decide) (by decide) down2Chunk18 down2Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk21 : scan (hit2) (downCost.drop 11) 1 72954442 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk22 : scan (hit2) (downCost.drop 10) 2 85123638 0 = false := by
  change scan (hit2) (12169196 :: downCost.drop 11) 2 85123638 0 = false
  exact scan_reassemble (hit2) 12169196 (downCost.drop 11) 2 85123638 0
    (by decide) (by decide) down2Chunk20 down2Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk23 : scan (hit2) (downCost.drop 10) 1 73713877 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk24 : scan (hit2) (downCost.drop 9) 2 85123638 0 = false := by
  change scan (hit2) (11409761 :: downCost.drop 10) 2 85123638 0 = false
  exact scan_reassemble (hit2) 11409761 (downCost.drop 10) 2 85123638 0
    (by decide) (by decide) down2Chunk22 down2Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk25 : scan (hit2) (downCost.drop 9) 1 74108963 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk26 : scan (hit2) (downCost.drop 8) 2 85123638 0 = false := by
  change scan (hit2) (11014675 :: downCost.drop 9) 2 85123638 0 = false
  exact scan_reassemble (hit2) 11014675 (downCost.drop 9) 2 85123638 0
    (by decide) (by decide) down2Chunk24 down2Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk27 : scan (hit2) (downCost.drop 8) 1 74930784 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk28 : scan (hit2) (downCost.drop 7) 2 85123638 0 = false := by
  change scan (hit2) (10192854 :: downCost.drop 8) 2 85123638 0 = false
  exact scan_reassemble (hit2) 10192854 (downCost.drop 8) 2 85123638 0
    (by decide) (by decide) down2Chunk26 down2Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk29 : scan (hit2) (downCost.drop 7) 1 76245422 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk30 : scan (hit2) (downCost.drop 6) 2 85123638 0 = false := by
  change scan (hit2) (8878216 :: downCost.drop 7) 2 85123638 0 = false
  exact scan_reassemble (hit2) 8878216 (downCost.drop 7) 2 85123638 0
    (by decide) (by decide) down2Chunk28 down2Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk31 : scan (hit2) (downCost.drop 6) 1 76706230 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk32 : scan (hit2) (downCost.drop 5) 2 85123638 0 = false := by
  change scan (hit2) (8417408 :: downCost.drop 6) 2 85123638 0 = false
  exact scan_reassemble (hit2) 8417408 (downCost.drop 6) 2 85123638 0
    (by decide) (by decide) down2Chunk30 down2Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk33 : scan (hit2) (downCost.drop 5) 1 79188411 5935227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk34 : scan (hit2) (downCost.drop 4) 2 85123638 0 = false := by
  change scan (hit2) (5935227 :: downCost.drop 5) 2 85123638 0 = false
  exact scan_reassemble (hit2) 5935227 (downCost.drop 5) 2 85123638 0
    (by decide) (by decide) down2Chunk32 down2Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk35 : scan (hit2) (downCost.drop 4) 1 80827346 4296292 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk36 : scan (hit2) (downCost.drop 3) 2 85123638 0 = false := by
  change scan (hit2) (4296292 :: downCost.drop 4) 2 85123638 0 = false
  exact scan_reassemble (hit2) 4296292 (downCost.drop 4) 2 85123638 0
    (by decide) (by decide) down2Chunk34 down2Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk37 : scan (hit2) (downCost.drop 3) 1 82585180 2538458 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk38 : scan (hit2) (downCost.drop 2) 2 85123638 0 = false := by
  change scan (hit2) (2538458 :: downCost.drop 3) 2 85123638 0 = false
  exact scan_reassemble (hit2) 2538458 (downCost.drop 3) 2 85123638 0
    (by decide) (by decide) down2Chunk36 down2Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk39 : scan (hit2) (downCost.drop 2) 1 84467529 656109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk40 : scan (hit2) (downCost.drop 1) 2 85123638 0 = false := by
  change scan (hit2) (656109 :: downCost.drop 2) 2 85123638 0 = false
  exact scan_reassemble (hit2) 656109 (downCost.drop 2) 2 85123638 0
    (by decide) (by decide) down2Chunk38 down2Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk41 : scan (hit2) (downCost.drop 1) 1 85123638 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2 : scan (hit2) (downCost.drop 0) 2 85123638 0 = false := by
  change scan (hit2) (0 :: downCost.drop 1) 2 85123638 0 = false
  exact scan_reassemble (hit2) 0 (downCost.drop 1) 2 85123638 0
    (by decide) (by decide) down2Chunk40 down2Chunk41

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row2 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=2) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239061468 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239061468 90686213 2 2 656109 5562575 downCost upCost queries hit2 downOrder upOrder qBound
  · exact floor ([0,656109] : List ℕ).toFinset downCost.toFinset 2 656109 656109
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2057329,3505246] : List ℕ).toFinset upCost.toFinset 2 3505246 5562575
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up2
  · simpa only [List.drop_zero] using down2
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

set_option maxRecDepth 30000 in
private theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro x y hx hy same lower upper q hq
  have ranks : y.card=1 ∨ y.card=2 := by omega
  rcases ranks with rank1 | rank2
  · exact row1 x y hx hy (by omega) rank1 hq
  · exact row2 x y hx hy (by omega) rank2 hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := SparseExchangePoints.answer
