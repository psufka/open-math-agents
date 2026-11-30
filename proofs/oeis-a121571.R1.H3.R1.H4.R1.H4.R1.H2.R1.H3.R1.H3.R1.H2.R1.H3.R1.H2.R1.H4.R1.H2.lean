import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def hit6 (q : ℕ) : Bool := (if q < 26241997 then (if q < 23914572 then (if q < 22870922 then (if q < 22346222 then (if q < 22131154 then (if q < 21947581 then (if q < 21886413 then (q == 21861144) else (q == 21886413)) else (if q < 21978391 then (q == 21947581) else (if q < 22122455 then (q == 21978391) else (q == 22122455)))) else (if q < 22240848 then (if q < 22205978 then (q == 22131154) else (q == 22205978)) else (if q < 22284619 then (q == 22240848) else (if q < 22315412 then (q == 22284619) else (q == 22315412))))) else (if q < 22515083 then (if q < 22384698 then (if q < 22361618 then (q == 22346222) else (q == 22361618)) else (if q < 22468221 then (q == 22384698) else (if q < 22470831 then (q == 22468221) else (q == 22470831)))) else (if q < 22608465 then (if q < 22577655 then (q == 22515083) else (if q < 22580265 then (q == 22577655) else (q == 22580265))) else (if q < 22608679 then (q == 22608465) else (if q < 22611075 then (q == 22608679) else (q == 22611075)))))) else (if q < 23229332 then (if q < 23034157 then (if q < 22880692 then (if q < 22873532 then (q == 22870922) else (q == 22873532)) else (if q < 22898801 then (q == 22880692) else (if q < 23008770 then (q == 22898801) else (q == 23008770)))) else (if q < 23109153 then (if q < 23106723 then (q == 23034157) else (q == 23106723)) else (if q < 23216157 then (q == 23109153) else (if q < 23218366 then (q == 23216157) else (q == 23218366))))) else (if q < 23509424 then (if q < 23262618 then (if q < 23246967 then (q == 23229332) else (q == 23246967)) else (if q < 23327800 then (q == 23262618) else (if q < 23358610 then (q == 23327800) else (q == 23358610)))) else (if q < 23805138 then (if q < 23621067 then (q == 23509424) else (if q < 23695925 then (q == 23621067) else (q == 23695925))) else (if q < 23849390 then (q == 23805138) else (if q < 23893080 then (q == 23849390) else (q == 23893080))))))) else (if q < 24957341 then (if q < 24482074 then (if q < 24221499 then (if q < 24021158 then (if q < 23945382 then (q == 23914572) else (q == 23945382)) else (if q < 24046545 then (q == 24021158) else (if q < 24207839 then (q == 24046545) else (q == 24207839)))) else (if q < 24330933 then (if q < 24328609 then (q == 24221499) else (q == 24328609)) else (if q < 24351689 then (q == 24330933) else (if q < 24361743 then (q == 24351689) else (q == 24361743))))) else (if q < 24664074 then (if q < 24554640 then (if q < 24552030 then (q == 24482074) else (q == 24552030)) else (if q < 24624200 then (q == 24554640) else (if q < 24661464 then (q == 24624200) else (q == 24661464)))) else (if q < 24708313 then (if q < 24692274 then (q == 24664074) else (if q < 24694884 then (q == 24692274) else (q == 24694884))) else (if q < 24861778 then (q == 24708313) else (if q < 24954731 then (q == 24861778) else (q == 24954731)))))) else (if q < 25494462 then (if q < 25338387 then (if q < 25076144 then (if q < 24982610 then (q == 24957341) else (q == 24982610)) else (if q < 25229609 then (q == 25076144) else (if q < 25302175 then (q == 25229609) else (q == 25302175)))) else (if q < 25411609 then (if q < 25340997 then (q == 25338387) else (q == 25340997)) else (if q < 25442419 then (q == 25411609) else (if q < 25491852 then (q == 25442419) else (q == 25491852))))) else (if q < 25967119 then (if q < 25673852 then (if q < 25564418 then (q == 25494462) else (q == 25564418)) else (if q < 25704662 then (q == 25673852) else (if q < 25704876 then (q == 25704662) else (q == 25704876)))) else (if q < 26104967 then (if q < 25976889 then (q == 25967119) else (if q < 26088532 then (q == 25976889) else (q == 26088532))) else (if q < 26130354 then (q == 26104967) else (if q < 26188490 then (q == 26130354) else (q == 26188490)))))))) else (if q < 32308318 then (if q < 28189843 then (if q < 27341122 then (if q < 26828769 then (if q < 26328734 then (if q < 26297924 then (q == 26241997) else (q == 26297924)) else (if q < 26591191 then (q == 26328734) else (if q < 26675304 then (q == 26591191) else (q == 26675304)))) else (if q < 27200878 then (if q < 27091665 then (q == 26828769) else (q == 27091665)) else (if q < 27245130 then (q == 27200878) else (if q < 27310312 then (q == 27245130) else (q == 27310312))))) else (if q < 27578271 then (if q < 27424806 then (if q < 27422196 then (q == 27341122) else (q == 27422196)) else (if q < 27531409 then (q == 27424806) else (if q < 27575661 then (q == 27531409) else (q == 27575661)))) else (if q < 27671653 then (if q < 27603579 then (q == 27578271) else (if q < 27640843 then (q == 27603579) else (q == 27640843))) else (if q < 27934110 then (q == 27671653) else (if q < 28172341 then (q == 27934110) else (q == 28172341)))))) else (if q < 29424931 then (if q < 29202231 then (if q < 28434584 then (if q < 28325806 then (q == 28189843) else (q == 28325806)) else (if q < 28588049 then (q == 28434584) else (if q < 29058656 then (q == 28588049) else (q == 29058656)))) else (if q < 29284687 then (if q < 29212121 then (q == 29202231) else (q == 29212121)) else (if q < 29312200 then (q == 29284687) else (if q < 29394121 then (q == 29312200) else (q == 29394121))))) else (if q < 30401575 then (if q < 30071044 then (if q < 29687388 then (q == 29424931) else (q == 29687388)) else (if q < 30224509 then (q == 30071044) else (if q < 30324588 then (q == 30224509) else (q == 30324588)))) else (if q < 31286040 then (if q < 30555040 then (q == 30401575) else (if q < 31169222 then (q == 30555040) else (q == 31169222))) else (if q < 32154853 then (q == 31286040) else (if q < 32291579 then (q == 32154853) else (q == 32291579))))))) else (if q < 35728361 then (if q < 33907009 then (if q < 32894621 then (if q < 32491920 then (if q < 32408397 then (q == 32308318) else (q == 32408397)) else (if q < 32601354 then (q == 32491920) else (if q < 32632164 then (q == 32601354) else (q == 32632164)))) else (if q < 33504308 then (if q < 33253031 then (q == 32894621) else (q == 33253031)) else (if q < 33613742 then (q == 33504308) else (if q < 33644552 then (q == 33613742) else (q == 33644552))))) else (if q < 35471299 then (if q < 34375388 then (if q < 34265419 then (q == 33907009) else (q == 34265419)) else (if q < 35362086 then (q == 34375388) else (if q < 35387776 then (q == 35362086) else (q == 35387776)))) else (if q < 35588117 then (if q < 35515551 then (q == 35471299) else (if q < 35580733 then (q == 35515551) else (q == 35580733))) else (if q < 35611543 then (q == 35588117) else (if q < 35697551 then (q == 35611543) else (q == 35697551)))))) else (if q < 38458283 then (if q < 37555108 then (if q < 35990818 then (if q < 35874000 then (q == 35728361) else (q == 35874000)) else (if q < 36374474 then (q == 35990818) else (if q < 36527939 then (q == 36374474) else (q == 36527939)))) else (if q < 37695352 then (if q < 37664542 then (q == 37555108) else (q == 37664542)) else (if q < 37957809 then (q == 37695352) else (if q < 38341465 then (q == 37957809) else (q == 38341465))))) else (if q < 38707740 then (if q < 38567496 then (if q < 38494930 then (q == 38458283) else (q == 38494930)) else (if q < 38611748 then (q == 38567496) else (if q < 38676930 then (q == 38611748) else (q == 38676930)))) else (if q < 40578739 then (if q < 38970197 then (q == 38707740) else (if q < 40425274 then (q == 38970197) else (q == 40425274))) else (if q < 41437662 then (q == 40578739) else (if q < 41591127 then (q == 41437662) else (q == 41591127)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up6 : scan (rejectedDemand queries 239061468 21843494 hit6) (upCost.drop 0) 6 68842719 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk0 : scan (hit6) (downCost.drop 1) 6 41591127 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk1 : scan (hit6) (downCost.drop 2) 5 41591127 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk2 : scan (hit6) (downCost.drop 3) 4 40935018 656109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk3 : scan (hit6) (downCost.drop 4) 3 38396560 3194567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk4 : scan (hit6) (downCost.drop 4) 2 34100268 7490859 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk5 : scan (hit6) (downCost.drop 3) 3 38396560 3194567 = false := by
  change scan (hit6) (4296292 :: downCost.drop 4) 3 38396560 3194567 = false
  exact scan_reassemble (hit6) 4296292 (downCost.drop 4) 3 38396560 3194567
    (by decide) (by decide) down6Chunk3 down6Chunk4

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk6 : scan (hit6) (downCost.drop 2) 4 40935018 656109 = false := by
  change scan (hit6) (2538458 :: downCost.drop 3) 4 40935018 656109 = false
  exact scan_reassemble (hit6) 2538458 (downCost.drop 3) 4 40935018 656109
    (by decide) (by decide) down6Chunk2 down6Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk7 : scan (hit6) (downCost.drop 1) 5 41591127 0 = false := by
  change scan (hit6) (656109 :: downCost.drop 2) 5 41591127 0 = false
  exact scan_reassemble (hit6) 656109 (downCost.drop 2) 5 41591127 0
    (by decide) (by decide) down6Chunk1 down6Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6 : scan (hit6) (downCost.drop 0) 6 41591127 0 = false := by
  change scan (hit6) (0 :: downCost.drop 1) 6 41591127 0 = false
  exact scan_reassemble (hit6) 0 (downCost.drop 1) 6 41591127 0
    (by decide) (by decide) down6Chunk0 down6Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row6 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=6) (cy : y.card=6) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239061468 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239061468 90686213 6 6 21843494 49095086 downCost upCost queries hit6 downOrder upOrder qBound
  · exact floor ([0,656109,2538458,4296292,5935227,8417408] : List ℕ).toFinset downCost.toFinset 6 8417408 21843494
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2057329,3505246,4252781,8235293,14538723,16505714] : List ℕ).toFinset upCost.toFinset 6 16505714 49095086
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up6
  · simpa only [List.drop_zero] using down6
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=6 := by omega
  exact row6 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := SparseExchangePoints.answer
