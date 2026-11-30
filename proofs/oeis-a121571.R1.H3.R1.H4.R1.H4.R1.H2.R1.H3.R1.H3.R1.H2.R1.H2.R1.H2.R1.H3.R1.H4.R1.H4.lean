import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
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



private def downCost : List ℕ := [8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
private def upCost : List ℕ := [2057329,3505246,4252781,8235293,14538723,16505714,17518102,19601911,27541801,31268072,37936445,39341263,42224260,46736382,53114776,58180409,63496485,67183676,72935269,81029235,85264088,94122302,105950351,108419965,121306536,123993936,132282514,138000373,146872428,159268018,165714979,169002032,175705131,196873300,211898142,219693617,235866323,244249890,257205767,284527650,289268889,334452447,350551855,378586923,396149027,414281686,420454805,439367244,472225897,492764328,513935738,521135758,543171188,565869837,581377226,589244881,638077506,680956732,689777063,707666310,735129395,763360027,772943249,832296244,852799549,884243361,927477187,983672343,1030394197,1091062896,1141455514,1180357871,1220227359,1247352158,1302931448,1345798233,1374948134]
private def queries : List ℕ := [300826816,301448189,305397408,305724604,308450574,309558226,313874798,317820142,319283240,319721795,320643716,322339319]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 239061468+83277851 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 47682620 then (if q < 43762213 then (if q < 42749825 then (if q < 41995857 then (if q < 41857863 then (if q < 41767396 then (if q < 41607651 then (q == 41496008) else (q == 41607651)) else (if q < 41854837 then (q == 41767396) else (q == 41854837))) else (if q < 41938182 then (if q < 41879039 then (q == 41857863) else (q == 41879039)) else (if q < 41940792 then (q == 41938182) else (if q < 41981861 then (q == 41940792) else (q == 41981861))))) else (if q < 42194423 then (if q < 42151662 then (if q < 42055648 then (q == 41995857) else (q == 42055648)) else (if q < 42160167 then (q == 42151662) else (q == 42160167))) else (if q < 42309057 then (if q < 42293392 then (q == 42194423) else (q == 42293392)) else (if q < 42314296 then (q == 42309057) else (if q < 42602372 then (q == 42314296) else (q == 42602372)))))) else (if q < 43163443 then (if q < 42867225 then (if q < 42827107 then (if q < 42779784 then (q == 42749825) else (q == 42779784)) else (if q < 42864615 then (q == 42827107) else (q == 42864615))) else (if q < 43040927 then (if q < 42943925 then (q == 42867225) else (q == 42943925)) else (if q < 43068036 then (q == 43040927) else (if q < 43163300 then (q == 43068036) else (q == 43163300))))) else (if q < 43497360 then (if q < 43303170 then (if q < 43215313 then (q == 43163443) else (q == 43215313)) else (if q < 43305780 then (q == 43303170) else (if q < 43462999 then (q == 43305780) else (q == 43462999)))) else (if q < 43614760 then (if q < 43574642 then (q == 43497360) else (q == 43574642)) else (if q < 43691460 then (q == 43614760) else (if q < 43714699 then (q == 43691460) else (q == 43714699))))))) else (if q < 45658451 then (if q < 44509748 then (if q < 44225091 then (if q < 44053315 then (if q < 43962848 then (q == 43762213) else (q == 43962848)) else (if q < 44175688 then (q == 44053315) else (q == 44175688))) else (if q < 44281287 then (if q < 44227701 then (q == 44225091) else (q == 44227701)) else (if q < 44336072 then (q == 44281287) else (if q < 44475387 then (q == 44336072) else (q == 44475387))))) else (if q < 45035027 then (if q < 44626541 then (if q < 44611360 then (q == 44509748) else (q == 44611360)) else (if q < 44910916 then (q == 44626541) else (if q < 44975236 then (q == 44910916) else (q == 44975236)))) else (if q < 45247252 then (if q < 45065096 then (q == 45035027) else (q == 45065096)) else (if q < 45358895 then (q == 45247252) else (if q < 45396063 then (q == 45358895) else (q == 45396063)))))) else (if q < 46513013 then (if q < 45987017 then (if q < 45920694 then (if q < 45729204 then (q == 45658451) else (q == 45729204)) else (if q < 45923304 then (q == 45920694) else (q == 45923304))) else (if q < 46142679 then (if q < 46074458 then (q == 45987017) else (q == 46074458)) else (if q < 46259640 then (q == 46142679) else (if q < 46476739 then (q == 46259640) else (q == 46476739))))) else (if q < 47148905 then (if q < 46695169 then (if q < 46670839 then (q == 46513013) else (q == 46670839)) else (if q < 46710350 then (q == 46695169) else (if q < 46821993 then (q == 46710350) else (q == 46821993)))) else (if q < 47434934 then (if q < 47260548 then (q == 47148905) else (q == 47260548)) else (if q < 47442704 then (q == 47434934) else (if q < 47479872 then (q == 47442704) else (q == 47479872)))))))) else (if q < 51243060 then (if q < 49344357 then (if q < 48455092 then (if q < 48158267 then (if q < 47722738 then (if q < 47707557 then (q == 47682620) else (q == 47707557)) else (if q < 48070826 then (q == 47722738) else (q == 48070826))) else (if q < 48182469 then (if q < 48161293 then (q == 48158267) else (q == 48161293)) else (if q < 48226631 then (q == 48182469) else (if q < 48285291 then (q == 48226631) else (q == 48285291))))) else (if q < 48905802 then (if q < 48596822 then (if q < 48492260 then (q == 48455092) else (q == 48492260)) else (if q < 48612487 then (q == 48596822) else (q == 48612487))) else (if q < 49130537 then (if q < 49083214 then (q == 48905802) else (q == 49083214)) else (if q < 49170655 then (q == 49130537) else (if q < 49341407 then (q == 49170655) else (q == 49341407)))))) else (if q < 50266278 then (if q < 49689729 then (if q < 49609210 then (if q < 49518743 then (q == 49344357) else (q == 49518743)) else (if q < 49674548 then (q == 49609210) else (q == 49674548))) else (if q < 49878072 then (if q < 49766429 then (q == 49689729) else (q == 49766429)) else (if q < 49918190 then (q == 49878072) else (if q < 50128284 then (q == 49918190) else (q == 50128284))))) else (if q < 50778817 then (if q < 50422083 then (if q < 50356745 then (q == 50266278) else (q == 50356745)) else (if q < 50459251 then (q == 50422083) else (if q < 50531131 then (q == 50459251) else (q == 50531131)))) else (if q < 51050205 then (if q < 50804505 then (q == 50778817) else (q == 50804505)) else (if q < 51137646 then (q == 51050205) else (if q < 51214346 then (q == 51137646) else (q == 51214346))))))) else (if q < 53900702 then (if q < 52323736 then (if q < 51576201 then (if q < 51338457 then (if q < 51278666 then (q == 51243060) else (q == 51278666)) else (if q < 51425216 then (q == 51338457) else (q == 51425216))) else (if q < 51961881 then (if q < 51885181 then (q == 51576201) else (q == 51885181)) else (if q < 52164981 then (q == 51961881) else (if q < 52226734 then (q == 52164981) else (q == 52226734))))) else (if q < 52888314 then (if q < 52446109 then (if q < 52437604 then (q == 52323736) else (q == 52437604)) else (if q < 52498122 then (q == 52446109) else (if q < 52745808 then (q == 52498122) else (q == 52745808)))) else (if q < 53245657 then (if q < 52974269 then (q == 52888314) else (q == 52974269)) else (if q < 53326869 then (q == 53245657) else (if q < 53860584 then (q == 53326869) else (q == 53860584)))))) else (if q < 56306248 then (if q < 54404595 then (if q < 54248790 then (if q < 54193725 then (q == 53900702) else (q == 54193725)) else (if q < 54339257 then (q == 54248790) else (q == 54339257))) else (if q < 55261178 then (if q < 54941260 then (q == 54404595) else (q == 54941260)) else (if q < 55867693 then (q == 55261178) else (if q < 55944393 then (q == 55867693) else (q == 55944393))))) else (if q < 60708025 then (if q < 56956781 then (if q < 56762681 then (q == 56306248) else (q == 56762681)) else (if q < 57228169 then (q == 56956781) else (if q < 58923772 then (q == 57228169) else (q == 58923772)))) else (if q < 62609678 then (if q < 62171123 then (q == 60708025) else (q == 62171123)) else (if q < 63531599 then (q == 62609678) else (if q < 65227202 then (q == 63531599) else (q == 65227202)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 239061468 41495506 hit4) (upCost.drop 0) 4 41782345 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 4) 4 65227202 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 5) 3 53817441 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 5) 2 41648245 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 4) 3 53817441 11409761 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 3 53817441 11409761 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 3 53817441 11409761
    (by decide) (by decide) down4Chunk1 down4Chunk2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 3) 4 65227202 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 4 65227202 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 4 65227202 0
    (by decide) (by decide) down4Chunk0 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 5) 3 54212527 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 5) 2 42043331 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 4) 3 54212527 11014675 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 3 54212527 11014675 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 3 54212527 11014675
    (by decide) (by decide) down4Chunk5 down4Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 4) 2 42802766 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 3) 3 54212527 11014675 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 3 54212527 11014675 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 3 54212527 11014675
    (by decide) (by decide) down4Chunk7 down4Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 2) 4 65227202 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 3) 4 65227202 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 3) 4 65227202 0
    (by decide) (by decide) down4Chunk4 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 5) 3 55034348 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 5) 2 42865152 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 4) 3 55034348 10192854 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 3 55034348 10192854 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 3 55034348 10192854
    (by decide) (by decide) down4Chunk11 down4Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 4) 2 43624587 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 3) 3 55034348 10192854 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 3 55034348 10192854 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 3 55034348 10192854
    (by decide) (by decide) down4Chunk13 down4Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 6) 2 44019673 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 6) 1 29805252 35421950 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 5) 2 44019673 21207529 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 44019673 21207529 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 44019673 21207529
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 5) 1 31850477 33376725 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 4) 2 44019673 21207529 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 2 44019673 21207529 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 2 44019673 21207529
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 4) 1 32609912 32617290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 3) 2 44019673 21207529 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 2 44019673 21207529 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 2 44019673 21207529
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 2) 3 55034348 10192854 = false := by
  change scan (hit4) (11014675 :: downCost.drop 3) 3 55034348 10192854 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 3) 3 55034348 10192854
    (by decide) (by decide) down4Chunk15 down4Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 1) 4 65227202 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 2) 4 65227202 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 2) 4 65227202 0
    (by decide) (by decide) down4Chunk10 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 6) 3 56348986 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 6) 2 42134565 23092637 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 5) 3 56348986 8878216 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 3 56348986 8878216 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 3 56348986 8878216
    (by decide) (by decide) down4Chunk25 down4Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 6) 2 44179790 21047412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 6) 1 29965369 35261833 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 5) 2 44179790 21047412 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 44179790 21047412 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 44179790 21047412
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 4) 3 56348986 8878216 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 3 56348986 8878216 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 3 56348986 8878216
    (by decide) (by decide) down4Chunk27 down4Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 14) 2 44939225 20287977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 14) 1 25706791 39520411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 13) 2 44939225 20287977 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 44939225 20287977 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 44939225 20287977
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 13) 1 26198244 39028958 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 12) 2 44939225 20287977 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 44939225 20287977 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 44939225 20287977
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 12) 1 26743580 38483622 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 11) 2 44939225 20287977 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 44939225 20287977 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 44939225 20287977
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 11) 1 26937986 38289216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 10) 2 44939225 20287977 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 44939225 20287977 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 44939225 20287977
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 10) 1 28011237 37215965 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 9) 2 44939225 20287977 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 44939225 20287977 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 44939225 20287977
    (by decide) (by decide) down4Chunk40 down4Chunk41

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 9) 1 28247173 36980029 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 8) 2 44939225 20287977 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 44939225 20287977 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 44939225 20287977
    (by decide) (by decide) down4Chunk42 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 8) 1 28741550 36485652 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 7) 2 44939225 20287977 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 44939225 20287977 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 44939225 20287977
    (by decide) (by decide) down4Chunk44 down4Chunk45

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 7) 1 29000303 36226899 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 6) 2 44939225 20287977 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 44939225 20287977 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 44939225 20287977
    (by decide) (by decide) down4Chunk46 down4Chunk47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 6) 1 30724804 34502398 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 5) 2 44939225 20287977 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 44939225 20287977 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 44939225 20287977
    (by decide) (by decide) down4Chunk48 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 5) 1 32770029 32457173 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 4) 2 44939225 20287977 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 2 44939225 20287977 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 2 44939225 20287977
    (by decide) (by decide) down4Chunk50 down4Chunk51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 3) 3 56348986 8878216 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 3 56348986 8878216 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 3 56348986 8878216
    (by decide) (by decide) down4Chunk31 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 15) 2 45334311 19892891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 15) 1 25802358 39424844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 14) 2 45334311 19892891 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 45334311 19892891 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 45334311 19892891
    (by decide) (by decide) down4Chunk54 down4Chunk55

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 14) 1 26101877 39125325 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 13) 2 45334311 19892891 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 45334311 19892891 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 45334311 19892891
    (by decide) (by decide) down4Chunk56 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 13) 1 26593330 38633872 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 12) 2 45334311 19892891 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 45334311 19892891 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 45334311 19892891
    (by decide) (by decide) down4Chunk58 down4Chunk59

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 12) 1 27138666 38088536 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 11) 2 45334311 19892891 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 45334311 19892891 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 45334311 19892891
    (by decide) (by decide) down4Chunk60 down4Chunk61

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 11) 1 27333072 37894130 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 10) 2 45334311 19892891 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 45334311 19892891 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 45334311 19892891
    (by decide) (by decide) down4Chunk62 down4Chunk63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 10) 1 28406323 36820879 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 9) 2 45334311 19892891 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 45334311 19892891 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 45334311 19892891
    (by decide) (by decide) down4Chunk64 down4Chunk65

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 9) 1 28642259 36584943 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 8) 2 45334311 19892891 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 45334311 19892891 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 45334311 19892891
    (by decide) (by decide) down4Chunk66 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 8) 1 29136636 36090566 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 7) 2 45334311 19892891 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 45334311 19892891 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 45334311 19892891
    (by decide) (by decide) down4Chunk68 down4Chunk69

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 7) 1 29395389 35831813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 6) 2 45334311 19892891 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 45334311 19892891 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 45334311 19892891
    (by decide) (by decide) down4Chunk70 down4Chunk71

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 6) 1 31119890 34107312 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 5) 2 45334311 19892891 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 45334311 19892891 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 45334311 19892891
    (by decide) (by decide) down4Chunk72 down4Chunk73

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 5) 1 33165115 32062087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 4) 2 45334311 19892891 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 2 45334311 19892891 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 2 45334311 19892891
    (by decide) (by decide) down4Chunk74 down4Chunk75

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 4) 1 33924550 31302652 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 3) 2 45334311 19892891 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 2 45334311 19892891 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 2 45334311 19892891
    (by decide) (by decide) down4Chunk76 down4Chunk77

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 2) 3 56348986 8878216 = false := by
  change scan (hit4) (11014675 :: downCost.drop 3) 3 56348986 8878216 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 3) 3 56348986 8878216
    (by decide) (by decide) down4Chunk53 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 15) 2 46156132 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 15) 1 26624179 38603023 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 14) 2 46156132 19071070 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 46156132 19071070 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 46156132 19071070
    (by decide) (by decide) down4Chunk80 down4Chunk81

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 14) 1 26923698 38303504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 13) 2 46156132 19071070 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 46156132 19071070 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 46156132 19071070
    (by decide) (by decide) down4Chunk82 down4Chunk83

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 13) 1 27415151 37812051 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 12) 2 46156132 19071070 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 46156132 19071070 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 46156132 19071070
    (by decide) (by decide) down4Chunk84 down4Chunk85

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 12) 1 27960487 37266715 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 11) 2 46156132 19071070 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 46156132 19071070 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 46156132 19071070
    (by decide) (by decide) down4Chunk86 down4Chunk87

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 11) 1 28154893 37072309 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 10) 2 46156132 19071070 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 46156132 19071070 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 46156132 19071070
    (by decide) (by decide) down4Chunk88 down4Chunk89

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 10) 1 29228144 35999058 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 9) 2 46156132 19071070 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 46156132 19071070 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 46156132 19071070
    (by decide) (by decide) down4Chunk90 down4Chunk91

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 9) 1 29464080 35763122 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 8) 2 46156132 19071070 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 46156132 19071070 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 46156132 19071070
    (by decide) (by decide) down4Chunk92 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 8) 1 29958457 35268745 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 7) 2 46156132 19071070 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 46156132 19071070 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 46156132 19071070
    (by decide) (by decide) down4Chunk94 down4Chunk95

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 7) 1 30217210 35009992 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 6) 2 46156132 19071070 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 46156132 19071070 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 46156132 19071070
    (by decide) (by decide) down4Chunk96 down4Chunk97

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 6) 1 31941711 33285491 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 5) 2 46156132 19071070 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 46156132 19071070 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 46156132 19071070
    (by decide) (by decide) down4Chunk98 down4Chunk99

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 5) 1 33986936 31240266 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 4) 2 46156132 19071070 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 2 46156132 19071070 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 2 46156132 19071070
    (by decide) (by decide) down4Chunk100 down4Chunk101

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 4) 1 34746371 30480831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 3) 2 46156132 19071070 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 2 46156132 19071070 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 2 46156132 19071070
    (by decide) (by decide) down4Chunk102 down4Chunk103

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 3) 1 35141457 30085745 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 2) 2 46156132 19071070 = false := by
  change scan (hit4) (11014675 :: downCost.drop 3) 2 46156132 19071070 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 3) 2 46156132 19071070
    (by decide) (by decide) down4Chunk104 down4Chunk105

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 1) 3 56348986 8878216 = false := by
  change scan (hit4) (10192854 :: downCost.drop 2) 3 56348986 8878216 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 2) 3 56348986 8878216
    (by decide) (by decide) down4Chunk79 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 4 65227202 0 = false := by
  change scan (hit4) (8878216 :: downCost.drop 1) 4 65227202 0 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 1) 4 65227202 0
    (by decide) (by decide) down4Chunk24 down4Chunk107

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239061468 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239061468 83277851 4 4 41495506 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([8878216,10192854,11014675,11409761] : List ℕ).toFinset downCost.toFinset 4 11409761 41495506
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H4 := SparseExchangePoints.answer
