import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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



private def downCost : List ℕ := [8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 251831445+95190038 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 26113124 then (if q < 20976213 then (if q < 19043926 then (if q < 18105536 then (if q < 17688915 then (if q < 17469644 then (if q < 17370547 then (if q < 17358001 then (if q < 17351810 then (q == 17321031) else (q == 17351810)) else (if q < 17360942 then (q == 17358001) else (q == 17360942))) else (if q < 17410076 then (if q < 17402539 then (q == 17370547) else (q == 17402539)) else (if q < 17438741 then (q == 17410076) else (if q < 17460454 then (q == 17438741) else (q == 17460454))))) else (if q < 17569735 then (if q < 17521719 then (if q < 17481840 then (q == 17469644) else (q == 17481840)) else (if q < 17550384 then (q == 17521719) else (q == 17550384))) else (if q < 17586462 then (if q < 17577272 then (q == 17569735) else (q == 17577272)) else (if q < 17604404 then (q == 17586462) else (if q < 17667202 then (q == 17604404) else (q == 17667202)))))) else (if q < 17921613 then (if q < 17775005 then (if q < 17725885 then (if q < 17721183 then (q == 17688915) else (q == 17721183)) else (if q < 17774502 then (q == 17725885) else (q == 17774502))) else (if q < 17842703 then (if q < 17803174 then (q == 17775005) else (q == 17803174)) else (if q < 17870884 then (q == 17842703) else (if q < 17886145 then (q == 17870884) else (q == 17886145))))) else (if q < 18037248 then (if q < 18019446 then (if q < 17996834 then (q == 17921613) else (q == 17996834)) else (if q < 18022056 then (q == 18019446) else (q == 18022056))) else (if q < 18040150 then (if q < 18039933 then (q == 18037248) else (q == 18039933)) else (if q < 18040793 then (q == 18040150) else (if q < 18099345 then (q == 18040793) else (q == 18099345))))))) else (if q < 18543428 then (if q < 18354240 then (if q < 18157611 then (if q < 18136315 then (if q < 18108477 then (q == 18105536) else (q == 18108477)) else (if q < 18150074 then (q == 18136315) else (q == 18150074))) else (if q < 18209956 then (if q < 18207346 then (q == 18157611) else (q == 18207346)) else (if q < 18229375 then (q == 18209956) else (if q < 18279276 then (q == 18229375) else (q == 18279276))))) else (if q < 18472777 then (if q < 18370389 then (if q < 18361777 then (q == 18354240) else (q == 18361777)) else (if q < 18451129 then (q == 18370389) else (q == 18451129))) else (if q < 18491618 then (if q < 18473420 then (q == 18472777) else (q == 18473420)) else (if q < 18494228 then (q == 18491618) else (if q < 18540487 then (q == 18494228) else (q == 18540487)))))) else (if q < 18883850 then (if q < 18786890 then (if q < 18652130 then (if q < 18590238 then (q == 18543428) else (q == 18590238)) else (if q < 18768948 then (q == 18652130) else (q == 18768948))) else (if q < 18787685 then (if q < 18787468 then (q == 18786890) else (q == 18787468)) else (if q < 18790295 then (q == 18787685) else (if q < 18818464 then (q == 18790295) else (q == 18818464))))) else (if q < 18958980 then (if q < 18908371 then (if q < 18886658 then (q == 18883850) else (q == 18886658)) else (if q < 18957491 then (q == 18908371) else (q == 18957491))) else (if q < 19009222 then (if q < 18985660 then (q == 18958980) else (q == 18985660)) else (if q < 19025189 then (q == 19009222) else (if q < 19036389 then (q == 19025189) else (q == 19036389)))))))) else (if q < 19896436 then (if q < 19461762 then (if q < 19241763 then (if q < 19179320 then (if q < 19052538 then (if q < 19052321 then (q == 19043926) else (q == 19052321)) else (if q < 19117924 then (q == 19052538) else (q == 19117924))) else (if q < 19220312 then (if q < 19219734 then (q == 19179320) else (q == 19219734)) else (if q < 19222419 then (q == 19220312) else (if q < 19222922 then (q == 19222419) else (q == 19222922))))) else (if q < 19369530 then (if q < 19290963 then (if q < 19288022 then (q == 19241763) else (q == 19288022)) else (if q < 19318801 then (q == 19290963) else (q == 19318801))) else (if q < 19377067 then (if q < 19374165 then (q == 19369530) else (q == 19374165)) else (if q < 19444751 then (q == 19377067) else (if q < 19454356 then (q == 19444751) else (q == 19454356)))))) else (if q < 19605528 then (if q < 19544263 then (if q < 19488710 then (if q < 19485165 then (q == 19461762) else (q == 19485165)) else (if q < 19536726 then (q == 19488710) else (q == 19536726))) else (if q < 19553453 then (if q < 19552875 then (q == 19544263) else (q == 19552875)) else (if q < 19565999 then (q == 19553453) else (if q < 19571395 then (q == 19565999) else (q == 19571395))))) else (if q < 19772724 then (if q < 19655263 then (if q < 19634193 then (q == 19605528) else (q == 19634193)) else (if q < 19655906 then (q == 19655263) else (q == 19655906))) else (if q < 19800073 then (if q < 19799856 then (q == 19772724) else (q == 19799856)) else (if q < 19809694 then (q == 19800073) else (if q < 19886983 then (q == 19809694) else (q == 19886983))))))) else (if q < 20402798 then (if q < 20191708 then (if q < 20056314 then (if q < 19969954 then (if q < 19899046 then (q == 19896436) else (q == 19899046)) else (if q < 20004239 then (q == 19969954) else (q == 20004239))) else (if q < 20117065 then (if q < 20066336 then (q == 20056314) else (q == 20066336)) else (if q < 20121057 then (q == 20117065) else (if q < 20124602 then (q == 20121057) else (q == 20124602))))) else (if q < 20235602 then (if q < 20232700 then (if q < 20192286 then (q == 20191708) else (q == 20192286)) else (if q < 20234807 then (q == 20232700) else (q == 20234807))) else (if q < 20300410 then (if q < 20253544 then (q == 20235602) else (q == 20253544)) else (if q < 20386845 then (q == 20300410) else (if q < 20389455 then (q == 20386845) else (q == 20389455)))))) else (if q < 20646581 then (if q < 20491843 then (if q < 20457139 then (if q < 20405408 then (q == 20402798) else (q == 20405408)) else (if q < 20466744 then (q == 20457139) else (q == 20466744))) else (if q < 20557229 then (if q < 20556651 then (q == 20491843) else (q == 20556651)) else (if q < 20565841 then (q == 20557229) else (if q < 20627237 then (q == 20565841) else (q == 20627237))))) else (if q < 20753881 then (if q < 20686171 then (if q < 20667651 then (q == 20646581) else (q == 20667651)) else (if q < 20735939 then (q == 20686171) else (q == 20735939))) else (if q < 20822082 then (if q < 20819472 then (q == 20753881) else (q == 20819472)) else (if q < 20899371 then (q == 20822082) else (if q < 20902273 then (q == 20899371) else (q == 20902273))))))))) else (if q < 23349741 then (if q < 22081857 then (if q < 21568974 then (if q < 21186725 then (if q < 21019529 then (if q < 20992180 then (if q < 20982342 then (q == 20976213) else (q == 20982342)) else (if q < 21019312 then (q == 20992180) else (q == 21019312))) else (if q < 21120198 then (if q < 21069469 then (q == 21019529) else (q == 21069469)) else (if q < 21136347 then (q == 21120198) else (if q < 21136990 then (q == 21136347) else (q == 21136990))))) else (if q < 21303543 then (if q < 21239378 then (if q < 21204674 then (q == 21186725) else (q == 21204674)) else (if q < 21247990 then (q == 21239378) else (q == 21247990))) else (if q < 21415186 then (if q < 21374772 then (q == 21303543) else (q == 21374772)) else (if q < 21452156 then (q == 21415186) else (if q < 21504231 then (q == 21452156) else (q == 21504231)))))) else (if q < 21766847 then (if q < 21649808 then (if q < 21572519 then (if q < 21569617 then (q == 21568974) else (q == 21569617)) else (if q < 21639625 then (q == 21572519) else (q == 21639625))) else (if q < 21701461 then (if q < 21658362 then (q == 21649808) else (q == 21658362)) else (if q < 21739715 then (q == 21701461) else (if q < 21748327 then (q == 21739715) else (q == 21748327))))) else (if q < 21883882 then (if q < 21834762 then (if q < 21767064 then (q == 21766847) else (q == 21767064)) else (if q < 21868657 then (q == 21834762) else (q == 21868657))) else (if q < 22001958 then (if q < 21914661 then (q == 21883882) else (q == 21914661)) else (if q < 22004568 then (q == 22001958) else (if q < 22023305 then (q == 22004568) else (q == 22023305))))))) else (if q < 22634642 then (if q < 22316509 then (if q < 22140123 then (if q < 22090989 then (if q < 22088048 then (q == 22081857) else (q == 22088048)) else (if q < 22132586 then (q == 22090989) else (q == 22132586))) else (if q < 22199691 then (if q < 22158699 then (q == 22140123) else (q == 22158699)) else (if q < 22201798 then (q == 22199691) else (if q < 22251766 then (q == 22201798) else (q == 22251766))))) else (if q < 22433735 then (if q < 22387160 then (if q < 22337353 then (q == 22316509) else (q == 22337353)) else (if q < 22424130 then (q == 22387160) else (q == 22424130))) else (if q < 22581398 then (if q < 22448996 then (q == 22433735) else (q == 22448996)) else (if q < 22582297 then (q == 22581398) else (if q < 22584907 then (q == 22582297) else (q == 22584907)))))) else (if q < 23100436 then (if q < 22769980 then (if q < 22751460 then (if q < 22662196 then (q == 22634642) else (q == 22662196)) else (if q < 22752103 then (q == 22751460) else (q == 22752103))) else (if q < 22772807 then (if q < 22770197 then (q == 22769980) else (q == 22770197)) else (if q < 22866362 then (q == 22772807) else (if q < 22949333 then (q == 22866362) else (q == 22949333))))) else (if q < 23214981 then (if q < 23106279 then (if q < 23103338 then (q == 23100436) else (q == 23103338)) else (if q < 23171665 then (q == 23106279) else (q == 23171665))) else (if q < 23273475 then (if q < 23270534 then (q == 23214981) else (q == 23270534)) else (if q < 23330900 then (q == 23273475) else (if q < 23331799 then (q == 23330900) else (q == 23331799)))))))) else (if q < 24657670 then (if q < 24024613 then (if q < 23742171 then (if q < 23520342 then (if q < 23471222 then (if q < 23382177 then (q == 23349741) else (q == 23382177)) else (if q < 23498995 then (q == 23471222) else (q == 23498995))) else (if q < 23548511 then (if q < 23535965 then (q == 23520342) else (q == 23535965)) else (if q < 23588040 then (q == 23548511) else (if q < 23606616 then (q == 23588040) else (q == 23606616))))) else (if q < 23785270 then (if q < 23782368 then (if q < 23763884 then (q == 23742171) else (q == 23763884)) else (if q < 23782585 then (q == 23782368) else (q == 23782585))) else (if q < 23853814 then (if q < 23850873 then (q == 23785270) else (q == 23850873)) else (if q < 23881652 then (q == 23853814) else (if q < 23952466 then (q == 23881652) else (q == 23952466)))))) else (if q < 24218757 then (if q < 24099577 then (if q < 24048848 then (if q < 24029315 then (q == 24024613) else (q == 24029315)) else (if q < 24078435 then (q == 24048848) else (q == 24078435))) else (if q < 24115726 then (if q < 24107114 then (q == 24099577) else (q == 24107114)) else (if q < 24174798 then (q == 24115726) else (if q < 24218114 then (q == 24174798) else (q == 24218114))))) else (if q < 24354151 then (if q < 24283500 then (if q < 24282922 then (q == 24218757) else (q == 24282922)) else (if q < 24335575 then (q == 24283500) else (q == 24335575))) else (if q < 24532805 then (if q < 24513386 then (q == 24354151) else (q == 24513386)) else (if q < 24548353 then (q == 24532805) else (if q < 24629187 then (q == 24548353) else (q == 24629187))))))) else (if q < 25298790 then (if q < 24968259 then (if q < 24776850 then (if q < 24718451 then (if q < 24665207 then (q == 24657670) else (q == 24665207)) else (if q < 24754559 then (q == 24718451) else (q == 24754559))) else (if q < 24863261 then (if q < 24797658 then (q == 24776850) else (q == 24797658)) else (if q < 24964854 then (q == 24863261) else (if q < 24965649 then (q == 24964854) else (q == 24965649))))) else (if q < 25211801 then (if q < 25187186 then (if q < 25119502 then (q == 24968259) else (q == 25119502)) else (if q < 25190088 then (q == 25187186) else (q == 25190088))) else (if q < 25260921 then (if q < 25230502 then (q == 25211801) else (q == 25230502)) else (if q < 25295888 then (q == 25260921) else (if q < 25297891 then (q == 25295888) else (q == 25297891)))))) else (if q < 25730839 then (if q < 25526352 then (if q < 25357284 then (if q < 25316732 then (q == 25298790) else (q == 25316732)) else (if q < 25465986 then (q == 25357284) else (q == 25465986))) else (if q < 25555031 then (if q < 25545193 then (q == 25526352) else (q == 25545193)) else (if q < 25632320 then (q == 25555031) else (if q < 25677595 then (q == 25632320) else (q == 25677595))))) else (if q < 25866394 then (if q < 25749576 then (if q < 25749359 then (q == 25730839) else (q == 25749359)) else (if q < 25840156 then (q == 25749576) else (if q < 25847693 then (q == 25840156) else (q == 25847693)))) else (if q < 25959336 then (if q < 25937623 then (q == 25866394) else (q == 25937623)) else (if q < 25978037 then (q == 25959336) else (if q < 26045426 then (q == 25978037) else (q == 26045426)))))))))) else (if q < 33822550 then (if q < 29774652 then (if q < 27873047 then (if q < 26931845 then (if q < 26480377 then (if q < 26310279 then (if q < 26302566 then (if q < 26202476 then (q == 26113124) else (q == 26202476)) else (if q < 26307669 then (q == 26302566) else (q == 26307669))) else (if q < 26369672 then (if q < 26311178 then (q == 26310279) else (q == 26311178)) else (if q < 26431508 then (q == 26369672) else (if q < 26478374 then (q == 26431508) else (q == 26478374))))) else (if q < 26708838 then (if q < 26567419 then (if q < 26564809 then (q == 26480377) else (q == 26564809)) else (if q < 26644708 then (q == 26567419) else (q == 26644708))) else (if q < 26764649 then (if q < 26721550 then (q == 26708838) else (q == 26721550)) else (if q < 26860081 then (q == 26764649) else (if q < 26860659 then (q == 26860081) else (q == 26860659)))))) else (if q < 27314954 then (if q < 27154177 then (if q < 27057814 then (if q < 26950011 then (q == 26931845) else (q == 26950011)) else (if q < 27125512 then (q == 27057814) else (q == 27125512))) else (if q < 27227912 then (if q < 27197493 then (q == 27154177) else (q == 27197493)) else (if q < 27295610 then (q == 27227912) else (if q < 27314311 then (q == 27295610) else (q == 27314311))))) else (if q < 27512184 then (if q < 27492765 then (if q < 27490155 then (q == 27314954) else (q == 27490155)) else (if q < 27493343 then (q == 27492765) else (q == 27493343))) else (if q < 27755586 then (if q < 27644586 then (q == 27512184) else (q == 27644586)) else (if q < 27833385 then (q == 27755586) else (if q < 27836326 then (q == 27833385) else (q == 27836326))))))) else (if q < 28827072 then (if q < 28336663 then (if q < 28061846 then (if q < 28043145 then (if q < 27945028 then (q == 27873047) else (q == 27945028)) else (if q < 28060947 then (q == 28043145) else (q == 28060947))) else (if q < 28240300 then (if q < 28169467 then (q == 28061846) else (q == 28169467)) else (if q < 28307998 then (q == 28240300) else (if q < 28326735 then (q == 28307998) else (q == 28326735))))) else (if q < 28505731 then (if q < 28394088 then (if q < 28391478 then (q == 28336663) else (q == 28391478)) else (if q < 28503121 then (q == 28394088) else (q == 28503121))) else (if q < 28611699 then (if q < 28515317 then (q == 28505731) else (q == 28515317)) else (if q < 28675829 then (q == 28611699) else (if q < 28759362 then (q == 28675829) else (q == 28759362)))))) else (if q < 29243433 then (if q < 29055533 then (if q < 28917002 then (if q < 28845773 then (q == 28827072) else (q == 28845773)) else (if q < 28938072 then (q == 28917002) else (q == 28938072))) else (if q < 29092503 then (if q < 29076237 then (q == 29055533) else (q == 29076237)) else (if q < 29141623 then (q == 29092503) else (if q < 29169792 then (q == 29141623) else (q == 29169792))))) else (if q < 29527705 then (if q < 29403866 then (if q < 29281302 then (q == 29243433) else (q == 29281302)) else (if q < 29508864 then (q == 29403866) else (q == 29508864))) else (if q < 29576574 then (if q < 29573964 then (q == 29527705) else (q == 29573964)) else (if q < 29685607 then (q == 29576574) else (if q < 29688217 then (q == 29685607) else (q == 29688217)))))))) else (if q < 31769416 then (if q < 30589540 then (if q < 30274989 then (if q < 29920135 then (if q < 29839395 then (if q < 29823772 then (q == 29774652) else (q == 29823772)) else (if q < 29840038 then (q == 29839395) else (q == 29840038))) else (if q < 30027938 then (if q < 29941848 then (q == 29920135) else (q == 29941848)) else (if q < 30028837 then (q == 30027938) else (if q < 30256399 then (q == 30028837) else (q == 30256399))))) else (if q < 30403007 then (if q < 30324109 then (if q < 30293690 then (q == 30274989) else (q == 30293690)) else (if q < 30352278 then (q == 30324109) else (q == 30352278))) else (if q < 30522187 then (if q < 30410544 then (q == 30403007) else (q == 30410544)) else (if q < 30586352 then (q == 30522187) else (if q < 30586930 then (q == 30586352) else (q == 30586930)))))) else (if q < 31043228 then (if q < 30932523 then (if q < 30843171 then (if q < 30691350 then (q == 30589540) else (q == 30691350)) else (if q < 30851783 then (q == 30843171) else (q == 30851783))) else (if q < 31022524 then (if q < 31021881 then (q == 30932523) else (q == 31021881)) else (if q < 31040326 then (q == 31022524) else (if q < 31041225 then (q == 31040326) else (q == 31041225))))) else (if q < 31422932 then (if q < 31271689 then (if q < 31210424 then (q == 31043228) else (q == 31210424)) else (if q < 31370857 then (q == 31271689) else (q == 31370857))) else (if q < 31475855 then (if q < 31438885 then (q == 31422932) else (q == 31438885)) else (if q < 31494696 then (q == 31475855) else (if q < 31599318 then (q == 31494696) else (q == 31599318))))))) else (if q < 32803151 then (if q < 32055616 then (if q < 31858461 then (if q < 31790763 then (if q < 31772026 then (q == 31769416) else (q == 31772026)) else (if q < 31855559 then (q == 31790763) else (q == 31855559))) else (if q < 32034269 then (if q < 32025657 then (q == 31858461) else (q == 32025657)) else (if q < 32052789 then (q == 32034269) else (if q < 32053006 then (q == 32052789) else (q == 32053006))))) else (if q < 32488243 then (if q < 32223390 then (if q < 32222812 then (q == 32055616) else (q == 32222812)) else (if q < 32485633 then (q == 32223390) else (q == 32485633))) else (if q < 32605996 then (if q < 32553343 then (q == 32488243) else (q == 32553343)) else (if q < 32658341 then (q == 32605996) else (if q < 32781804 then (q == 32658341) else (q == 32781804)))))) else (if q < 33389923 then (if q < 33038045 then (if q < 32870849 then (if q < 32818774 then (q == 32803151) else (q == 32818774)) else (if q < 32899514 then (q == 32870849) else (q == 32899514))) else (if q < 33235275 then (if q < 33124135 then (q == 33038045) else (q == 33124135)) else (if q < 33235778 then (q == 33235275) else (if q < 33238680 then (q == 33235778) else (q == 33238680))))) else (if q < 33566309 then (if q < 33457607 then (if q < 33405876 then (q == 33389923) else (q == 33405876)) else (if q < 33500923 then (q == 33457607) else (q == 33500923))) else (if q < 33668119 then (if q < 33618384 then (q == 33566309) else (q == 33618384)) else (if q < 33670729 then (q == 33668119) else (if q < 33806284 then (q == 33670729) else (q == 33806284))))))))) else (if q < 41308466 then (if q < 37221192 then (if q < 35254201 then (if q < 34569442 then (if q < 34248458 then (if q < 34136815 then (if q < 34001260 then (q == 33822550) else (q == 34001260)) else (if q < 34139425 then (q == 34136815) else (q == 34139425))) else (if q < 34306621 then (if q < 34251068 then (q == 34248458) else (q == 34251068)) else (if q < 34418264 then (q == 34306621) else (if q < 34504699 then (q == 34418264) else (q == 34504699))))) else (if q < 34837840 then (if q < 34640093 then (if q < 34572052 then (q == 34569442) else (q == 34572052)) else (if q < 34748795 then (q == 34640093) else (q == 34748795))) else (if q < 34915129 then (if q < 34886960 then (q == 34837840) else (q == 34886960)) else (if q < 35005036 then (q == 34915129) else (if q < 35149203 then (q == 35005036) else (q == 35149203)))))) else (if q < 36331368 then (if q < 35585375 then (if q < 35581830 then (if q < 35319587 then (q == 35254201) else (q == 35319587)) else (if q < 35584732 then (q == 35581830) else (q == 35584732))) else (if q < 35754538 then (if q < 35751928 then (q == 35585375) else (q == 35751928)) else (if q < 35773275 then (q == 35754538) else (if q < 36001736 then (q == 35773275) else (q == 36001736))))) else (if q < 36588508 then (if q < 36334877 then (if q < 36332267 then (q == 36331368) else (q == 36332267)) else (if q < 36502073 then (q == 36334877) else (q == 36502073))) else (if q < 36764316 then (if q < 36597120 then (q == 36588508) else (q == 36597120)) else (if q < 36785663 then (q == 36764316) else (if q < 37116194 then (q == 36785663) else (q == 37116194))))))) else (if q < 38981115 then (if q < 38230970 then (if q < 37548821 then (if q < 37344655 then (if q < 37343756 then (q == 37221192) else (q == 37343756)) else (if q < 37513854 then (q == 37344655) else (q == 37513854))) else (if q < 37779285 then (if q < 37600896 then (q == 37548821) else (q == 37600896)) else (if q < 37798126 then (q == 37779285) else (if q < 37968727 then (q == 37798126) else (q == 37968727))))) else (if q < 38564111 then (if q < 38526242 then (if q < 38233580 then (q == 38230970) else (q == 38233580)) else (if q < 38526820 then (q == 38526242) else (q == 38526820))) else (if q < 38791673 then (if q < 38731307 then (q == 38564111) else (q == 38731307)) else (if q < 38869472 then (q == 38791673) else (if q < 38961771 then (q == 38869472) else (q == 38961771)))))) else (if q < 40125980 then (if q < 39427565 then (if q < 39310747 then (if q < 39202944 then (q == 38981115) else (q == 39202944)) else (if q < 39311646 then (q == 39310747) else (q == 39311646))) else (if q < 39567887 then (if q < 39539208 then (q == 39427565) else (q == 39539208)) else (if q < 39709306 then (q == 39567887) else (if q < 39974159 then (q == 39709306) else (q == 39974159))))) else (if q < 40610051 then (if q < 40317389 then (if q < 40314779 then (q == 40125980) else (q == 40314779)) else (if q < 40493233 then (q == 40317389) else (q == 40493233))) else (if q < 40758664 then (if q < 40721694 then (q == 40610051) else (q == 40721694)) else (if q < 40875482 then (q == 40758664) else (if q < 41064924 then (q == 40875482) else (q == 41064924)))))))) else (if q < 45784882 then (if q < 43589430 then (if q < 42509332 then (if q < 41623017 then (if q < 41394556 then (if q < 41327167 then (q == 41308466) else (q == 41327167)) else (if q < 41506199 then (q == 41394556) else (q == 41506199))) else (if q < 42057968 then (if q < 41941150 then (q == 41623017) else (q == 41941150)) else (if q < 42076705 then (q == 42057968) else (if q < 42406944 then (q == 42076705) else (q == 42406944))))) else (if q < 42842473 then (if q < 42688685 then (if q < 42577042 then (q == 42509332) else (q == 42577042)) else (if q < 42805503 then (q == 42688685) else (q == 42805503))) else (if q < 43294158 then (if q < 43089093 then (q == 42842473) else (q == 43089093)) else (if q < 43521720 then (q == 43294158) else (if q < 43524622 then (q == 43521720) else (q == 43524622)))))) else (if q < 44704206 then (if q < 43854861 then (if q < 43691818 then (if q < 43590008 then (q == 43589430) else (q == 43590008)) else (if q < 43852251 then (q == 43691818) else (q == 43852251))) else (if q < 44272157 then (if q < 44024959 then (q == 43854861) else (q == 44024959)) else (if q < 44537010 then (q == 44272157) else (if q < 44602396 then (q == 44537010) else (q == 44602396))))) else (if q < 45056084 then (if q < 45034737 then (if q < 44772494 then (q == 44704206) else (q == 44772494)) else (if q < 45037347 then (q == 45034737) else (q == 45037347))) else (if q < 45284545 then (if q < 45172902 then (q == 45056084) else (q == 45172902)) else (if q < 45488711 then (q == 45284545) else (if q < 45605529 then (q == 45488711) else (q == 45605529))))))) else (if q < 49600198 then (if q < 47572520 then (if q < 46671197 then (if q < 46504001 then (if q < 45871317 then (q == 45784882) else (q == 45871317)) else (if q < 46620819 then (q == 46504001) else (q == 46620819))) else (if q < 47139893 then (if q < 46788015 then (q == 46671197) else (q == 46788015)) else (if q < 47251536 then (q == 47139893) else (if q < 47368354 then (q == 47251536) else (q == 47368354))))) else (if q < 48587810 then (if q < 48254669 then (if q < 48152281 then (q == 47572520) else (q == 48152281)) else (if q < 48584908 then (q == 48254669) else (q == 48584908))) else (if q < 49267057 then (if q < 48755006 then (q == 48587810) else (q == 48755006)) else (if q < 49335345 then (q == 49267057) else (if q < 49597588 then (q == 49335345) else (q == 49597588)))))) else (if q < 54330245 then (if q < 51350866 then (if q < 50347733 then (if q < 49767394 then (q == 49600198) else (q == 49767394)) else (if q < 51234048 then (q == 50347733) else (q == 51234048))) else (if q < 52974627 then (if q < 51792141 then (q == 51350866) else (q == 51792141)) else (if q < 53317857 then (q == 52974627) else (if q < 53875950 then (q == 53317857) else (q == 53875950))))) else (if q < 57537478 then (if q < 55058436 then (if q < 54888338 then (q == 54330245) else (q == 54888338)) else (if q < 56070824 then (q == 55058436) else (if q < 56855329 then (q == 56070824) else (q == 56855329)))) else (if q < 59621287 then (if q < 58037815 then (q == 57537478) else (q == 58037815)) else (if q < 60633675 then (q == 59621287) else (if q < 62600666 then (q == 60633675) else (q == 62600666)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 251831445 17295624 hit5) (upCost.drop 0) 5 77894414 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 16) 2 62600666 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 16) 1 43068713 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 15) 2 62600666 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 62600666 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 62600666 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 15) 1 43368232 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 14) 2 62600666 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 62600666 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 62600666 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 14) 1 43859685 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 13) 2 62600666 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 2 62600666 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 2 62600666 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 13) 1 44405021 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 12) 2 62600666 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 13) 2 62600666 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 13) 2 62600666 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 12) 1 44599427 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 11) 2 62600666 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 12) 2 62600666 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 12) 2 62600666 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 11) 1 45672678 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 10) 2 62600666 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 11) 2 62600666 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 11) 2 62600666 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 10) 1 45908614 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 9) 2 62600666 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 10) 2 62600666 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 10) 2 62600666 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 9) 1 46402991 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 8) 2 62600666 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 9) 2 62600666 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 9) 2 62600666 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 8) 1 46661744 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 7) 2 62600666 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 8) 2 62600666 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 8) 2 62600666 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 7) 1 48386245 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 6) 2 62600666 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 7) 2 62600666 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 7) 2 62600666 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 6) 1 50431470 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 5) 2 62600666 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 6) 2 62600666 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 6) 2 62600666 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 5) 1 51190905 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 4) 2 62600666 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 5) 2 62600666 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 5) 2 62600666 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 4) 1 51585991 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 3) 2 62600666 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 4) 2 62600666 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 4) 2 62600666 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 3) 1 52407812 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 2) 2 62600666 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 3) 2 62600666 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 3) 2 62600666 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 2) 1 53722450 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 1) 2 62600666 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 2) 2 62600666 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 2) 2 62600666 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 1) 1 54183258 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 2 62600666 0 = false := by
  change scan (hit5) (8417408 :: downCost.drop 1) 2 62600666 0 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 1) 2 62600666 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 251831445 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 251831445 95190038 2 5 17295624 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([8417408,8878216] : List ℕ).toFinset downCost.toFinset 2 8878216 17295624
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := SparseExchangePoints.answer
