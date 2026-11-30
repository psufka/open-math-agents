import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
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



private def downCost : List ℕ := [5935227,8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 243357760+78981559 := by decide +kernel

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
private def hit3 (q : ℕ) : Bool := (if q < 27226380 then (if q < 19990917 then (if q < 17008786 then (if q < 15657251 then (if q < 15058278 then (if q < 14776997 then (if q < 14536624 then (if q < 14460445 then (if q < 14371129 then (if q < 14362624 then (q == 14359863) else (q == 14362624)) else (if q < 14443856 then (q == 14371129) else (if q < 14446466 then (q == 14443856) else (q == 14446466)))) else (if q < 14491040 then (if q < 14486887 then (q == 14460445) else (q == 14486887)) else (if q < 14502720 then (q == 14491040) else (if q < 14507959 then (q == 14502720) else (q == 14507959))))) else (if q < 14580009 then (if q < 14564344 then (if q < 14541730 then (q == 14536624) else (q == 14541730)) else (if q < 14572898 then (q == 14564344) else (if q < 14579723 then (q == 14572898) else (q == 14579723)))) else (if q < 14668295 then (if q < 14591409 then (q == 14580009) else (if q < 14608504 then (q == 14591409) else (q == 14608504))) else (if q < 14681600 then (q == 14668295) else (if q < 14755054 then (q == 14681600) else (q == 14755054)))))) else (if q < 14921434 then (if q < 14837536 then (if q < 14803973 then (if q < 14798418 then (q == 14776997) else (q == 14798418)) else (if q < 14813334 then (q == 14803973) else (if q < 14814083 then (q == 14813334) else (q == 14814083)))) else (if q < 14881878 then (if q < 14863756 then (q == 14837536) else (if q < 14866697 then (q == 14863756) else (q == 14866697))) else (if q < 14899289 then (q == 14881878) else (if q < 14909716 then (q == 14899289) else (q == 14909716))))) else (if q < 14973447 then (if q < 14924977 then (if q < 14922416 then (q == 14921434) else (q == 14922416)) else (if q < 14940358 then (q == 14924977) else (if q < 14970837 then (q == 14940358) else (q == 14970837)))) else (if q < 15037496 then (if q < 14986416 then (q == 14973447) else (if q < 15033238 then (q == 14986416) else (q == 15033238))) else (if q < 15050736 then (q == 15037496) else (if q < 15052677 then (q == 15050736) else (q == 15052677))))))) else (if q < 15356963 then (if q < 15215019 then (if q < 15110527 then (if q < 15093129 then (if q < 15081818 then (q == 15058278) else (q == 15081818)) else (if q < 15098059 then (q == 15093129) else (if q < 15110159 then (q == 15098059) else (q == 15110159)))) else (if q < 15138177 then (if q < 15118664 then (q == 15110527) else (if q < 15138033 then (q == 15118664) else (q == 15138033))) else (if q < 15170677 then (q == 15138177) else (if q < 15209947 then (q == 15170677) else (q == 15209947))))) else (if q < 15261699 then (if q < 15238575 then (if q < 15237926 then (q == 15215019) else (q == 15237926)) else (if q < 15249612 then (q == 15238575) else (if q < 15251889 then (q == 15249612) else (q == 15251889)))) else (if q < 15320433 then (if q < 15267554 then (q == 15261699) else (if q < 15291719 then (q == 15267554) else (q == 15291719))) else (if q < 15332133 then (q == 15320433) else (if q < 15348271 then (q == 15332133) else (q == 15348271)))))) else (if q < 15545688 then (if q < 15458929 then (if q < 15363532 then (if q < 15357106 then (q == 15356963) else (q == 15357106)) else (if q < 15394274 then (q == 15363532) else (if q < 15415830 then (q == 15394274) else (q == 15415830)))) else (if q < 15494819 then (if q < 15486265 then (q == 15458929) else (if q < 15491232 then (q == 15486265) else (q == 15491232))) else (if q < 15496833 then (q == 15494819) else (if q < 15502589 then (q == 15496833) else (q == 15502589))))) else (if q < 15576732 then (if q < 15554118 then (if q < 15551508 then (q == 15545688) else (q == 15551508)) else (if q < 15560869 then (q == 15554118) else (if q < 15574161 then (q == 15560869) else (q == 15574161)))) else (if q < 15649125 then (if q < 15603521 then (q == 15576732) else (if q < 15642070 then (q == 15603521) else (q == 15642070))) else (if q < 15653574 then (q == 15649125) else (if q < 15656662 then (q == 15653574) else (q == 15656662)))))))) else (if q < 16388275 then (if q < 15998804 then (if q < 15804704 then (if q < 15767442 then (if q < 15714502 then (if q < 15706343 then (q == 15657251) else (q == 15706343)) else (if q < 15720339 then (q == 15714502) else (if q < 15733951 then (q == 15720339) else (q == 15733951)))) else (if q < 15780773 then (if q < 15775947 then (q == 15767442) else (if q < 15780130 then (q == 15775947) else (q == 15780130))) else (if q < 15785031 then (q == 15780773) else (if q < 15785604 then (q == 15785031) else (q == 15785604))))) else (if q < 15891773 then (if q < 15831320 then (if q < 15825722 then (q == 15804704) else (q == 15825722)) else (if q < 15876144 then (q == 15831320) else (if q < 15884649 then (q == 15876144) else (q == 15884649)))) else (if q < 15934804 then (if q < 15908362 then (q == 15891773) else (if q < 15918905 then (q == 15908362) else (q == 15918905))) else (if q < 15984541 then (q == 15934804) else (if q < 15985461 then (q == 15984541) else (q == 15985461)))))) else (if q < 16242354 then (if q < 16096262 then (if q < 16022629 then (if q < 15999424 then (q == 15998804) else (q == 15999424)) else (if q < 16033539 then (q == 16022629) else (if q < 16095806 then (q == 16033539) else (q == 16095806)))) else (if q < 16173810 then (if q < 16140890 then (q == 16096262) else (if q < 16141809 then (q == 16140890) else (q == 16141809))) else (if q < 16218152 then (q == 16173810) else (if q < 16218179 then (q == 16218152) else (q == 16218179))))) else (if q < 16304107 then (if q < 16264277 then (if q < 16262000 then (q == 16242354) else (q == 16262000)) else (if q < 16270192 then (q == 16264277) else (if q < 16285453 then (q == 16270192) else (q == 16285453)))) else (if q < 16329795 then (if q < 16326854 then (q == 16304107) else (if q < 16329615 then (q == 16326854) else (q == 16329615))) else (if q < 16345176 then (q == 16329795) else (if q < 16369351 then (q == 16345176) else (q == 16369351))))))) else (if q < 16672372 then (if q < 16530275 then (if q < 16498653 then (if q < 16418754 then (if q < 16413153 then (q == 16388275) else (q == 16413153)) else (if q < 16453878 then (q == 16418754) else (if q < 16474950 then (q == 16453878) else (q == 16474950)))) else (if q < 16523482 then (if q < 16500594 then (q == 16498653) else (if q < 16514977 then (q == 16500594) else (q == 16514977))) else (if q < 16527665 then (q == 16523482) else (if q < 16529735 then (q == 16527665) else (q == 16529735))))) else (if q < 16566581 then (if q < 16552239 then (if q < 16533139 then (q == 16530275) else (q == 16533139)) else (if q < 16558076 then (q == 16552239) else (if q < 16558444 then (q == 16558076) else (q == 16558444)))) else (if q < 16656707 then (if q < 16573257 then (q == 16566581) else (if q < 16575495 then (q == 16573257) else (q == 16575495))) else (if q < 16666440 then (q == 16656707) else (if q < 16669050 then (q == 16666440) else (q == 16669050)))))) else (if q < 16843797 then (if q < 16746339 then (if q < 16701024 then (if q < 16684342 then (q == 16672372) else (q == 16684342)) else (if q < 16715471 then (q == 16701024) else (if q < 16717635 then (q == 16715471) else (q == 16717635)))) else (if q < 16781074 then (if q < 16765409 then (q == 16746339) else (if q < 16768350 then (q == 16765409) else (q == 16768350))) else (if q < 16792518 then (q == 16781074) else (if q < 16820204 then (q == 16792518) else (q == 16820204))))) else (if q < 16891311 then (if q < 16866280 then (if q < 16863747 then (q == 16843797) else (q == 16863747)) else (if q < 16887782 then (q == 16866280) else (if q < 16888425 then (q == 16887782) else (q == 16888425)))) else (if q < 16950506 then (if q < 16921345 then (q == 16891311) else (if q < 16939149 then (q == 16921345) else (q == 16939149))) else (if q < 16965687 then (q == 16950506) else (if q < 16999425 then (q == 16965687) else (q == 16999425))))))))) else (if q < 18413604 then (if q < 17730023 then (if q < 17415942 then (if q < 17186198 then (if q < 17105168 then (if q < 17011812 then (if q < 17011538 then (q == 17008786) else (q == 17011538)) else (if q < 17017727 then (q == 17011812) else (if q < 17077150 then (q == 17017727) else (q == 17077150)))) else (if q < 17139579 then (if q < 17108650 then (q == 17105168) else (if q < 17135810 then (q == 17108650) else (q == 17135810))) else (if q < 17176938 then (q == 17139579) else (if q < 17181868 then (q == 17176938) else (q == 17181868))))) else (if q < 17248129 then (if q < 17221842 then (if q < 17190422 then (q == 17186198) else (q == 17190422)) else (if q < 17228690 then (q == 17221842) else (if q < 17230540 then (q == 17228690) else (q == 17230540)))) else (if q < 17305979 then (if q < 17258759 then (q == 17248129) else (if q < 17299124 then (q == 17258759) else (q == 17299124))) else (if q < 17339242 then (q == 17305979) else (if q < 17404242 then (q == 17339242) else (q == 17404242)))))) else (if q < 17543723 then (if q < 17448559 then (if q < 17439181 then (if q < 17433378 then (q == 17415942) else (q == 17433378)) else (if q < 17440915 then (q == 17439181) else (if q < 17447341 then (q == 17440915) else (q == 17447341)))) else (if q < 17470546 then (if q < 17463006 then (q == 17448559) else (if q < 17465170 then (q == 17463006) else (q == 17465170))) else (if q < 17478083 then (q == 17470546) else (if q < 17540053 then (q == 17478083) else (q == 17540053))))) else (if q < 17666096 then (if q < 17589726 then (if q < 17578628 then (q == 17543723) else (q == 17578628)) else (if q < 17635317 then (q == 17589726) else (if q < 17637927 then (q == 17635317) else (q == 17637927)))) else (if q < 17687330 then (if q < 17669095 then (q == 17666096) else (if q < 17686684 then (q == 17669095) else (q == 17686684))) else (if q < 17690271 then (q == 17687330) else (if q < 17696730 then (q == 17690271) else (q == 17696730))))))) else (if q < 18021174 then (if q < 17901795 then (if q < 17798311 then (if q < 17777797 then (if q < 17734433 then (q == 17730023) else (q == 17734433)) else (if q < 17792713 then (q == 17777797) else (if q < 17793093 then (q == 17792713) else (q == 17793093)))) else (if q < 17869413 then (if q < 17856185 then (q == 17798311) else (if q < 17861070 then (q == 17856185) else (q == 17861070))) else (if q < 17887114 then (q == 17869413) else (if q < 17900170 then (q == 17887114) else (q == 17900170))))) else (if q < 17971399 then (if q < 17937957 then (if q < 17933733 then (q == 17901795) else (q == 17933733)) else (if q < 17962894 then (q == 17937957) else (if q < 17965795 then (q == 17962894) else (q == 17965795)))) else (if q < 17981056 then (if q < 17975582 then (q == 17971399) else (if q < 17978075 then (q == 17975582) else (q == 17978075))) else (if q < 17993524 then (q == 17981056) else (if q < 18000156 then (q == 17993524) else (q == 18000156)))))) else (if q < 18218081 then (if q < 18114357 then (if q < 18060554 then (if q < 18023926 then (q == 18021174) else (q == 18023926)) else (if q < 18061500 then (q == 18060554) else (if q < 18108756 then (q == 18061500) else (q == 18108756)))) else (if q < 18186716 then (if q < 18120289 then (q == 18114357) else (if q < 18180680 then (q == 18120289) else (q == 18180680))) else (if q < 18189326 then (q == 18186716) else (if q < 18194256 then (q == 18189326) else (q == 18194256))))) else (if q < 18271098 then (if q < 18228991 then (if q < 18225618 then (q == 18218081) else (q == 18225618)) else (if q < 18231268 then (q == 18228991) else (if q < 18234230 then (q == 18231268) else (q == 18234230)))) else (if q < 18326163 then (if q < 18283502 then (q == 18271098) else (if q < 18291714 then (q == 18283502) else (q == 18291714))) else (if q < 18336342 then (q == 18326163) else (if q < 18369262 then (q == 18336342) else (q == 18369262)))))))) else (if q < 19238006 then (if q < 18808089 then (if q < 18540248 then (if q < 18459729 then (if q < 18416630 then (if q < 18413631 then (q == 18413604) else (q == 18413631)) else (if q < 18442957 then (q == 18416630) else (if q < 18453303 then (q == 18442957) else (q == 18453303)))) else (if q < 18481968 then (if q < 18465644 then (q == 18459729) else (if q < 18477558 then (q == 18465644) else (q == 18477558))) else (if q < 18490471 then (q == 18481968) else (if q < 18525067 then (q == 18490471) else (q == 18525067))))) else (if q < 18616948 then (if q < 18591016 then (if q < 18540628 then (q == 18540248) else (q == 18540628)) else (if q < 18608605 then (q == 18591016) else (if q < 18610698 then (q == 18608605) else (q == 18610698)))) else (if q < 18699718 then (if q < 18647705 then (q == 18616948) else (if q < 18687701 then (q == 18647705) else (q == 18687701))) else (if q < 18713330 then (q == 18699718) else (if q < 18759509 then (q == 18713330) else (q == 18759509)))))) else (if q < 18987970 then (if q < 18867824 then (if q < 18810699 then (if q < 18809035 then (q == 18808089) else (q == 18809035)) else (if q < 18852159 then (q == 18810699) else (if q < 18858302 then (q == 18852159) else (q == 18858302)))) else (if q < 18904013 then (if q < 18881801 then (q == 18867824) else (if q < 18896476 then (q == 18881801) else (q == 18896476))) else (if q < 18913087 then (q == 18904013) else (if q < 18978803 then (q == 18913087) else (q == 18978803))))) else (if q < 19083377 then (if q < 19064330 then (if q < 19031037 then (q == 18987970) else (q == 19031037)) else (if q < 19075641 then (q == 19064330) else (if q < 19083234 then (q == 19075641) else (q == 19083234)))) else (if q < 19153189 then (if q < 19101176 then (q == 19083377) else (if q < 19120545 then (q == 19101176) else (q == 19120545))) else (if q < 19192459 then (q == 19153189) else (if q < 19197531 then (q == 19192459) else (q == 19197531))))))) else (if q < 19697014 then (if q < 19398342 then (if q < 19339618 then (if q < 19304102 then (if q < 19274231 then (q == 19238006) else (q == 19274231)) else (if q < 19335031 then (q == 19304102) else (if q < 19338551 then (q == 19335031) else (q == 19338551)))) else (if q < 19381650 then (if q < 19342568 then (q == 19339618) else (if q < 19358233 then (q == 19342568) else (q == 19358233))) else (if q < 19382933 then (q == 19381650) else (if q < 19385874 then (q == 19382933) else (q == 19385874))))) else (if q < 19556673 then (if q < 19435236 then (if q < 19425992 then (q == 19398342) else (q == 19425992)) else (if q < 19441441 then (q == 19435236) else (if q < 19507044 then (q == 19441441) else (q == 19507044)))) else (if q < 19636086 then (if q < 19629336 then (q == 19556673) else (if q < 19634633 then (q == 19629336) else (q == 19634633))) else (if q < 19663721 then (q == 19636086) else (if q < 19673535 then (q == 19663721) else (q == 19673535)))))) else (if q < 19870690 then (if q < 19780539 then (if q < 19750048 then (if q < 19737508 then (q == 19697014) else (q == 19737508)) else (if q < 19757103 then (q == 19750048) else (if q < 19774080 then (q == 19757103) else (q == 19774080)))) else (if q < 19864547 then (if q < 19813832 then (q == 19780539) else (if q < 19823176 then (q == 19813832) else (q == 19823176))) else (if q < 19867161 then (q == 19864547) else (if q < 19868080 then (q == 19867161) else (q == 19868080))))) else (if q < 19925475 then (if q < 19890874 then (if q < 19876283 then (q == 19870690) else (q == 19876283)) else (if q < 19900724 then (q == 19890874) else (if q < 19916401 then (q == 19900724) else (q == 19916401)))) else (if q < 19945066 then (if q < 19929885 then (q == 19925475) else (if q < 19939994 then (q == 19929885) else (q == 19939994))) else (if q < 19967973 then (q == 19945066) else (if q < 19988165 then (q == 19967973) else (q == 19988165)))))))))) else (if q < 23646233 then (if q < 21906985 then (if q < 20846259 then (if q < 20457462 then (if q < 20256006 then (if q < 20095622 then (if q < 20064865 then (if q < 20021766 then (q == 19990917) else (q == 20021766)) else (if q < 20087153 then (q == 20064865) else (if q < 20092519 then (q == 20087153) else (q == 20092519)))) else (if q < 20161247 then (if q < 20107735 then (q == 20095622) else (q == 20107735)) else (if q < 20188976 then (q == 20161247) else (if q < 20201221 then (q == 20188976) else (q == 20201221))))) else (if q < 20354956 then (if q < 20264489 then (if q < 20256952 then (q == 20256006) else (q == 20256952)) else (if q < 20286619 then (q == 20264489) else (if q < 20304208 then (q == 20286619) else (q == 20304208)))) else (if q < 20420294 then (if q < 20383621 then (q == 20354956) else (if q < 20395321 then (q == 20383621) else (q == 20395321))) else (if q < 20426720 then (q == 20420294) else (if q < 20444549 then (q == 20426720) else (q == 20444549)))))) else (if q < 20614696 then (if q < 20512247 then (if q < 20497583 then (if q < 20478954 then (q == 20457462) else (q == 20478954)) else (if q < 20504638 then (q == 20497583) else (if q < 20505994 then (q == 20504638) else (q == 20505994)))) else (if q < 20549093 then (if q < 20534751 then (q == 20512247) else (if q < 20546475 then (q == 20534751) else (q == 20546475))) else (if q < 20558007 then (q == 20549093) else (if q < 20561367 then (q == 20558007) else (q == 20561367))))) else (if q < 20786468 then (if q < 20666854 then (if q < 20638409 then (q == 20614696) else (q == 20638409)) else (if q < 20685923 then (q == 20666854) else (if q < 20749896 then (q == 20685923) else (q == 20749896)))) else (if q < 20836655 then (if q < 20802716 then (q == 20786468) else (if q < 20806150 then (q == 20802716) else (q == 20806150))) else (if q < 20840054 then (q == 20836655) else (if q < 20845160 then (q == 20840054) else (q == 20845160))))))) else (if q < 21387911 then (if q < 21204997 then (if q < 20994050 then (if q < 20883153 then (if q < 20848792 then (q == 20846259) else (q == 20848792)) else (if q < 20954961 then (q == 20883153) else (if q < 20985030 then (q == 20954961) else (q == 20985030)))) else (if q < 21159450 then (if q < 21034154 then (q == 20994050) else (if q < 21077253 then (q == 21034154) else (q == 21077253))) else (if q < 21167186 then (q == 21159450) else (if q < 21204354 then (q == 21167186) else (q == 21204354))))) else (if q < 21276877 then (if q < 21241271 then (if q < 21213146 then (q == 21204997) else (q == 21213146)) else (if q < 21259782 then (q == 21241271) else (if q < 21271093 then (q == 21259782) else (q == 21271093)))) else (if q < 21315997 then (if q < 21296628 then (q == 21276877) else (if q < 21305542 then (q == 21296628) else (q == 21305542))) else (if q < 21336668 then (q == 21315997) else (if q < 21348641 then (q == 21336668) else (q == 21348641)))))) else (if q < 21651701 then (if q < 21431071 then (if q < 21414389 then (if q < 21392983 then (q == 21387911) else (q == 21392983)) else (if q < 21415890 then (q == 21414389) else (if q < 21423427 then (q == 21415890) else (q == 21423427)))) else (if q < 21550251 then (if q < 21469683 then (q == 21431071) else (if q < 21535070 then (q == 21469683) else (q == 21535070))) else (if q < 21593794 then (q == 21550251) else (if q < 21596327 then (q == 21593794) else (q == 21596327))))) else (if q < 21831538 then (if q < 21741585 then (if q < 21679242 then (q == 21651701) else (q == 21679242)) else (if q < 21747530 then (q == 21741585) else (if q < 21780823 then (q == 21747530) else (q == 21780823)))) else (if q < 21883392 then (if q < 21857548 then (q == 21831538) else (if q < 21869626 then (q == 21857548) else (q == 21869626))) else (if q < 21892466 then (q == 21883392) else (if q < 21906951 then (q == 21892466) else (q == 21906951)))))))) else (if q < 22757308 then (if q < 22216742 then (if q < 22009284 then (if q < 21954499 then (if q < 21951889 then (if q < 21945500 then (q == 21906985) else (q == 21945500)) else (if q < 21952555 then (q == 21951889) else (if q < 21953911 then (q == 21952555) else (q == 21953911)))) else (if q < 21982668 then (if q < 21960092 then (q == 21954499) else (if q < 21960681 then (q == 21960092) else (q == 21960681))) else (if q < 21988806 then (q == 21982668) else (if q < 22006438 then (q == 21988806) else (q == 22006438))))) else (if q < 22163192 then (if q < 22062613 then (if q < 22009773 then (q == 22009284) else (q == 22009773)) else (if q < 22074726 then (q == 22062613) else (if q < 22084203 then (q == 22074726) else (q == 22084203)))) else (if q < 22170962 then (if q < 22163425 then (q == 22163192) else (if q < 22169228 then (q == 22163425) else (q == 22169228))) else (if q < 22171838 then (q == 22170962) else (if q < 22179574 then (q == 22171838) else (q == 22179574)))))) else (if q < 22528358 then (if q < 22336969 then (if q < 22287971 then (if q < 22253610 then (q == 22216742) else (q == 22253610)) else (if q < 22299753 then (q == 22287971) else (if q < 22321947 then (q == 22299753) else (q == 22321947)))) else (if q < 22435815 then (if q < 22399236 then (q == 22336969) else (if q < 22426777 then (q == 22399236) else (q == 22426777))) else (if q < 22444320 then (q == 22435815) else (if q < 22482071 then (q == 22444320) else (q == 22482071))))) else (if q < 22701446 then (if q < 22630284 then (if q < 22573622 then (q == 22528358) else (q == 22573622)) else (if q < 22633045 then (q == 22630284) else (if q < 22652914 then (q == 22633045) else (q == 22652914)))) else (if q < 22738308 then (if q < 22716887 then (q == 22701446) else (if q < 22730203 then (q == 22716887) else (q == 22730203))) else (if q < 22753459 then (q == 22738308) else (if q < 22753973 then (q == 22753459) else (q == 22753973))))))) else (if q < 23183350 then (if q < 22919373 then (if q < 22803646 then (if q < 22790601 then (if q < 22759918 then (q == 22757308) else (q == 22759918)) else (if q < 22791547 then (q == 22790601) else (if q < 22793211 then (q == 22791547) else (q == 22793211)))) else (if q < 22878988 then (if q < 22833705 then (q == 22803646) else (if q < 22862306 then (q == 22833705) else (q == 22862306))) else (if q < 22886525 then (q == 22878988) else (if q < 22910727 then (q == 22886525) else (q == 22910727))))) else (if q < 23013549 then (if q < 22972480 then (if q < 22964277 then (q == 22919373) else (q == 22964277)) else (if q < 22998168 then (q == 22972480) else (if q < 23001145 then (q == 22998168) else (q == 23001145)))) else (if q < 23068839 then (if q < 23044244 then (q == 23013549) else (if q < 23065889 then (q == 23044244) else (q == 23065889))) else (if q < 23084504 then (q == 23068839) else (if q < 23087114 then (q == 23084504) else (q == 23087114)))))) else (if q < 23408598 then (if q < 23321157 then (if q < 23191855 then (if q < 23189502 then (q == 23183350) else (q == 23189502)) else (if q < 23243868 then (q == 23191855) else (if q < 23317543 then (q == 23243868) else (q == 23317543)))) else (if q < 23354902 then (if q < 23325080 then (q == 23321157) else (if q < 23340745 then (q == 23325080) else (q == 23340745))) else (if q < 23380580 then (q == 23354902) else (if q < 23399806 then (q == 23380580) else (q == 23399806))))) else (if q < 23602554 then (if q < 23436723 then (if q < 23417748 then (q == 23408598) else (q == 23417748)) else (if q < 23532120 then (q == 23436723) else (if q < 23540746 then (q == 23532120) else (q == 23540746)))) else (if q < 23626523 then (if q < 23617145 then (q == 23602554) else (if q < 23618879 then (q == 23617145) else (q == 23618879))) else (if q < 23634060 then (q == 23626523) else (if q < 23642672 then (q == 23634060) else (q == 23642672))))))))) else (if q < 25500961 then (if q < 24532421 then (if q < 24183733 then (if q < 23941357 then (if q < 23816034 then (if q < 23720020 then (if q < 23660229 then (q == 23646233) else (q == 23660229)) else (if q < 23763051 then (q == 23720020) else (if q < 23813424 then (q == 23763051) else (q == 23813424)))) else (if q < 23858795 then (if q < 23824539 then (q == 23816034) else (if q < 23847153 then (q == 23824539) else (q == 23847153))) else (if q < 23874694 then (q == 23858795) else (if q < 23898913 then (q == 23874694) else (q == 23898913))))) else (if q < 24065078 then (if q < 23976275 then (if q < 23973429 then (q == 23941357) else (q == 23973429)) else (if q < 23990760 then (q == 23976275) else (if q < 24037863 then (q == 23990760) else (q == 24037863)))) else (if q < 24090247 then (if q < 24072615 then (q == 24065078) else (if q < 24081227 then (q == 24072615) else (q == 24081227))) else (if q < 24096143 then (q == 24090247) else (if q < 24146565 then (q == 24096143) else (q == 24146565)))))) else (if q < 24367290 then (if q < 24247001 then (if q < 24205225 then (if q < 24201890 then (q == 24183733) else (q == 24201890)) else (if q < 24238518 then (q == 24205225) else (if q < 24239464 then (q == 24238518) else (q == 24239464)))) else (if q < 24337468 then (if q < 24266744 then (q == 24247001) else (if q < 24269225 then (q == 24266744) else (q == 24269225))) else (if q < 24358644 then (q == 24337468) else (if q < 24364680 then (q == 24358644) else (q == 24364680))))) else (if q < 24461466 then (if q < 24402806 then (if q < 24393768 then (q == 24367290) else (q == 24393768)) else (if q < 24412194 then (q == 24402806) else (if q < 24449062 then (q == 24412194) else (q == 24449062)))) else (if q < 24487150 then (if q < 24467555 then (q == 24461466) else (if q < 24480095 then (q == 24467555) else (q == 24480095))) else (if q < 24510586 then (q == 24487150) else (if q < 24528987 then (q == 24510586) else (q == 24528987))))))) else (if q < 24986053 then (if q < 24788662 then (if q < 24646448 then (if q < 24606330 then (if q < 24534698 then (q == 24532421) else (q == 24534698)) else (if q < 24631267 then (q == 24606330) else (if q < 24639772 then (q == 24631267) else (q == 24639772)))) else (if q < 24732408 then (if q < 24705299 then (q == 24646448) else (if q < 24720964 then (q == 24705299) else (q == 24720964))) else (if q < 24769074 then (q == 24732408) else (if q < 24785398 then (q == 24769074) else (q == 24785398))))) else (if q < 24837782 then (if q < 24822566 then (if q < 24800696 then (q == 24788662) else (q == 24800696)) else (if q < 24827672 then (q == 24822566) else (if q < 24828497 then (q == 24827672) else (q == 24828497)))) else (if q < 24931268 then (if q < 24843678 then (q == 24837782) else (if q < 24865665 then (q == 24843678) else (q == 24865665))) else (if q < 24939471 then (q == 24931268) else (if q < 24967542 then (q == 24939471) else (q == 24967542)))))) else (if q < 25161732 then (if q < 25016760 then (if q < 24988663 then (if q < 24986999 then (q == 24986053) else (q == 24986999)) else (if q < 24994536 then (q == 24988663) else (if q < 25003148 then (q == 24994536) else (q == 25003148)))) else (if q < 25085003 then (if q < 25062939 then (q == 25016760) else (if q < 25081977 then (q == 25062939) else (q == 25081977))) else (if q < 25149698 then (q == 25085003) else (if q < 25150341 then (q == 25149698) else (q == 25150341))))) else (if q < 25279132 then (if q < 25259389 then (if q < 25209001 then (q == 25161732) else (q == 25209001)) else (if q < 25261341 then (q == 25259389) else (if q < 25276522 then (q == 25261341) else (q == 25276522)))) else (if q < 25379071 then (if q < 25282233 then (q == 25279132) else (if q < 25355832 then (q == 25282233) else (q == 25355832))) else (if q < 25456619 then (q == 25379071) else (if q < 25479943 then (q == 25456619) else (q == 25479943)))))))) else (if q < 26291595 then (if q < 25935067 then (if q < 25810474 then (if q < 25613200 then (if q < 25536197 then (if q < 25520532 then (q == 25500961) else (q == 25520532)) else (if q < 25575207 then (q == 25536197) else (if q < 25609663 then (q == 25575207) else (q == 25609663)))) else (if q < 25715077 then (if q < 25627220 then (q == 25613200) else (if q < 25686363 then (q == 25627220) else (q == 25686363))) else (if q < 25717687 then (q == 25715077) else (if q < 25730042 then (q == 25717687) else (q == 25730042))))) else (if q < 25889463 then (if q < 25840060 then (if q < 25813084 then (q == 25810474) else (q == 25813084)) else (if q < 25841685 then (q == 25840060) else (if q < 25865904 then (q == 25841685) else (q == 25865904)))) else (if q < 25908348 then (if q < 25897233 then (q == 25889463) else (if q < 25899843 then (q == 25897233) else (q == 25899843))) else (if q < 25915472 then (q == 25908348) else (if q < 25928012 then (q == 25915472) else (q == 25928012)))))) else (if q < 26094365 then (if q < 26000444 then (if q < 25942604 then (if q < 25939516 then (q == 25935067) else (q == 25939516)) else (if q < 25943193 then (q == 25942604) else (if q < 25958503 then (q == 25943193) else (q == 25958503)))) else (if q < 26054247 then (if q < 26006924 then (q == 26000444) else (if q < 26048218 then (q == 26006924) else (q == 26048218))) else (if q < 26057238 then (q == 26054247) else (if q < 26066715 then (q == 26057238) else (q == 26066715))))) else (if q < 26174120 then (if q < 26162086 then (if q < 26126606 then (q == 26094365) else (q == 26126606)) else (if q < 26168881 then (q == 26162086) else (if q < 26170591 then (q == 26168881) else (q == 26170591)))) else (if q < 26248496 then (if q < 26204154 then (q == 26174120) else (if q < 26233315 then (q == 26204154) else (q == 26233315))) else (if q < 26270483 then (q == 26248496) else (if q < 26285699 then (q == 26270483) else (q == 26285699))))))) else (if q < 26739820 then (if q < 26613439 then (if q < 26464677 then (if q < 26379185 then (if q < 26304459 then (q == 26291595) else (q == 26304459)) else (if q < 26381748 then (q == 26379185) else (if q < 26442453 then (q == 26381748) else (q == 26442453)))) else (if q < 26587595 then (if q < 26477577 then (q == 26464677) else (if q < 26532920 then (q == 26477577) else (q == 26532920))) else (if q < 26598258 then (q == 26587595) else (if q < 26612796 then (q == 26598258) else (q == 26612796))))) else (if q < 26687051 then (if q < 26639608 then (if q < 26636998 then (q == 26613439) else (q == 26636998)) else (if q < 26675547 then (q == 26639608) else (if q < 26682602 then (q == 26675547) else (q == 26682602)))) else (if q < 26699399 then (if q < 26690139 then (q == 26687051) else (if q < 26698751 then (q == 26690139) else (q == 26698751))) else (if q < 26724439 then (q == 26699399) else (if q < 26730150 then (q == 26724439) else (q == 26730150)))))) else (if q < 26954992 then (if q < 26816217 then (if q < 26747979 then (if q < 26742430 then (q == 26739820) else (q == 26742430)) else (if q < 26760892 then (q == 26747979) else (if q < 26804773 then (q == 26760892) else (q == 26804773)))) else (if q < 26918126 then (if q < 26861437 then (q == 26816217) else (if q < 26909621 then (q == 26861437) else (q == 26909621))) else (if q < 26920736 then (q == 26918126) else (if q < 26927860 then (q == 26920736) else (q == 26927860))))) else (if q < 27051994 then (if q < 27018018 then (if q < 26970139 then (q == 26954992) else (q == 26970139)) else (if q < 27023124 then (q == 27018018) else (if q < 27051351 then (q == 27023124) else (q == 27051351)))) else (if q < 27152222 then (if q < 27067016 then (q == 27051994) else (if q < 27069626 then (q == 27067016) else (q == 27069626))) else (if q < 27162994 then (q == 27152222) else (if q < 27174367 then (q == 27162994) else (q == 27174367))))))))))) else (if q < 37367758 then (if q < 31700186 then (if q < 29222803 then (if q < 28187737 then (if q < 27696413 then (if q < 27454841 then (if q < 27360331 then (if q < 27303669 then (if q < 27258391 then (q == 27226380) else (q == 27258391)) else (if q < 27322823 then (q == 27303669) else (if q < 27345150 then (q == 27322823) else (q == 27345150)))) else (if q < 27363092 then (if q < 27362941 then (q == 27360331) else (q == 27362941)) else (if q < 27391110 then (q == 27363092) else (if q < 27446934 then (q == 27391110) else (q == 27446934))))) else (if q < 27563752 then (if q < 27489965 then (if q < 27462880 then (q == 27454841) else (q == 27462880)) else (if q < 27508427 then (q == 27489965) else (if q < 27514632 then (q == 27508427) else (q == 27514632)))) else (if q < 27608972 then (if q < 27574523 then (q == 27563752) else (if q < 27585066 then (q == 27574523) else (q == 27585066))) else (if q < 27625184 then (q == 27608972) else (if q < 27652071 then (q == 27625184) else (q == 27652071)))))) else (if q < 27973915 then (if q < 27817161 then (if q < 27798886 then (if q < 27702527 then (q == 27696413) else (q == 27702527)) else (if q < 27801496 then (q == 27798886) else (if q < 27807051 then (q == 27801496) else (q == 27807051)))) else (if q < 27923869 then (if q < 27829665 then (q == 27817161) else (if q < 27899757 then (q == 27829665) else (q == 27899757))) else (if q < 27925494 then (q == 27923869) else (if q < 27973272 then (q == 27925494) else (q == 27973272))))) else (if q < 28084915 then (if q < 28061356 then (if q < 28035512 then (q == 27973915) else (q == 28035512)) else (if q < 28063739 then (q == 28061356) else (if q < 28084253 then (q == 28063739) else (q == 28084253)))) else (if q < 28138056 then (if q < 28129077 then (q == 28084915) else (if q < 28134968 then (q == 28129077) else (q == 28134968))) else (if q < 28138645 then (q == 28138056) else (if q < 28141111 then (q == 28138645) else (q == 28141111))))))) else (if q < 28751586 then (if q < 28475268 then (if q < 28262167 then (if q < 28210415 then (if q < 28195896 then (q == 28187737) else (q == 28195896)) else (if q < 28252690 then (q == 28210415) else (if q < 28257929 then (q == 28252690) else (q == 28257929)))) else (if q < 28357538 then (if q < 28332601 then (q == 28262167) else (if q < 28335211 then (q == 28332601) else (q == 28335211))) else (if q < 28366043 then (q == 28357538) else (if q < 28372719 then (q == 28366043) else (q == 28372719))))) else (if q < 28577200 then (if q < 28514933 then (if q < 28499911 then (q == 28475268) else (q == 28499911)) else (if q < 28554586 then (q == 28514933) else (if q < 28557040 then (q == 28554586) else (q == 28557040)))) else (if q < 28671404 then (if q < 28622284 then (q == 28577200) else (if q < 28665742 then (q == 28622284) else (q == 28665742))) else (if q < 28720807 then (q == 28671404) else (if q < 28723417 then (q == 28720807) else (q == 28723417)))))) else (if q < 28935272 then (if q < 28811274 then (if q < 28783208 then (if q < 28767910 then (q == 28751586) else (q == 28767910)) else (if q < 28808248 then (q == 28783208) else (if q < 28811009 then (q == 28808248) else (q == 28811009)))) else (if q < 28876612 then (if q < 28826190 then (q == 28811274) else (if q < 28831788 then (q == 28826190) else (q == 28831788))) else (if q < 28894851 then (q == 28876612) else (if q < 28921983 then (q == 28894851) else (q == 28921983))))) else (if q < 29011669 then (if q < 28956344 then (if q < 28937882 then (q == 28935272) else (q == 28937882)) else (if q < 28985660 then (q == 28956344) else (if q < 28999272 then (q == 28985660) else (q == 28999272)))) else (if q < 29107076 then (if q < 29056889 then (q == 29011669) else (if q < 29096641 then (q == 29056889) else (q == 29096641))) else (if q < 29144244 then (q == 29107076) else (if q < 29150444 then (q == 29144244) else (q == 29150444)))))))) else (if q < 30442259 then (if q < 29890860 then (if q < 29558544 then (if q < 29304575 then (if q < 29262468 then (if q < 29246803 then (q == 29222803) else (q == 29246803)) else (if q < 29264745 then (q == 29262468) else (if q < 29265078 then (q == 29264745) else (q == 29265078)))) else (if q < 29421832 then (if q < 29347674 then (q == 29304575) else (if q < 29369819 then (q == 29347674) else (q == 29369819))) else (if q < 29499121 then (q == 29421832) else (if q < 29530743 then (q == 29499121) else (q == 29530743))))) else (if q < 29733195 then (if q < 29658332 then (if q < 29592175 then (q == 29558544) else (q == 29592175)) else (if q < 29668875 then (q == 29658332) else (if q < 29669518 then (q == 29668875) else (q == 29669518)))) else (if q < 29795596 then (if q < 29780518 then (q == 29733195) else (if q < 29792986 then (q == 29780518) else (q == 29792986))) else (if q < 29820636 then (q == 29795596) else (if q < 29844176 then (q == 29820636) else (q == 29844176)))))) else (if q < 30215827 then (if q < 30109118 then (if q < 29949663 then (if q < 29891779 then (q == 29890860) else (q == 29891779)) else (if q < 30002503 then (q == 29949663) else (if q < 30030730 then (q == 30002503) else (q == 30030730)))) else (if q < 30156632 then (if q < 30119321 then (q == 30109118) else (if q < 30119464 then (q == 30119321) else (q == 30119464))) else (if q < 30168724 then (q == 30156632) else (if q < 30186666 then (q == 30168724) else (q == 30186666))))) else (if q < 30276859 then (if q < 30231008 then (if q < 30224920 then (q == 30215827) else (q == 30224920)) else (if q < 30259191 then (q == 30231008) else (if q < 30274107 then (q == 30259191) else (q == 30274107)))) else (if q < 30339710 then (if q < 30279705 then (q == 30276859) else (if q < 30324529 then (q == 30279705) else (q == 30324529))) else (if q < 30416410 then (q == 30339710) else (if q < 30419020 then (q == 30416410) else (q == 30419020))))))) else (if q < 31021642 then (if q < 30712662 then (if q < 30638395 then (if q < 30487163 then (if q < 30447189 then (q == 30442259) else (q == 30447189)) else (if q < 30543131 then (q == 30487163) else (if q < 30570174 then (q == 30543131) else (q == 30570174)))) else (if q < 30681263 then (if q < 30669563 then (q == 30638395) else (if q < 30670720 then (q == 30669563) else (q == 30670720))) else (if q < 30697198 then (q == 30681263) else (if q < 30706236 then (q == 30697198) else (q == 30706236))))) else (if q < 30903248 then (if q < 30752492 then (if q < 30730491 then (q == 30712662) else (q == 30730491)) else (if q < 30778265 then (q == 30752492) else (if q < 30900638 then (q == 30778265) else (q == 30900638)))) else (if q < 30963362 then (if q < 30904167 then (q == 30903248) else (if q < 30952651 then (q == 30904167) else (q == 30952651))) else (if q < 30978660 then (q == 30963362) else (if q < 31008729 then (q == 30978660) else (q == 31008729)))))) else (if q < 31339696 then (if q < 31189794 then (if q < 31063632 then (if q < 31024394 then (q == 31021642) else (q == 31024394)) else (if q < 31117435 then (q == 31063632) else (if q < 31181112 then (q == 31117435) else (q == 31181112)))) else (if q < 31237308 then (if q < 31194724 then (q == 31189794) else (if q < 31234698 then (q == 31194724) else (q == 31234698))) else (if q < 31240903 then (q == 31237308) else (if q < 31292093 then (q == 31240903) else (q == 31292093))))) else (if q < 31557035 then (if q < 31453771 then (if q < 31428798 then (q == 31339696) else (q == 31428798)) else (if q < 31460197 then (q == 31453771) else (if q < 31490939 then (q == 31460197) else (q == 31490939)))) else (if q < 31634583 then (if q < 31582562 then (q == 31557035) else (if q < 31591484 then (q == 31582562) else (q == 31591484))) else (if q < 31650783 then (q == 31634583) else (if q < 31678925 then (q == 31650783) else (q == 31678925))))))))) else (if q < 34653232 then (if q < 33039401 then (if q < 32348555 then (if q < 32086455 then (if q < 31930650 then (if q < 31811167 then (if q < 31787627 then (q == 31700186) else (q == 31787627)) else (if q < 31864327 then (q == 31811167) else (if q < 31882269 then (q == 31864327) else (q == 31882269)))) else (if q < 32021117 then (if q < 31988438 then (q == 31930650) else (if q < 31991048 then (q == 31988438) else (q == 31991048))) else (if q < 32033472 then (q == 32021117) else (if q < 32086312 then (q == 32033472) else (q == 32086312))))) else (if q < 32178408 then (if q < 32123623 then (if q < 32117480 then (q == 32086455) else (q == 32117480)) else (if q < 32145115 then (q == 32123623) else (if q < 32169334 then (q == 32145115) else (q == 32169334)))) else (if q < 32226182 then (if q < 32192927 then (q == 32178408) else (if q < 32203273 then (q == 32192927) else (q == 32203273))) else (if q < 32240441 then (q == 32226182) else (if q < 32304570 then (q == 32240441) else (q == 32304570)))))) else (if q < 32814300 then (if q < 32472311 then (if q < 32360668 then (if q < 32352084 then (q == 32348555) else (q == 32352084)) else (if q < 32382118 then (q == 32360668) else (if q < 32426460 then (q == 32382118) else (q == 32426460)))) else (if q < 32648254 then (if q < 32607889 then (q == 32472311) else (if q < 32637711 then (q == 32607889) else (q == 32637711))) else (if q < 32682615 then (q == 32648254) else (if q < 32781007 then (q == 32682615) else (q == 32781007))))) else (if q < 32916869 then (if q < 32871158 then (if q < 32865015 then (q == 32814300) else (q == 32865015)) else (if q < 32876715 then (q == 32871158) else (if q < 32901688 then (q == 32876715) else (q == 32901688)))) else (if q < 32943038 then (if q < 32925943 then (q == 32916869) else (if q < 32938856 then (q == 32925943) else (q == 32938856))) else (if q < 32987976 then (q == 32943038) else (if q < 33002829 then (q == 32987976) else (q == 33002829))))))) else (if q < 33793395 then (if q < 33355424 then (if q < 33108203 then (if q < 33089588 then (if q < 33045860 then (q == 33039401) else (q == 33045860)) else (if q < 33096090 then (q == 33089588) else (if q < 33098700 then (q == 33096090) else (q == 33098700)))) else (if q < 33259084 then (if q < 33148103 then (q == 33108203) else (if q < 33205315 then (q == 33148103) else (q == 33205315))) else (if q < 33287087 then (q == 33259084) else (if q < 33330186 then (q == 33287087) else (q == 33330186))))) else (if q < 33626253 then (if q < 33395789 then (if q < 33373056 then (q == 33355424) else (q == 33373056)) else (if q < 33529810 then (q == 33395789) else (if q < 33549553 then (q == 33529810) else (q == 33549553)))) else (if q < 33686391 then (if q < 33640844 then (q == 33626253) else (if q < 33666371 then (q == 33640844) else (q == 33666371))) else (if q < 33750364 then (q == 33686391) else (if q < 33786936 then (q == 33750364) else (q == 33786936)))))) else (if q < 34228924 then (if q < 34101976 then (if q < 33837123 then (if q < 33826688 then (q == 33793395) else (q == 33826688)) else (if q < 33988108 then (q == 33837123) else (if q < 34077721 then (q == 33988108) else (q == 34077721)))) else (if q < 34120591 then (if q < 34104926 then (q == 34101976) else (if q < 34110481 then (q == 34104926) else (q == 34110481))) else (if q < 34170264 then (q == 34120591) else (if q < 34207432 then (q == 34170264) else (q == 34207432))))) else (if q < 34388379 then (if q < 34277345 then (if q < 34262217 then (q == 34228924) else (q == 34262217)) else (if q < 34319075 then (q == 34277345) else (if q < 34364786 then (q == 34319075) else (q == 34364786)))) else (if q < 34552686 then (if q < 34432507 then (q == 34388379) else (if q < 34435893 then (q == 34432507) else (q == 34435893))) else (if q < 34556120 then (q == 34552686) else (if q < 34638641 then (q == 34556120) else (q == 34638641)))))))) else (if q < 36068967 then (if q < 35241312 then (if q < 35009752 then (if q < 34849511 then (if q < 34735004 then (if q < 34679710 then (q == 34653232) else (q == 34679710)) else (if q < 34803341 then (q == 34735004) else (if q < 34843706 then (q == 34803341) else (q == 34843706)))) else (if q < 34954967 then (if q < 34858016 then (q == 34849511) else (if q < 34910029 then (q == 34858016) else (q == 34910029))) else (if q < 34991241 then (q == 34954967) else (if q < 35006906 then (q == 34991241) else (q == 35006906))))) else (if q < 35180042 then (if q < 35026847 then (if q < 35012851 then (q == 35009752) else (q == 35012851)) else (if q < 35086638 then (q == 35026847) else (if q < 35172306 then (q == 35086638) else (q == 35172306)))) else (if q < 35217210 then (if q < 35182652 then (q == 35180042) else (if q < 35198281 then (q == 35182652) else (q == 35198281))) else (if q < 35219820 then (q == 35217210) else (if q < 35225413 then (q == 35219820) else (q == 35225413)))))) else (if q < 35725262 then (if q < 35400767 then (if q < 35285040 then (if q < 35274605 then (q == 35241312) else (q == 35274605)) else (if q < 35300221 then (q == 35285040) else (if q < 35340047 then (q == 35300221) else (q == 35340047)))) else (if q < 35565074 then (if q < 35436283 then (q == 35400767) else (if q < 35482539 then (q == 35436283) else (q == 35482539))) else (if q < 35568508 then (q == 35565074) else (if q < 35633362 then (q == 35568508) else (q == 35633362))))) else (if q < 35895605 then (if q < 35760386 then (if q < 35738776 then (q == 35725262) else (q == 35738776)) else (if q < 35793679 then (q == 35760386) else (if q < 35834173 then (q == 35793679) else (q == 35834173)))) else (if q < 35972948 then (if q < 35913162 then (q == 35895605) else (if q < 35967355 then (q == 35913162) else (q == 35967355))) else (if q < 36003629 then (q == 35972948) else (if q < 36022140 then (q == 36003629) else (q == 36022140))))))) else (if q < 36751164 then (if q < 36402884 then (if q < 36185785 then (if q < 36087582 then (if q < 36071917 then (q == 36068967) else (q == 36071917)) else (if q < 36099026 then (q == 36087582) else (if q < 36127627 then (q == 36099026) else (q == 36127627)))) else (if q < 36305933 then (if q < 36194290 then (q == 36185785) else (if q < 36297428 then (q == 36194290) else (q == 36297428))) else (if q < 36312609 then (q == 36305933) else (if q < 36334160 then (q == 36312609) else (q == 36334160))))) else (if q < 36643140 then (if q < 36605632 then (if q < 36454823 then (q == 36402884) else (q == 36454823)) else (if q < 36620223 then (q == 36605632) else (if q < 36627959 then (q == 36620223) else (q == 36627959)))) else (if q < 36665127 then (if q < 36645750 then (q == 36643140) else (if q < 36660697 then (q == 36645750) else (q == 36660697))) else (if q < 36722450 then (q == 36665127) else (if q < 36748138 then (q == 36722450) else (q == 36748138)))))) else (if q < 37081695 then (if q < 36884200 then (if q < 36816502 then (if q < 36763519 then (q == 36751164) else (q == 36763519)) else (if q < 36846561 then (q == 36816502) else (if q < 36875162 then (q == 36846561) else (q == 36875162)))) else (if q < 36933320 then (if q < 36899381 then (q == 36884200) else (if q < 36925550 then (q == 36899381) else (q == 36925550))) else (if q < 36941825 then (q == 36933320) else (if q < 36993838 then (q == 36941825) else (q == 36993838))))) else (if q < 37206678 then (if q < 37090715 then (if q < 37084305 then (q == 37081695) else (q == 37084305)) else (if q < 37186693 then (q == 37090715) else (if q < 37202358 then (q == 37186693) else (q == 37202358)))) else (if q < 37256081 then (if q < 37208303 then (q == 37206678) else (if q < 37241596 then (q == 37208303) else (q == 37241596))) else (if q < 37282090 then (q == 37256081) else (if q < 37337936 then (q == 37282090) else (q == 37337936)))))))))) else (if q < 44567849 then (if q < 40348228 then (if q < 38834973 then (if q < 38103103 then (if q < 37732876 then (if q < 37535499 then (if q < 37415272 then (if q < 37412662 then (q == 37367758) else (q == 37412662)) else (if q < 37420865 then (q == 37415272) else (if q < 37532065 then (q == 37420865) else (q == 37532065)))) else (if q < 37631735 then (if q < 37608765 then (q == 37535499) else (q == 37608765)) else (if q < 37648883 then (q == 37631735) else (if q < 37673085 then (q == 37648883) else (q == 37673085))))) else (if q < 37989131 then (if q < 37775907 then (if q < 37760526 then (q == 37732876) else (q == 37760526)) else (if q < 37954213 then (q == 37775907) else (if q < 37970620 then (q == 37954213) else (q == 37970620)))) else (if q < 38066017 then (if q < 38003616 then (q == 37989131) else (if q < 38006226 then (q == 38003616) else (q == 38006226))) else (if q < 38087438 then (q == 38066017) else (if q < 38091057 then (q == 38087438) else (q == 38091057)))))) else (if q < 38381237 then (if q < 38259857 then (if q < 38152776 then (if q < 38108614 then (q == 38103103) else (q == 38108614)) else (if q < 38199081 then (q == 38152776) else (if q < 38211436 then (q == 38199081) else (q == 38211436)))) else (if q < 38294478 then (if q < 38264419 then (q == 38259857) else (if q < 38279600 then (q == 38264419) else (q == 38279600))) else (if q < 38347298 then (q == 38294478) else (if q < 38356300 then (q == 38347298) else (q == 38356300))))) else (if q < 38538632 then (if q < 38396418 then (if q < 38389742 then (q == 38381237) else (q == 38389742)) else (if q < 38427053 then (q == 38396418) else (if q < 38529612 then (q == 38427053) else (q == 38529612)))) else (if q < 38718155 then (if q < 38621153 then (q == 38538632) else (if q < 38689441 then (q == 38621153) else (q == 38689441))) else (if q < 38785853 then (q == 38718155) else (if q < 38813552 then (q == 38785853) else (q == 38813552))))))) else (if q < 39640076 then (if q < 39173669 then (if q < 38958971 then (if q < 38892541 then (if q < 38840528 then (q == 38834973) else (q == 38840528)) else (if q < 38900311 then (q == 38892541) else (if q < 38951684 then (q == 38900311) else (q == 38951684)))) else (if q < 39121002 then (if q < 39009359 then (q == 38958971) else (if q < 39094833 then (q == 39009359) else (q == 39094833))) else (if q < 39162554 then (q == 39121002) else (if q < 39165164 then (q == 39162554) else (q == 39165164))))) else (if q < 39368688 then (if q < 39180793 then (if q < 39174588 then (q == 39173669) else (q == 39174588)) else (if q < 39223824 then (q == 39180793) else (if q < 39286167 then (q == 39223824) else (q == 39286167)))) else (if q < 39533388 then (if q < 39402130 then (q == 39368688) else (if q < 39451533 then (q == 39402130) else (q == 39451533))) else (if q < 39551020 then (q == 39533388) else (if q < 39615874 then (q == 39551020) else (q == 39615874)))))) else (if q < 39921204 then (if q < 39742898 then (if q < 39701829 then (if q < 39699219 then (q == 39640076) else (q == 39699219)) else (if q < 39707774 then (q == 39701829) else (if q < 39727517 then (q == 39707774) else (q == 39727517)))) else (if q < 39816685 then (if q < 39756894 then (q == 39742898) else (if q < 39804217 then (q == 39756894) else (q == 39804217))) else (if q < 39844335 then (q == 39816685) else (if q < 39912699 then (q == 39844335) else (q == 39912699))))) else (if q < 40070094 then (if q < 39955460 then (if q < 39928328 then (q == 39921204) else (q == 39928328)) else (if q < 39971359 then (q == 39955460) else (if q < 40054429 then (q == 39971359) else (q == 40054429)))) else (if q < 40282890 then (if q < 40166072 then (q == 40070094) else (if q < 40261469 then (q == 40166072) else (q == 40261469))) else (if q < 40288445 then (q == 40282890) else (if q < 40298555 then (q == 40288445) else (q == 40298555)))))))) else (if q < 42150912 then (if q < 41258397 then (if q < 40816605 then (if q < 40610471 then (if q < 40455309 then (if q < 40363409 then (q == 40348228) else (q == 40363409)) else (if q < 40510862 then (q == 40455309) else (if q < 40588144 then (q == 40510862) else (q == 40588144)))) else (if q < 40628262 then (if q < 40622505 then (q == 40610471) else (if q < 40625652 then (q == 40622505) else (q == 40625652))) else (if q < 40704962 then (q == 40628262) else (if q < 40801964 then (q == 40704962) else (q == 40801964))))) else (if q < 41064207 then (if q < 40924337 then (if q < 40829073 then (q == 40816605) else (q == 40829073)) else (if q < 40976350 then (q == 40924337) else (if q < 41035980 then (q == 40976350) else (q == 41035980)))) else (if q < 41147136 then (if q < 41066817 then (q == 41064207) else (if q < 41087993 then (q == 41066817) else (q == 41087993))) else (if q < 41190815 then (q == 41147136) else (if q < 41204811 then (q == 41190815) else (q == 41204811)))))) else (if q < 41523250 then (if q < 41369121 then (if q < 41335679 then (if q < 41264602 then (q == 41258397) else (q == 41264602)) else (if q < 41358006 then (q == 41335679) else (if q < 41360616 then (q == 41358006) else (q == 41360616)))) else (if q < 41452497 then (if q < 41375797 then (q == 41369121) else (if q < 41403377 then (q == 41375797) else (q == 41403377))) else (if q < 41475736 then (q == 41452497) else (if q < 41518011 then (q == 41475736) else (q == 41518011))))) else (if q < 41938350 then (if q < 41811326 then (if q < 41723885 then (q == 41523250) else (q == 41723885)) else (if q < 41814352 then (q == 41811326) else (if q < 41936725 then (q == 41814352) else (q == 41936725)))) else (if q < 42012137 then (if q < 41986128 then (q == 41938350) else (if q < 41988738 then (q == 41986128) else (q == 41988738))) else (if q < 42073569 then (q == 42012137) else (if q < 42097109 then (q == 42073569) else (q == 42097109))))))) else (if q < 43259659 then (if q < 42783596 then (if q < 42372254 then (if q < 42265546 then (if q < 42249881 then (q == 42150912) else (q == 42249881)) else (if q < 42270785 then (q == 42265546) else (if q < 42276990 then (q == 42270785) else (q == 42276990)))) else (if q < 42671953 then (if q < 42372397 then (q == 42372254) else (if q < 42512124 then (q == 42372397) else (q == 42512124))) else (if q < 42706314 then (q == 42671953) else (if q < 42736273 then (q == 42706314) else (q == 42736273))))) else (if q < 42923653 then (if q < 42821104 then (if q < 42796064 then (q == 42783596) else (q == 42796064)) else (if q < 42823714 then (q == 42821104) else (if q < 42900414 then (q == 42823714) else (q == 42900414)))) else (if q < 43119932 then (if q < 43024525 then (q == 42923653) else (if q < 43119789 then (q == 43024525) else (q == 43119789))) else (if q < 43157100 then (q == 43119932) else (if q < 43171802 then (q == 43157100) else (q == 43171802)))))) else (if q < 43835495 then (if q < 43490241 then (if q < 43384642 then (if q < 43262269 then (q == 43259659) else (q == 43262269)) else (if q < 43419488 then (q == 43384642) else (if q < 43434045 then (q == 43419488) else (q == 43434045)))) else (if q < 43681731 then (if q < 43545026 then (q == 43490241) else (if q < 43671188 then (q == 43545026) else (q == 43671188))) else (if q < 43684341 then (q == 43681731) else (if q < 43718702 then (q == 43684341) else (q == 43718702))))) else (if q < 44237776 then (if q < 44132177 then (if q < 43903716 then (q == 43835495) else (q == 43903716)) else (if q < 44181580 then (q == 44132177) else (if q < 44184190 then (q == 44181580) else (q == 44184190)))) else (if q < 44292561 then (if q < 44243981 then (q == 44237776) else (if q < 44274050 then (q == 44243981) else (q == 44274050))) else (if q < 44431876 then (q == 44292561) else (if q < 44456206 then (q == 44431876) else (q == 44456206))))))))) else (if q < 50760994 then (if q < 47821441 then (if q < 46253297 then (if q < 45352552 then (if q < 45021585 then (if q < 44605017 then (if q < 44583030 then (q == 44567849) else (q == 44583030)) else (if q < 44867405 then (q == 44605017) else (if q < 44991516 then (q == 44867405) else (q == 44991516)))) else (if q < 45203741 then (if q < 45129648 then (q == 45021585) else (if q < 45195971 then (q == 45129648) else (q == 45195971))) else (if q < 45240909 then (q == 45203741) else (if q < 45351633 then (q == 45240909) else (q == 45351633))))) else (if q < 45919304 then (if q < 45685693 then (if q < 45468594 then (q == 45352552) else (q == 45468594)) else (if q < 45877183 then (q == 45685693) else (if q < 45879793 then (q == 45877183) else (q == 45879793)))) else (if q < 46046328 then (if q < 45943506 then (q == 45919304) else (if q < 46030947 then (q == 45943506) else (q == 46030947))) else (if q < 46099168 then (q == 46046328) else (if q < 46216129 then (q == 46099168) else (q == 46216129)))))) else (if q < 47279780 then (if q < 46666839 then (if q < 46373524 then (if q < 46357859 then (q == 46253297) else (q == 46357859)) else (if q < 46469502 then (q == 46373524) else (if q < 46651658 then (q == 46469502) else (q == 46651658)))) else (if q < 46931692 then (if q < 46688826 then (q == 46666839) else (if q < 46891574 then (q == 46688826) else (q == 46891574))) else (if q < 47102444 then (q == 46931692) else (if q < 47105394 then (q == 47102444) else (q == 47105394))))) else (if q < 47494245 then (if q < 47391423 then (if q < 47370247 then (q == 47279780) else (q == 47370247)) else (if q < 47435585 then (q == 47391423) else (if q < 47436361 then (q == 47435585) else (q == 47436361)))) else (if q < 47664046 then (if q < 47639109 then (q == 47494245) else (if q < 47653700 then (q == 47639109) else (q == 47653700))) else (if q < 47679227 then (q == 47664046) else (if q < 47701214 then (q == 47679227) else (q == 47701214))))))) else (if q < 49297896 then (if q < 48553311 then (if q < 48220288 then (if q < 48114756 then (if q < 48027315 then (q == 47821441) else (q == 48027315)) else (if q < 48117782 then (q == 48114756) else (if q < 48183120 then (q == 48117782) else (q == 48183120)))) else (if q < 48292168 then (if q < 48241780 then (q == 48220288) else (if q < 48275073 then (q == 48241780) else (q == 48275073))) else (if q < 48448749 then (q == 48292168) else (if q < 48550361 then (q == 48448749) else (q == 48550361))))) else (if q < 49004097 then (if q < 48568976 then (if q < 48565542 then (q == 48553311) else (q == 48565542)) else (if q < 48898683 then (q == 48568976) else (if q < 48975383 then (q == 48898683) else (q == 48975383)))) else (if q < 49099494 then (if q < 49039703 then (q == 49004097) else (if q < 49087026 then (q == 49039703) else (q == 49087026))) else (if q < 49127144 then (q == 49099494) else (if q < 49186253 then (q == 49127144) else (q == 49186253)))))) else (if q < 50084773 then (if q < 49646218 then (if q < 49475232 then (if q < 49337238 then (q == 49297896) else (q == 49337238)) else (if q < 49565699 then (q == 49475232) else (if q < 49631037 then (q == 49565699) else (q == 49631037)))) else (if q < 49926018 then (if q < 49668205 then (q == 49646218) else (if q < 49722918 then (q == 49668205) else (q == 49722918))) else (if q < 49987771 then (q == 49926018) else (if q < 50013459 then (q == 49987771) else (q == 50013459))))) else (if q < 50452014 then (if q < 50207146 then (if q < 50198641 then (q == 50084773) else (q == 50198641)) else (if q < 50259159 then (q == 50207146) else (if q < 50415740 then (q == 50259159) else (q == 50415740)))) else (if q < 50634170 then (if q < 50487620 then (q == 50452014) else (if q < 50547411 then (q == 50487620) else (q == 50547411))) else (if q < 50649351 then (q == 50634170) else (if q < 50735306 then (q == 50649351) else (q == 50735306)))))))) else (if q < 54361084 then (if q < 52394093 then (if q < 51646558 then (if q < 51199549 then (if q < 51087906 then (if q < 51006694 then (q == 50760994) else (q == 51006694)) else (if q < 51094135 then (q == 51087906) else (if q < 51170835 then (q == 51094135) else (q == 51170835)))) else (if q < 51381705 then (if q < 51294946 then (q == 51199549) else (if q < 51373935 then (q == 51294946) else (q == 51373935))) else (if q < 51532690 then (q == 51381705) else (if q < 51621621 then (q == 51532690) else (q == 51621621))))) else (if q < 52097268 then (if q < 51661739 then (if q < 51655063 then (q == 51646558) else (q == 51655063)) else (if q < 51954762 then (q == 51661739) else (if q < 52009827 then (q == 51954762) else (q == 52009827)))) else (if q < 52165632 then (if q < 52100294 then (q == 52097268) else (if q < 52121470 then (q == 52100294) else (q == 52121470))) else (if q < 52183223 then (q == 52165632) else (if q < 52224292 then (q == 52183223) else (q == 52224292)))))) else (if q < 53457744 then (if q < 52702297 then (if q < 52454611 then (if q < 52402598 then (q == 52394093) else (q == 52402598)) else (if q < 52535823 then (q == 52454611) else (if q < 52551488 then (q == 52535823) else (q == 52551488)))) else (if q < 53069538 then (if q < 52844803 then (q == 52702297) else (if q < 53022215 then (q == 52844803) else (q == 53022215))) else (if q < 53109656 then (q == 53069538) else (if q < 53283358 then (q == 53109656) else (q == 53283358))))) else (if q < 53817073 then (if q < 53613549 then (if q < 53548211 then (q == 53457744) else (q == 53548211)) else (if q < 53628730 then (q == 53613549) else (if q < 53705430 then (q == 53628730) else (q == 53705430)))) else (if q < 54150214 then (if q < 53857191 then (q == 53817073) else (if q < 54067285 then (q == 53857191) else (q == 54067285))) else (if q < 54205279 then (q == 54150214) else (if q < 54295746 then (q == 54205279) else (q == 54295746))))))) else (if q < 58469062 then (if q < 55900882 then (if q < 55076647 then (if q < 54523718 then (if q < 54470132 then (q == 54361084) else (q == 54470132)) else (if q < 54717818 then (q == 54523718) else (if q < 54989206 then (q == 54717818) else (q == 54989206)))) else (if q < 55277458 then (if q < 55153347 then (q == 55076647) else (if q < 55217667 then (q == 55153347) else (q == 55217667))) else (if q < 55515202 then (q == 55277458) else (if q < 55824182 then (q == 55515202) else (q == 55824182))))) else (if q < 56437123 then (if q < 56165735 then (if q < 55971635 then (q == 55900882) else (q == 55971635)) else (if q < 56262737 then (q == 56165735) else (if q < 56385110 then (q == 56262737) else (q == 56385110)))) else (if q < 56913270 then (if q < 56684809 then (q == 56437123) else (if q < 56719170 then (q == 56684809) else (q == 56719170))) else (if q < 57184658 then (q == 56913270) else (if q < 58132726 then (q == 57184658) else (q == 58132726)))))) else (if q < 62566167 then (if q < 60664514 then (if q < 59916979 then (if q < 58880261 then (q == 58469062) else (q == 58880261)) else (if q < 59932160 then (q == 59916979) else (if q < 60370715 then (q == 59932160) else (q == 60370715)))) else (if q < 61380077 then (if q < 60701682 then (q == 60664514) else (if q < 61292636 then (q == 60701682) else (q == 61292636))) else (if q < 61818632 then (q == 61380077) else (if q < 62127612 then (q == 61818632) else (q == 62127612))))) else (if q < 64647026 then (if q < 62988239 then (if q < 62740553 then (q == 62566167) else (q == 62740553)) else (if q < 63488088 then (q == 62988239) else (if q < 64436156 then (q == 63488088) else (q == 64436156)))) else (if q < 66548679 then (if q < 65183691 then (q == 64647026) else (if q < 66110124 then (q == 65183691) else (q == 66110124))) else (if q < 67470600 then (q == 66548679) else (if q < 69166203 then (q == 67470600) else (q == 69166203))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up3 : scan (rejectedDemand queries 243357760 14352635 hit3) (upCost.drop 0) 3 64628924 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk0 : scan (hit3) (downCost.drop 17) 2 69166203 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk1 : scan (hit3) (downCost.drop 17) 1 49634250 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk2 : scan (hit3) (downCost.drop 16) 2 69166203 0 = false := by
  change scan (hit3) (19531953 :: downCost.drop 17) 2 69166203 0 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 17) 2 69166203 0
    (by decide) (by decide) down3Chunk0 down3Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk3 : scan (hit3) (downCost.drop 16) 1 49933769 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk4 : scan (hit3) (downCost.drop 15) 2 69166203 0 = false := by
  change scan (hit3) (19232434 :: downCost.drop 16) 2 69166203 0 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 16) 2 69166203 0
    (by decide) (by decide) down3Chunk2 down3Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk5 : scan (hit3) (downCost.drop 15) 1 50425222 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk6 : scan (hit3) (downCost.drop 14) 2 69166203 0 = false := by
  change scan (hit3) (18740981 :: downCost.drop 15) 2 69166203 0 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 15) 2 69166203 0
    (by decide) (by decide) down3Chunk4 down3Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk7 : scan (hit3) (downCost.drop 14) 1 50970558 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk8 : scan (hit3) (downCost.drop 13) 2 69166203 0 = false := by
  change scan (hit3) (18195645 :: downCost.drop 14) 2 69166203 0 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 14) 2 69166203 0
    (by decide) (by decide) down3Chunk6 down3Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk9 : scan (hit3) (downCost.drop 13) 1 51164964 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk10 : scan (hit3) (downCost.drop 12) 2 69166203 0 = false := by
  change scan (hit3) (18001239 :: downCost.drop 13) 2 69166203 0 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 13) 2 69166203 0
    (by decide) (by decide) down3Chunk8 down3Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk11 : scan (hit3) (downCost.drop 12) 1 52238215 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk12 : scan (hit3) (downCost.drop 11) 2 69166203 0 = false := by
  change scan (hit3) (16927988 :: downCost.drop 12) 2 69166203 0 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 12) 2 69166203 0
    (by decide) (by decide) down3Chunk10 down3Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk13 : scan (hit3) (downCost.drop 11) 1 52474151 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk14 : scan (hit3) (downCost.drop 10) 2 69166203 0 = false := by
  change scan (hit3) (16692052 :: downCost.drop 11) 2 69166203 0 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 11) 2 69166203 0
    (by decide) (by decide) down3Chunk12 down3Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk15 : scan (hit3) (downCost.drop 10) 1 52968528 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk16 : scan (hit3) (downCost.drop 9) 2 69166203 0 = false := by
  change scan (hit3) (16197675 :: downCost.drop 10) 2 69166203 0 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 10) 2 69166203 0
    (by decide) (by decide) down3Chunk14 down3Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk17 : scan (hit3) (downCost.drop 9) 1 53227281 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk18 : scan (hit3) (downCost.drop 8) 2 69166203 0 = false := by
  change scan (hit3) (15938922 :: downCost.drop 9) 2 69166203 0 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 9) 2 69166203 0
    (by decide) (by decide) down3Chunk16 down3Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk19 : scan (hit3) (downCost.drop 8) 1 54951782 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk20 : scan (hit3) (downCost.drop 7) 2 69166203 0 = false := by
  change scan (hit3) (14214421 :: downCost.drop 8) 2 69166203 0 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 8) 2 69166203 0
    (by decide) (by decide) down3Chunk18 down3Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk21 : scan (hit3) (downCost.drop 7) 1 56997007 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk22 : scan (hit3) (downCost.drop 6) 2 69166203 0 = false := by
  change scan (hit3) (12169196 :: downCost.drop 7) 2 69166203 0 = false
  exact scan_reassemble (hit3) 12169196 (downCost.drop 7) 2 69166203 0
    (by decide) (by decide) down3Chunk20 down3Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk23 : scan (hit3) (downCost.drop 6) 1 57756442 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk24 : scan (hit3) (downCost.drop 5) 2 69166203 0 = false := by
  change scan (hit3) (11409761 :: downCost.drop 6) 2 69166203 0 = false
  exact scan_reassemble (hit3) 11409761 (downCost.drop 6) 2 69166203 0
    (by decide) (by decide) down3Chunk22 down3Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk25 : scan (hit3) (downCost.drop 5) 1 58151528 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk26 : scan (hit3) (downCost.drop 4) 2 69166203 0 = false := by
  change scan (hit3) (11014675 :: downCost.drop 5) 2 69166203 0 = false
  exact scan_reassemble (hit3) 11014675 (downCost.drop 5) 2 69166203 0
    (by decide) (by decide) down3Chunk24 down3Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk27 : scan (hit3) (downCost.drop 4) 1 58973349 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk28 : scan (hit3) (downCost.drop 3) 2 69166203 0 = false := by
  change scan (hit3) (10192854 :: downCost.drop 4) 2 69166203 0 = false
  exact scan_reassemble (hit3) 10192854 (downCost.drop 4) 2 69166203 0
    (by decide) (by decide) down3Chunk26 down3Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk29 : scan (hit3) (downCost.drop 3) 1 60287987 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk30 : scan (hit3) (downCost.drop 2) 2 69166203 0 = false := by
  change scan (hit3) (8878216 :: downCost.drop 3) 2 69166203 0 = false
  exact scan_reassemble (hit3) 8878216 (downCost.drop 3) 2 69166203 0
    (by decide) (by decide) down3Chunk28 down3Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk31 : scan (hit3) (downCost.drop 2) 1 60748795 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk32 : scan (hit3) (downCost.drop 1) 2 69166203 0 = false := by
  change scan (hit3) (8417408 :: downCost.drop 2) 2 69166203 0 = false
  exact scan_reassemble (hit3) 8417408 (downCost.drop 2) 2 69166203 0
    (by decide) (by decide) down3Chunk30 down3Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk33 : scan (hit3) (downCost.drop 1) 1 63230976 5935227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3 : scan (hit3) (downCost.drop 0) 2 69166203 0 = false := by
  change scan (hit3) (5935227 :: downCost.drop 1) 2 69166203 0 = false
  exact scan_reassemble (hit3) 5935227 (downCost.drop 1) 2 69166203 0
    (by decide) (by decide) down3Chunk32 down3Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=3) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 243357760 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 243357760 78981559 2 3 14352635 9815356 downCost upCost queries hit3 downOrder upOrder qBound
  · exact floor ([5935227,8417408] : List ℕ).toFinset downCost.toFinset 2 8417408 14352635
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2057329,3505246,4252781] : List ℕ).toFinset upCost.toFinset 3 4252781 9815356
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up3
  · simpa only [List.drop_zero] using down3
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=3 := by omega
  exact row3 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := SparseExchangePoints.answer
