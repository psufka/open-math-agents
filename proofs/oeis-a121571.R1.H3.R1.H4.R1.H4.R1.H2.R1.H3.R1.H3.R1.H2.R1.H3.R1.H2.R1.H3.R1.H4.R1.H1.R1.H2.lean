import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def queries : List ℕ := [322421973,323544330,326724050,326833484,326864294,327126751,329594216,329747681]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 251775168+77972513 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 28559601 then (if q < 22908610 then (if q < 21038718 then (if q < 19999058 then (if q < 19596357 then (if q < 19287314 then (if q < 19191038 then (if q < 19160828 then (if q < 19090872 then (q == 19088262) else (if q < 19146799 then (q == 19090872) else (q == 19146799))) else (if q < 19177609 then (q == 19160828) else (if q < 19187235 then (q == 19177609) else (q == 19187235)))) else (if q < 19270262 then (if q < 19252166 then (q == 19191038) else (if q < 19265826 then (q == 19252166) else (q == 19265826))) else (if q < 19276792 then (q == 19270262) else (if q < 19277435 then (q == 19276792) else (q == 19277435))))) else (if q < 19406070 then (if q < 19344503 then (if q < 19301072 then (q == 19287314) else (if q < 19329455 then (q == 19301072) else (q == 19329455))) else (if q < 19375260 then (q == 19344503) else (if q < 19396016 then (q == 19375260) else (q == 19396016)))) else (if q < 19524179 then (if q < 19417069 then (q == 19406070) else (if q < 19440066 then (q == 19417069) else (q == 19440066))) else (if q < 19557313 then (if q < 19526503 then (q == 19524179) else (q == 19526503)) else (if q < 19563529 then (q == 19557313) else (q == 19563529)))))) else (if q < 19754933 then (if q < 19701377 then (if q < 19652257 then (if q < 19601468 then (q == 19596357) else (if q < 19614299 then (q == 19601468) else (q == 19614299))) else (if q < 19668527 then (q == 19652257) else (if q < 19677644 then (q == 19668527) else (q == 19677644)))) else (if q < 19729546 then (if q < 19705791 then (q == 19701377) else (if q < 19723733 then (q == 19705791) else (q == 19723733))) else (if q < 19752640 then (if q < 19736601 then (q == 19729546) else (q == 19736601)) else (if q < 19754543 then (q == 19752640) else (q == 19754543))))) else (if q < 19906105 then (if q < 19819770 then (if q < 19781305 then (q == 19754933) else (if q < 19784900 then (q == 19781305) else (q == 19784900))) else (if q < 19852598 then (q == 19819770) else (if q < 19894334 then (q == 19852598) else (q == 19894334)))) else (if q < 19940540 then (if q < 19925144 then (q == 19906105) else (if q < 19934770 then (q == 19925144) else (q == 19934770))) else (if q < 19963620 then (if q < 19962032 then (q == 19940540) else (q == 19962032)) else (if q < 19992842 then (q == 19963620) else (q == 19992842))))))) else (if q < 20520528 then (if q < 20255299 then (if q < 20049753 then (if q < 20026937 then (if q < 20017000 then (q == 19999058) else (if q < 20024327 then (q == 20017000) else (q == 20024327))) else (if q < 20034849 then (q == 20026937) else (if q < 20047143 then (q == 20034849) else (q == 20047143)))) else (if q < 20159187 then (if q < 20094005 then (q == 20049753) else (if q < 20156577 then (q == 20094005) else (q == 20156577))) else (if q < 20187601 then (if q < 20187387 then (q == 20159187) else (q == 20187387)) else (if q < 20189997 then (q == 20187601) else (q == 20189997))))) else (if q < 20399149 then (if q < 20289180 then (if q < 20271071 then (q == 20255299) else (if q < 20271714 then (q == 20271071) else (q == 20271714))) else (if q < 20380284 then (q == 20289180) else (if q < 20382714 then (q == 20380284) else (q == 20382714)))) else (if q < 20425179 then (if q < 20399792 then (q == 20399149) else (if q < 20424536 then (q == 20399792) else (q == 20424536))) else (if q < 20452454 then (if q < 20449844 then (q == 20425179) else (q == 20449844)) else (if q < 20489718 then (q == 20452454) else (q == 20489718)))))) else (if q < 20808254 then (if q < 20709567 then (if q < 20608745 then (if q < 20536179 then (q == 20520528) else (if q < 20600133 then (q == 20536179) else (q == 20600133))) else (if q < 20638955 then (q == 20608745) else (if q < 20688075 then (q == 20638955) else (q == 20688075)))) else (if q < 20748989 then (if q < 20718179 then (q == 20709567) else (if q < 20740377 then (q == 20718179) else (q == 20740377))) else (if q < 20792420 then (if q < 20782985 then (q == 20748989) else (q == 20782985)) else (if q < 20797288 then (q == 20792420) else (q == 20797288))))) else (if q < 21002834 then (if q < 20906722 then (if q < 20841540 then (q == 20808254) else (if q < 20864986 then (q == 20841540) else (q == 20864986))) else (if q < 20937532 then (q == 20906722) else (if q < 20974420 then (q == 20937532) else (q == 20974420)))) else (if q < 21018606 then (if q < 21005230 then (q == 21002834) else (if q < 21011446 then (q == 21005230) else (q == 21011446))) else (if q < 21021216 then (if q < 21019117 then (q == 21018606) else (q == 21019117)) else (if q < 21036715 then (q == 21021216) else (q == 21036715)))))))) else (if q < 21930611 then (if q < 21420775 then (if q < 21202850 then (if q < 21149294 then (if q < 21127819 then (if q < 21049385 then (q == 21038718) else (if q < 21062216 then (q == 21049385) else (q == 21062216))) else (if q < 21128551 then (q == 21127819) else (if q < 21146684 then (q == 21128551) else (q == 21146684)))) else (if q < 21172071 then (if q < 21159361 then (q == 21149294) else (if q < 21171650 then (q == 21159361) else (q == 21171650))) else (if q < 21199989 then (if q < 21174681 then (q == 21172071) else (q == 21174681)) else (if q < 21202460 then (q == 21199989) else (q == 21202460))))) else (if q < 21274847 then (if q < 21267310 then (if q < 21232817 then (q == 21202850) else (if q < 21237253 then (q == 21232817) else (q == 21237253))) else (if q < 21267687 then (q == 21267310) else (if q < 21268063 then (q == 21267687) else (q == 21268063)))) else (if q < 21373061 then (if q < 21283459 then (q == 21274847) else (if q < 21342251 then (q == 21283459) else (q == 21342251))) else (if q < 21386490 then (if q < 21384060 then (q == 21373061) else (q == 21384060)) else (if q < 21411537 then (q == 21386490) else (q == 21411537)))))) else (if q < 21635304 then (if q < 21493494 then (if q < 21436924 then (if q < 21421818 then (q == 21420775) else (if q < 21428312 then (q == 21421818) else (q == 21428312))) else (if q < 21464917 then (q == 21436924) else (if q < 21490186 then (q == 21464917) else (q == 21490186)))) else (if q < 21530520 then (if q < 21495060 then (q == 21493494) else (if q < 21524304 then (q == 21495060) else (q == 21524304))) else (if q < 21604494 then (if q < 21539955 then (q == 21530520) else (q == 21539955)) else (if q < 21612521 then (q == 21604494) else (q == 21612521))))) else (if q < 21786761 then (if q < 21721955 then (if q < 21635518 then (q == 21635304) else (if q < 21719631 then (q == 21635518) else (q == 21719631))) else (if q < 21752765 then (q == 21721955) else (if q < 21786253 then (q == 21752765) else (q == 21786253)))) else (if q < 21873096 then (if q < 21796920 then (q == 21786761) else (if q < 21809751 then (q == 21796920) else (q == 21809751))) else (if q < 21907531 then (if q < 21897761 then (q == 21873096) else (q == 21897761)) else (if q < 21919185 then (q == 21907531) else (q == 21919185))))))) else (if q < 22385449 then (if q < 22212452 then (if q < 22060996 then (if q < 22015222 then (if q < 21949995 then (q == 21930611) else (if q < 21950385 then (q == 21949995) else (q == 21950385))) else (if q < 22030994 then (q == 22015222) else (if q < 22051106 then (q == 22030994) else (q == 22051106)))) else (if q < 22135992 then (if q < 22130952 then (q == 22060996) else (if q < 22133562 then (q == 22130952) else (q == 22133562))) else (if q < 22161075 then (if q < 22159072 then (q == 22135992) else (q == 22159072)) else (if q < 22184459 then (q == 22161075) else (q == 22184459))))) else (if q < 22271196 then (if q < 22242996 then (if q < 22240386 then (q == 22212452) else (if q < 22242595 then (q == 22240386) else (q == 22242595))) else (if q < 22245205 then (q == 22242996) else (if q < 22256171 then (q == 22245205) else (q == 22256171)))) else (if q < 22289457 then (if q < 22273806 then (q == 22271196) else (if q < 22287235 then (q == 22273806) else (q == 22287235))) else (if q < 22354639 then (if q < 22352029 then (q == 22289457) else (q == 22352029)) else (if q < 22382839 then (q == 22354639) else (q == 22382839)))))) else (if q < 22645296 then (if q < 22536263 then (if q < 22467034 then (if q < 22440700 then (q == 22385449) else (if q < 22466523 then (q == 22440700) else (q == 22466523))) else (if q < 22484465 then (q == 22467034) else (if q < 22533653 then (q == 22484465) else (q == 22533653)))) else (if q < 22607278 then (if q < 22575736 then (q == 22536263) else (if q < 22576468 then (q == 22575736) else (q == 22576468))) else (if q < 22619988 then (if q < 22612543 then (q == 22607278) else (q == 22612543)) else (if q < 22637930 then (q == 22619988) else (q == 22637930))))) else (if q < 22798641 then (if q < 22685170 then (if q < 22647906 then (q == 22645296) else (if q < 22655066 then (q == 22647906) else (q == 22655066))) else (if q < 22715980 then (q == 22685170) else (if q < 22722764 then (q == 22715980) else (q == 22722764)))) else (if q < 22869735 then (if q < 22808531 then (q == 22798641) else (if q < 22831977 then (q == 22808531) else (q == 22831977))) else (if q < 22881097 then (if q < 22876229 then (q == 22869735) else (q == 22876229)) else (if q < 22895004 then (q == 22881097) else (q == 22895004))))))))) else (if q < 25448226 then (if q < 24018097 then (if q < 23378528 then (if q < 23073384 then (if q < 22978437 then (if q < 22919919 then (if q < 22909266 then (q == 22908610) else (if q < 22917309 then (q == 22909266) else (q == 22917309))) else (if q < 22941411 then (q == 22919919) else (if q < 22972221 then (q == 22941411) else (q == 22972221)))) else (if q < 23018700 then (if q < 22990531 then (q == 22978437) else (if q < 23003706 then (q == 22990531) else (q == 23003706))) else (if q < 23049510 then (if q < 23021341 then (q == 23018700) else (q == 23021341)) else (if q < 23070774 then (q == 23049510) else (q == 23070774))))) else (if q < 23250450 then (if q < 23214569 then (if q < 23143340 then (q == 23073384) else (if q < 23173463 then (q == 23143340) else (q == 23173463))) else (if q < 23234170 then (q == 23214569) else (if q < 23234678 then (q == 23234170) else (q == 23234678)))) else (if q < 23283798 then (if q < 23252774 then (q == 23250450) else (if q < 23283584 then (q == 23252774) else (q == 23283584))) else (if q < 23324003 then (if q < 23311967 then (q == 23283798) else (q == 23311967)) else (if q < 23354813 then (q == 23324003) else (q == 23354813)))))) else (if q < 23688946 then (if q < 23578869 then (if q < 23470299 then (if q < 23385413 then (q == 23378528) else (if q < 23403915 then (q == 23385413) else (q == 23403915))) else (if q < 23478911 then (q == 23470299) else (if q < 23546041 then (q == 23478911) else (q == 23546041)))) else (if q < 23623764 then (if q < 23579512 then (q == 23578869) else (if q < 23617270 then (q == 23579512) else (q == 23617270))) else (if q < 23667454 then (if q < 23632376 then (q == 23623764) else (q == 23632376)) else (if q < 23688303 then (q == 23667454) else (q == 23688303))))) else (if q < 23889283 then (if q < 23735152 then (if q < 23719113 then (q == 23688946) else (if q < 23719756 then (q == 23719113) else (q == 23719756))) else (if q < 23820919 then (q == 23735152) else (if q < 23888617 then (q == 23820919) else (q == 23888617)))) else (if q < 23981570 then (if q < 23920998 then (q == 23889283) else (if q < 23932382 then (q == 23920998) else (q == 23932382))) else (if q < 23997985 then (if q < 23982213 then (q == 23981570) else (q == 23982213)) else (if q < 24017361 then (q == 23997985) else (q == 24017361))))))) else (if q < 24729105 then (if q < 24365226 then (if q < 24151450 then (if q < 24102983 then (if q < 24042748 then (q == 24018097) else (if q < 24085847 then (q == 24042748) else (q == 24085847))) else (if q < 24126063 then (q == 24102983) else (if q < 24134915 then (q == 24126063) else (q == 24134915)))) else (if q < 24256448 then (if q < 24246558 then (q == 24151450) else (if q < 24254226 then (q == 24246558) else (q == 24254226))) else (if q < 24329014 then (if q < 24326404 then (q == 24256448) else (q == 24326404)) else (if q < 24356527 then (q == 24329014) else (q == 24356527))))) else (if q < 24482687 then (if q < 24438448 then (if q < 24407691 then (q == 24365226) else (if q < 24435838 then (q == 24407691) else (q == 24435838))) else (if q < 24466648 then (q == 24438448) else (if q < 24469258 then (q == 24466648) else (q == 24469258)))) else (if q < 24591257 then (if q < 24507770 then (q == 24482687) else (if q < 24518691 then (q == 24507770) else (q == 24518691))) else (if q < 24679917 then (if q < 24636152 then (q == 24591257) else (q == 24636152)) else (if q < 24700691 then (q == 24679917) else (q == 24700691)))))) else (if q < 25140454 then (if q < 24882450 then (if q < 24765632 then (if q < 24731501 then (q == 24729105) else (if q < 24731715 then (q == 24731501) else (q == 24731715))) else (if q < 24833330 then (q == 24765632) else (if q < 24833382 then (q == 24833330) else (q == 24833382)))) else (if q < 25003728 then (if q < 24993958 then (q == 24882450) else (if q < 25001118 then (q == 24993958) else (q == 25001118))) else (if q < 25112761 then (if q < 25110331 then (q == 25003728) else (q == 25110331)) else (if q < 25115371 then (q == 25112761) else (q == 25115371))))) else (if q < 25266226 then (if q < 25219765 then (if q < 25154583 then (q == 25140454) else (if q < 25157193 then (q == 25154583) else (q == 25157193))) else (if q < 25250575 then (q == 25219765) else (if q < 25257272 then (q == 25250575) else (q == 25257272)))) else (if q < 25338792 then (if q < 25268836 then (q == 25266226) else (if q < 25337200 then (q == 25268836) else (q == 25337200))) else (if q < 25368915 then (if q < 25340795 then (q == 25338792) else (q == 25340795)) else (if q < 25445902 then (q == 25368915) else (q == 25445902)))))))) else (if q < 27111684 then (if q < 26101906 then (if q < 25779432 then (if q < 25580865 then (if q < 25481039 then (if q < 25450229 then (q == 25448226) else (if q < 25479036 then (q == 25450229) else (q == 25479036))) else (if q < 25490665 then (q == 25481039) else (if q < 25513032 then (q == 25490665) else (q == 25513032)))) else (if q < 25741493 then (if q < 25599367 then (q == 25580865) else (if q < 25702143 then (q == 25599367) else (q == 25702143))) else (if q < 25751263 then (if q < 25743496 then (q == 25741493) else (q == 25743496)) else (if q < 25768765 then (q == 25751263) else (q == 25768765))))) else (if q < 25932507 then (if q < 25887989 then (if q < 25792263 then (q == 25779432) else (if q < 25855608 then (q == 25792263) else (q == 25855608))) else (if q < 25901697 then (q == 25887989) else (if q < 25904728 then (q == 25901697) else (q == 25904728)))) else (if q < 26004807 then (if q < 25932897 then (q == 25932507) else (if q < 25955687 then (q == 25932897) else (q == 25955687))) else (if q < 26084735 then (if q < 26013506 then (q == 26004807) else (q == 26013506)) else (if q < 26088330 then (q == 26084735) else (q == 26088330)))))) else (if q < 26493427 then (if q < 26238200 then (if q < 26197764 then (if q < 26166971 then (q == 26101906) else (if q < 26194964 then (q == 26166971) else (q == 26194964))) else (if q < 26213549 then (q == 26197764) else (if q < 26228574 then (q == 26213549) else (q == 26228574)))) else (if q < 26449035 then (if q < 26330367 then (q == 26238200) else (if q < 26353183 then (q == 26330367) else (q == 26353183))) else (if q < 26462617 then (if q < 26449678 then (q == 26449035) else (q == 26449678)) else (if q < 26491031 then (q == 26462617) else (q == 26491031))))) else (if q < 26703222 then (if q < 26603143 then (if q < 26558248 then (q == 26493427) else (if q < 26602500 then (q == 26558248) else (q == 26602500))) else (if q < 26667682 then (q == 26603143) else (if q < 26698492 then (q == 26667682) else (q == 26698492)))) else (if q < 26849441 then (if q < 26755884 then (q == 26703222) else (if q < 26781153 then (q == 26755884) else (q == 26781153))) else (if q < 26960949 then (if q < 26891122 then (q == 26849441) else (q == 26891122)) else (if q < 27100718 then (q == 26960949) else (q == 27100718))))))) else (if q < 27708484 then (if q < 27350035 then (if q < 27216682 then (if q < 27197081 then (if q < 27114294 then (q == 27111684) else (if q < 27196570 then (q == 27114294) else (q == 27196570))) else (if q < 27199180 then (q == 27197081) else (if q < 27210152 then (q == 27199180) else (q == 27210152)))) else (if q < 27305783 then (if q < 27224263 then (q == 27216682) else (if q < 27240962 then (q == 27224263) else (q == 27240962))) else (if q < 27335906 then (if q < 27306515 then (q == 27305783) else (q == 27306515)) else (if q < 27337325 then (q == 27335906) else (q == 27337325))))) else (if q < 27503419 then (if q < 27446027 then (if q < 27352645 then (q == 27350035) else (if q < 27415217 then (q == 27352645) else (q == 27415217))) else (if q < 27452724 then (q == 27446027) else (if q < 27461423 then (q == 27452724) else (q == 27461423)))) else (if q < 27614888 then (if q < 27536247 then (q == 27503419) else (if q < 27599782 then (q == 27536247) else (q == 27599782))) else (if q < 27676491 then (if q < 27645681 then (q == 27614888) else (q == 27645681)) else (if q < 27687490 then (q == 27676491) else (q == 27687490)))))) else (if q < 28229070 then (if q < 27964217 then (if q < 27861829 then (if q < 27796924 then (q == 27708484) else (if q < 27827734 then (q == 27796924) else (q == 27827734))) else (if q < 27903510 then (q == 27861829) else (if q < 27938948 then (q == 27903510) else (q == 27938948)))) else (if q < 28090191 then (if q < 27971798 then (q == 27964217) else (if q < 27980497 then (q == 27971798) else (q == 27980497))) else (if q < 28208958 then (if q < 28133962 then (q == 28090191) else (q == 28133962)) else (if q < 28210961 then (q == 28208958) else (q == 28210961))))) else (if q < 28362423 then (if q < 28297358 then (if q < 28234041 then (q == 28229070) else (if q < 28236651 then (q == 28234041) else (q == 28236651))) else (if q < 28320174 then (q == 28297358) else (if q < 28339039 then (q == 28320174) else (q == 28339039)))) else (if q < 28436992 then (if q < 28364426 then (q == 28362423) else (if q < 28429608 then (q == 28364426) else (q == 28429608))) else (if q < 28546426 then (if q < 28460418 then (q == 28436992) else (q == 28460418)) else (if q < 28548635 then (q == 28546426) else (q == 28548635)))))))))) else (if q < 35289925 then (if q < 31816462 then (if q < 30220712 then (if q < 29309746 then (if q < 28984186 then (if q < 28748144 then (if q < 28662429 then (if q < 28577236 then (q == 28559601) else (if q < 28658069 then (q == 28577236) else (q == 28658069))) else (if q < 28688879 then (q == 28662429) else (if q < 28722875 then (q == 28688879) else (q == 28722875)))) else (if q < 28864962 then (if q < 28815894 then (q == 28748144) else (if q < 28839693 then (q == 28815894) else (q == 28839693))) else (if q < 28958496 then (if q < 28951336 then (q == 28864962) else (q == 28951336)) else (if q < 28976605 then (q == 28958496) else (q == 28976605))))) else (if q < 29184527 then (if q < 29111961 then (if q < 29067709 then (q == 28984186) else (if q < 29086574 then (q == 29067709) else (q == 29086574))) else (if q < 29135407 then (q == 29111961) else (if q < 29177143 then (q == 29135407) else (q == 29177143)))) else (if q < 29244841 then (if q < 29207953 then (q == 29184527) else (if q < 29223349 then (q == 29207953) else (q == 29223349))) else (if q < 29293961 then (if q < 29275651 then (q == 29244841) else (q == 29275651)) else (if q < 29307136 then (q == 29293961) else (q == 29307136)))))) else (if q < 29882942 then (if q < 29470410 then (if q < 29376814 then (if q < 29324771 then (q == 29309746) else (if q < 29351427 then (q == 29324771) else (q == 29351427))) else (if q < 29419715 then (q == 29376814) else (if q < 29428414 then (q == 29419715) else (q == 29428414)))) else (if q < 29581879 then (if q < 29538108 then (q == 29470410) else (if q < 29563377 then (q == 29538108) else (q == 29563377))) else (if q < 29681958 then (if q < 29587228 then (q == 29581879) else (q == 29587228)) else (if q < 29870501 then (q == 29681958) else (q == 29870501))))) else (if q < 30070842 then (if q < 29992376 then (if q < 29970884 then (q == 29882942) else (if q < 29987319 then (q == 29970884) else (q == 29987319))) else (if q < 30023186 then (q == 29992376) else (if q < 30067247 then (q == 30023186) else (q == 30067247)))) else (if q < 30175949 then (if q < 30098962 then (q == 30070842) else (if q < 30124349 then (q == 30098962) else (q == 30124349))) else (if q < 30196061 then (if q < 30180276 then (q == 30175949) else (q == 30180276)) else (if q < 30211086 then (q == 30196061) else (q == 30211086))))))) else (if q < 31060414 then (if q < 30559878 then (if q < 30429493 then (if q < 30329414 then (if q < 30285643 then (q == 30220712) else (if q < 30312879 then (q == 30285643) else (q == 30312879))) else (if q < 30403983 then (q == 30329414) else (if q < 30406413 then (q == 30403983) else (q == 30406413)))) else (if q < 30513417 then (if q < 30432103 then (q == 30429493) else (if q < 30473543 then (q == 30432103) else (q == 30473543))) else (if q < 30544227 then (if q < 30515626 then (q == 30513417) else (q == 30515626)) else (if q < 30557656 then (q == 30544227) else (q == 30557656))))) else (if q < 30741878 then (if q < 30655870 then (if q < 30625060 then (q == 30559878) else (if q < 30632444 then (q == 30625060) else (q == 30632444))) else (if q < 30685734 then (q == 30655870) else (if q < 30711121 then (q == 30685734) else (q == 30711121)))) else (if q < 30831953 then (if q < 30772688 then (q == 30741878) else (if q < 30806684 then (q == 30772688) else (q == 30806684))) else (if q < 30943596 then (if q < 30918327 then (q == 30831953) else (q == 30918327)) else (if q < 31035145 then (q == 30943596) else (q == 31035145)))))) else (if q < 31418801 then (if q < 31260952 then (if q < 31190340 then (if q < 31083230 then (q == 31060414) else (if q < 31151518 then (q == 31083230) else (q == 31151518))) else (if q < 31192664 then (q == 31190340) else (if q < 31223474 then (q == 31192664) else (q == 31223474)))) else (if q < 31318418 then (if q < 31291762 then (q == 31260952) else (if q < 31307158 then (q == 31291762) else (q == 31307158))) else (if q < 31413761 then (if q < 31343805 then (q == 31318418) else (q == 31343805)) else (if q < 31416371 then (q == 31413761) else (q == 31416371))))) else (if q < 31525805 then (if q < 31485931 then (if q < 31435236 then (q == 31418801) else (if q < 31460623 then (q == 31435236) else (q == 31460623))) else (if q < 31518759 then (q == 31485931) else (if q < 31523195 then (q == 31518759) else (q == 31523195)))) else (if q < 31556615 then (if q < 31554005 then (q == 31525805) else (if q < 31554219 then (q == 31554005) else (q == 31554219))) else (if q < 31628193 then (if q < 31572266 then (q == 31556615) else (q == 31572266)) else (if q < 31659003 then (q == 31628193) else (q == 31659003)))))))) else (if q < 33402227 then (if q < 32708869 then (if q < 32208158 then (if q < 32005573 then (if q < 31921460 then (if q < 31819072 then (q == 31816462) else (if q < 31844341 then (q == 31819072) else (q == 31844341))) else (if q < 31937875 then (q == 31921460) else (if q < 31954310 then (q == 31937875) else (q == 31954310)))) else (if q < 32091340 then (if q < 32054693 then (q == 32005573) else (if q < 32065953 then (q == 32054693) else (q == 32065953))) else (if q < 32163906 then (if q < 32159038 then (q == 32091340) else (q == 32159038)) else (if q < 32182771 then (q == 32163906) else (q == 32182771))))) else (if q < 32406538 then (if q < 32279870 then (if q < 32266294 then (q == 32208158) else (if q < 32273340 then (q == 32266294) else (q == 32273340))) else (if q < 32304150 then (q == 32279870) else (if q < 32375728 then (q == 32304150) else (q == 32375728)))) else (if q < 32599435 then (if q < 32531147 then (q == 32406538) else (if q < 32566607 then (q == 32531147) else (q == 32566607))) else (if q < 32668995 then (if q < 32640581 then (q == 32599435) else (q == 32640581)) else (if q < 32671391 then (q == 32668995) else (q == 32671391)))))) else (if q < 33094473 then (if q < 32941008 then (if q < 32861678 then (if q < 32739679 then (q == 32708869) else (if q < 32753108 then (q == 32739679) else (q == 32753108))) else (if q < 32906573 then (q == 32861678) else (if q < 32933848 then (q == 32906573) else (q == 32933848)))) else (if q < 33001922 then (if q < 32966698 then (q == 32941008) else (if q < 32971112 then (q == 32966698) else (q == 32971112))) else (if q < 33027405 then (if q < 33002136 then (q == 33001922) else (q == 33002136)) else (if q < 33050221 then (q == 33027405) else (q == 33050221))))) else (if q < 33276473 then (if q < 33190465 then (if q < 33159655 then (q == 33094473) else (if q < 33167039 then (q == 33159655) else (q == 33167039))) else (if q < 33264379 then (q == 33190465) else (if q < 33274149 then (q == 33264379) else (q == 33274149)))) else (if q < 33292258 then (if q < 33278682 then (q == 33276473) else (if q < 33289648 then (q == 33278682) else (q == 33289648))) else (if q < 33385792 then (if q < 33307283 then (q == 33292258) else (q == 33307283)) else (if q < 33388116 then (q == 33385792) else (q == 33388116))))))) else (if q < 34268155 then (if q < 33749457 then (if q < 33569740 then (if q < 33452922 then (if q < 33418926 then (q == 33402227) else (if q < 33427614 then (q == 33418926) else (q == 33427614))) else (if q < 33502610 then (q == 33452922) else (if q < 33539257 then (q == 33502610) else (q == 33539257)))) else (if q < 33656075 then (if q < 33609213 then (q == 33569740) else (if q < 33611823 then (q == 33609213) else (q == 33611823))) else (if q < 33718647 then (if q < 33681383 then (q == 33656075) else (q == 33681383)) else (if q < 33721257 then (q == 33718647) else (q == 33721257))))) else (if q < 34011914 then (if q < 33953396 then (if q < 33752067 then (q == 33749457) else (if q < 33865454 then (q == 33752067) else (q == 33865454))) else (if q < 33974888 then (q == 33953396) else (if q < 34005698 then (q == 33974888) else (q == 34005698)))) else (if q < 34039793 then (if q < 34014524 then (q == 34011914) else (if q < 34021684 then (q == 34014524) else (q == 34021684))) else (if q < 34149762 then (if q < 34106861 then (q == 34039793) else (q == 34106861)) else (if q < 34175149 then (q == 34149762) else (q == 34175149)))))) else (if q < 34724390 then (if q < 34437392 then (if q < 34388925 then (if q < 34283927 then (q == 34268155) else (if q < 34286537 then (q == 34283927) else (q == 34286537))) else (if q < 34412005 then (q == 34388925) else (if q < 34414615 then (q == 34412005) else (q == 34414615)))) else (if q < 34542390 then (if q < 34440002 then (q == 34437392) else (if q < 34498138 then (q == 34440002) else (q == 34498138))) else (if q < 34614956 then (if q < 34607572 then (q == 34542390) else (q == 34607572)) else (if q < 34638382 then (q == 34614956) else (q == 34638382))))) else (if q < 35134030 then (if q < 35017657 then (if q < 34755200 then (q == 34724390) else (if q < 34900839 then (q == 34755200) else (q == 34900839))) else (if q < 35034072 then (q == 35017657) else (if q < 35051574 then (q == 35034072) else (q == 35051574)))) else (if q < 35187537 then (if q < 35136460 then (q == 35134030) else (if q < 35162150 then (q == 35136460) else (q == 35162150))) else (if q < 35245673 then (if q < 35243464 then (q == 35187537) else (q == 35243464)) else (if q < 35274274 then (q == 35245673) else (q == 35274274))))))))) else (if q < 41562679 then (if q < 37732183 then (if q < 36481989 then (if q < 35765192 then (if q < 35471925 then (if q < 35385917 then (if q < 35355107 then (q == 35289925) else (if q < 35362491 then (q == 35355107) else (q == 35362491))) else (if q < 35401313 then (q == 35385917) else (if q < 35469601 then (q == 35401313) else (q == 35469601)))) else (if q < 35554778 then (if q < 35502735 then (q == 35471925) else (if q < 35536731 then (q == 35502735) else (q == 35536731))) else (if q < 35648374 then (if q < 35623066 then (q == 35554778) else (q == 35623066)) else (if q < 35731844 then (q == 35648374) else (q == 35731844))))) else (if q < 36148848 then (if q < 36037205 then (if q < 35885309 then (q == 35765192) else (if q < 35920387 then (q == 35885309) else (q == 35920387))) else (if q < 36073852 then (q == 36037205) else (if q < 36146418 then (q == 36073852) else (q == 36146418)))) else (if q < 36255852 then (if q < 36173931 then (q == 36148848) else (if q < 36190670 then (q == 36173931) else (q == 36190670))) else (if q < 36302313 then (if q < 36286662 then (q == 36255852) else (q == 36286662)) else (if q < 36479379 then (q == 36302313) else (q == 36479379)))))) else (if q < 37329482 then (if q < 36691381 then (if q < 36581947 then (if q < 36499491 then (q == 36481989) else (if q < 36549119 then (q == 36499491) else (q == 36549119))) else (if q < 36632844 then (q == 36581947) else (if q < 36635454 then (q == 36632844) else (q == 36635454)))) else (if q < 36889085 then (if q < 36722191 then (q == 36691381) else (if q < 36735620 then (q == 36722191) else (q == 36735620))) else (if q < 37135383 then (if q < 36984648 then (q == 36889085) else (q == 36984648)) else (if q < 37247026 then (q == 37135383) else (q == 37247026))))) else (if q < 37591725 then (if q < 37469726 then (if q < 37368304 then (q == 37329482) else (if q < 37438916 then (q == 37368304) else (q == 37438916))) else (if q < 37485122 then (q == 37469726) else (if q < 37521769 then (q == 37485122) else (q == 37521769)))) else (if q < 37638587 then (if q < 37594335 then (q == 37591725) else (if q < 37621848 then (q == 37594335) else (q == 37621848))) else (if q < 37703769 then (if q < 37701159 then (q == 37638587) else (q == 37701159)) else (if q < 37731969 then (q == 37703769) else (q == 37731969))))))) else (if q < 39595688 then (if q < 38386122 then (if q < 38147771 then (if q < 37997036 then (if q < 37734579 then (q == 37732183) else (if q < 37994426 then (q == 37734579) else (q == 37994426))) else (if q < 38004196 then (q == 37997036) else (if q < 38115839 then (q == 38004196) else (q == 38115839)))) else (if q < 38257740 then (if q < 38157661 then (q == 38147771) else (if q < 38232657 then (q == 38157661) else (q == 38232657))) else (if q < 38341870 then (if q < 38269304 then (q == 38257740) else (q == 38269304)) else (if q < 38369383 then (q == 38341870) else (q == 38369383))))) else (if q < 39170049 then (if q < 38583300 then (if q < 38451304 then (q == 38386122) else (if q < 38482114 then (q == 38451304) else (q == 38482114))) else (if q < 38744571 then (q == 38583300) else (if q < 39016584 then (q == 38744571) else (q == 39016584)))) else (if q < 39353651 then (if q < 39270128 then (q == 39170049) else (if q < 39330835 then (q == 39270128) else (q == 39330835))) else (if q < 39463085 then (if q < 39452113 then (q == 39353651) else (q == 39452113)) else (if q < 39493895 then (q == 39463085) else (q == 39493895)))))) else (if q < 40718045 then (if q < 40343223 then (if q < 39756352 then (if q < 39605578 then (q == 39595688) else (if q < 39705657 then (q == 39605578) else (q == 39705657))) else (if q < 40114762 then (q == 39756352) else (if q < 40199648 then (q == 40114762) else (q == 40199648)))) else (if q < 40461891 then (if q < 40353113 then (q == 40343223) else (if q < 40453192 then (q == 40353113) else (q == 40453192))) else (if q < 40615356 then (if q < 40464501 then (q == 40461891) else (q == 40464501)) else (if q < 40617966 then (q == 40615356) else (q == 40617966))))) else (if q < 41229538 then (if q < 40941812 then (if q < 40801568 then (q == 40718045) else (if q < 40911002 then (q == 40801568) else (q == 40911002))) else (if q < 41204269 then (q == 40941812) else (if q < 41212036 then (q == 41204269) else (q == 41212036)))) else (if q < 41437460 then (if q < 41237119 then (q == 41229538) else (if q < 41365501 then (q == 41237119) else (q == 41365501))) else (if q < 41546894 then (if q < 41465580 then (q == 41437460) else (q == 41465580)) else (if q < 41549103 then (q == 41546894) else (q == 41549103)))))))) else (if q < 45864756 then (if q < 43897765 then (if q < 42685036 then (if q < 42223817 then (if q < 41689347 then (if q < 41577704 then (q == 41562679) else (if q < 41658537 then (q == 41577704) else (q == 41658537))) else (if q < 41840161 then (q == 41689347) else (if q < 41951804 then (q == 41840161) else (q == 41951804)))) else (if q < 42377282 then (if q < 42310214 then (q == 42223817) else (if q < 42351895 then (q == 42310214) else (q == 42351895))) else (if q < 42559282 then (if q < 42449848 then (q == 42377282) else (q == 42449848)) else (if q < 42590092 then (q == 42559282) else (q == 42590092))))) else (if q < 43313347 then (if q < 42994811 then (if q < 42852549 then (q == 42685036) else (if q < 42885377 then (q == 42852549) else (q == 42885377))) else (if q < 43025621 then (q == 42994811) else (if q < 43288078 then (q == 43025621) else (q == 43288078)))) else (if q < 43671734 then (if q < 43432571 then (q == 43313347) else (if q < 43632912 then (q == 43432571) else (q == 43632912))) else (if q < 43773156 then (if q < 43742346 then (q == 43671734) else (q == 43742346)) else (if q < 43825199 then (q == 43773156) else (q == 43825199)))))) else (if q < 44572734 then (if q < 44325735 then (if q < 44038009 then (if q < 44007199 then (q == 43897765) else (if q < 44035613 then (q == 44007199) else (q == 44035613))) else (if q < 44300466 then (q == 44038009) else (if q < 44307626 then (q == 44300466) else (q == 44307626)))) else (if q < 44435704 then (if q < 44416839 then (q == 44325735) else (if q < 44419269 then (q == 44416839) else (q == 44419269))) else (if q < 44526273 then (if q < 44461091 then (q == 44435704) else (q == 44461091)) else (if q < 44557083 then (q == 44526273) else (q == 44557083))))) else (if q < 45320014 then (if q < 44785544 then (if q < 44645300 then (q == 44572734) else (if q < 44754734 then (q == 44645300) else (q == 44754734))) else (if q < 44819540 then (q == 44785544) else (if q < 45048001 then (q == 44819540) else (q == 45048001)))) else (if q < 45531615 then (if q < 45448092 then (q == 45320014) else (if q < 45473479 then (q == 45448092) else (q == 45473479))) else (if q < 45671859 then (if q < 45641049 then (q == 45531615) else (q == 45641049)) else (if q < 45755543 then (q == 45671859) else (q == 45755543))))))) else (if q < 48627812 then (if q < 46921396 then (if q < 46292726 then (if q < 45974190 then (if q < 45909008 then (q == 45864756) else (if q < 45934316 then (q == 45909008) else (q == 45934316))) else (if q < 46005000 then (q == 45974190) else (if q < 46267457 then (q == 46005000) else (q == 46267457)))) else (if q < 46656543 then (if q < 46503078 then (q == 46292726) else (if q < 46612291 then (q == 46503078) else (q == 46612291))) else (if q < 46752535 then (if q < 46721725 then (q == 46656543) else (q == 46721725)) else (if q < 46767931 then (q == 46752535) else (q == 46767931))))) else (if q < 47615424 then (if q < 47415083 then (if q < 47014992 then (q == 46921396) else (if q < 47287005 then (q == 47014992) else (q == 47287005))) else (if q < 47440470 then (q == 47415083) else (if q < 47515466 then (q == 47440470) else (q == 47515466)))) else (if q < 47755668 then (if q < 47668931 then (q == 47615424) else (if q < 47724858 then (q == 47668931) else (q == 47724858))) else (if q < 48401781 then (if q < 48018125 then (q == 47755668) else (q == 48018125)) else (if q < 48555246 then (q == 48401781) else (q == 48555246)))))) else (if q < 50997504 then (if q < 49482457 then (if q < 48768056 then (if q < 48734922 then (q == 48627812) else (if q < 48737246 then (q == 48734922) else (q == 48737246))) else (if q < 48888387 then (q == 48768056) else (if q < 49030513 then (q == 48888387) else (q == 49030513)))) else (if q < 50594803 then (if q < 49635922 then (q == 49482457) else (if q < 50485590 then (q == 49635922) else (q == 50485590))) else (if q < 50704237 then (if q < 50639055 then (q == 50594803) else (q == 50639055)) else (if q < 50735047 then (q == 50704237) else (q == 50735047))))) else (if q < 53718513 then (if q < 52596156 then (if q < 51497978 then (q == 50997504) else (if q < 51651443 then (q == 51497978) else (q == 51651443))) else (if q < 53464969 then (q == 52596156) else (if q < 53618434 then (q == 53464969) else (q == 53618434)))) else (if q < 57038477 then (if q < 56898233 then (q == 53718513) else (if q < 57007667 then (q == 56898233) else (q == 57007667))) else (if q < 59768399 then (if q < 57300934 then (q == 57038477) else (q == 57300934)) else (if q < 59921864 then (q == 59768399) else (q == 59921864)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 251775168 19071070 hit4) (upCost.drop 0) 4 58901443 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 15) 2 59921864 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 15) 1 40389911 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 14) 2 59921864 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 59921864 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 59921864 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 14) 1 40689430 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 13) 2 59921864 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 59921864 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 59921864 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 13) 1 41180883 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 12) 2 59921864 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 59921864 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 59921864 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 12) 1 41726219 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 11) 2 59921864 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 59921864 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 59921864 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 11) 1 41920625 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 10) 2 59921864 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 59921864 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 59921864 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 10) 1 42993876 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 9) 2 59921864 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 59921864 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 59921864 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 9) 1 43229812 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 8) 2 59921864 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 59921864 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 59921864 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 8) 1 43724189 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 7) 2 59921864 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 59921864 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 59921864 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 7) 1 43982942 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 6) 2 59921864 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 59921864 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 59921864 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 6) 1 45707443 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 5) 2 59921864 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 59921864 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 59921864 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 5) 1 47752668 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 4) 2 59921864 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 2 59921864 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 2 59921864 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 4) 1 48512103 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 3) 2 59921864 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 2 59921864 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 2 59921864 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 3) 1 48907189 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 2) 2 59921864 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 3) 2 59921864 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 3) 2 59921864 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 2) 1 49729010 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 1) 2 59921864 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 2) 2 59921864 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 2) 2 59921864 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 1) 1 51043648 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 2 59921864 0 = false := by
  change scan (hit4) (8878216 :: downCost.drop 1) 2 59921864 0 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 1) 2 59921864 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 251775168 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 251775168 77972513 2 4 19071070 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([8878216,10192854] : List ℕ).toFinset downCost.toFinset 2 10192854 19071070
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := SparseExchangePoints.answer
