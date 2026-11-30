import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def queries : List ℕ := [341276146,342458632,347021483]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 252431277+94590206 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 28011867 then (if q < 22936133 then (if q < 20969142 then (if q < 19957397 then (if q < 19591876 then (if q < 19370122 then (if q < 19209862 then (if q < 19200024 then (q == 19172892) else (if q < 19200241 then (q == 19200024) else (q == 19200241))) else (if q < 19296604 then (if q < 19287151 then (q == 19209862) else (q == 19287151)) else (if q < 19299214 then (q == 19296604) else (q == 19299214)))) else (if q < 19466504 then (if q < 19404407 then (q == 19370122) else (if q < 19456482 then (q == 19404407) else (q == 19456482))) else (if q < 19521225 then (if q < 19517233 then (q == 19466504) else (q == 19517233)) else (if q < 19524770 then (q == 19521225) else (q == 19524770))))) else (if q < 19787013 then (if q < 19634975 then (if q < 19592454 then (q == 19591876) else (if q < 19632868 then (q == 19592454) else (q == 19632868))) else (if q < 19653712 then (if q < 19635770 then (q == 19634975) else (q == 19635770)) else (if q < 19700578 then (q == 19653712) else (q == 19700578)))) else (if q < 19857307 then (if q < 19802966 then (if q < 19789623 then (q == 19787013) else (q == 19789623)) else (if q < 19805576 then (q == 19802966) else (q == 19805576))) else (if q < 19892011 then (if q < 19866912 then (q == 19857307) else (q == 19866912)) else (if q < 19956819 then (q == 19892011) else (q == 19956819)))))) else (if q < 20419480 then (if q < 20154049 then (if q < 20046749 then (if q < 19966009 then (q == 19957397) else (if q < 20027405 then (q == 19966009) else (q == 20027405))) else (if q < 20086339 then (if q < 20067819 then (q == 20046749) else (q == 20067819)) else (if q < 20136107 then (q == 20086339) else (q == 20136107)))) else (if q < 20302441 then (if q < 20222250 then (if q < 20219640 then (q == 20154049) else (q == 20219640)) else (if q < 20299539 then (q == 20222250) else (q == 20299539))) else (if q < 20382510 then (if q < 20376381 then (q == 20302441) else (q == 20376381)) else (if q < 20392348 then (q == 20382510) else (q == 20392348))))) else (if q < 20604842 then (if q < 20520366 then (if q < 20419697 then (q == 20419480) else (if q < 20469637 then (q == 20419697) else (q == 20469637))) else (if q < 20537158 then (if q < 20536515 then (q == 20520366) else (q == 20536515)) else (if q < 20586893 then (q == 20537158) else (q == 20586893)))) else (if q < 20774940 then (if q < 20648158 then (if q < 20639546 then (q == 20604842) else (q == 20639546)) else (if q < 20703711 then (q == 20648158) else (q == 20703711))) else (if q < 20852324 then (if q < 20815354 then (q == 20774940) else (q == 20815354)) else (if q < 20904399 then (q == 20852324) else (q == 20904399))))))) else (if q < 21787328 then (if q < 21314829 then (if q < 21139883 then (if q < 21039793 then (if q < 20969785 then (q == 20969142) else (if q < 20972687 then (q == 20969785) else (q == 20972687))) else (if q < 21058530 then (if q < 21049976 then (q == 21039793) else (q == 21049976)) else (if q < 21101629 then (q == 21058530) else (q == 21101629)))) else (if q < 21167232 then (if q < 21148495 then (q == 21139883) else (if q < 21167015 then (q == 21148495) else (q == 21167015))) else (if q < 21268825 then (if q < 21234930 then (q == 21167232) else (q == 21234930)) else (if q < 21284050 then (q == 21268825) else (q == 21284050))))) else (if q < 21532754 then (if q < 21423473 then (if q < 21402126 then (q == 21314829) else (if q < 21404736 then (q == 21402126) else (q == 21404736))) else (if q < 21488216 then (if q < 21482025 then (q == 21423473) else (q == 21482025)) else (if q < 21491157 then (q == 21488216) else (q == 21491157)))) else (if q < 21601966 then (if q < 21558867 then (if q < 21540291 then (q == 21532754) else (q == 21540291)) else (if q < 21599859 then (q == 21558867) else (q == 21599859))) else (if q < 21716677 then (if q < 21651934 then (q == 21601966) else (q == 21651934)) else (if q < 21737521 then (q == 21716677) else (q == 21737521)))))) else (if q < 22349501 then (if q < 22034810 then (if q < 21849164 then (if q < 21824298 then (q == 21787328) else (if q < 21833903 then (q == 21824298) else (q == 21833903))) else (if q < 21982465 then (if q < 21981566 then (q == 21849164) else (q == 21981566)) else (if q < 21985075 then (q == 21982465) else (q == 21985075)))) else (if q < 22170148 then (if q < 22151628 then (if q < 22062364 then (q == 22034810) else (q == 22062364)) else (if q < 22152271 then (q == 22151628) else (q == 22152271))) else (if q < 22172975 then (if q < 22170365 then (q == 22170148) else (q == 22170365)) else (if q < 22266530 then (q == 22172975) else (q == 22266530))))) else (if q < 22673643 then (if q < 22506447 then (if q < 22500604 then (q == 22349501) else (if q < 22503506 then (q == 22500604) else (q == 22503506))) else (if q < 22615149 then (if q < 22571833 then (q == 22506447) else (q == 22571833)) else (if q < 22670702 then (q == 22615149) else (q == 22670702)))) else (if q < 22782345 then (if q < 22731967 then (if q < 22731068 then (q == 22673643) else (q == 22731068)) else (if q < 22749909 then (q == 22731967) else (q == 22749909))) else (if q < 22899163 then (if q < 22871390 then (q == 22782345) else (q == 22871390)) else (if q < 22920510 then (q == 22899163) else (q == 22920510)))))))) else (if q < 25149527 then (if q < 23948521 then (if q < 23429483 then (if q < 23182753 then (if q < 23006784 then (if q < 22948679 then (q == 22936133) else (if q < 22988208 then (q == 22948679) else (q == 22988208))) else (if q < 23164052 then (if q < 23142339 then (q == 23006784) else (q == 23142339)) else (if q < 23182536 then (q == 23164052) else (q == 23182536)))) else (if q < 23253982 then (if q < 23185438 then (q == 23182753) else (if q < 23251041 then (q == 23185438) else (q == 23251041))) else (if q < 23352634 then (if q < 23281820 then (q == 23253982) else (q == 23281820)) else (if q < 23424781 then (q == 23352634) else (q == 23424781))))) else (if q < 23618282 then (if q < 23499745 then (if q < 23449016 then (q == 23429483) else (if q < 23478603 then (q == 23449016) else (q == 23478603))) else (if q < 23515894 then (if q < 23507282 then (q == 23499745) else (q == 23507282)) else (if q < 23574966 then (q == 23515894) else (q == 23574966)))) else (if q < 23735743 then (if q < 23683090 then (if q < 23618925 then (q == 23618282) else (q == 23618925)) else (if q < 23683668 then (q == 23683090) else (q == 23683668))) else (if q < 23913554 then (if q < 23754319 then (q == 23735743) else (q == 23754319)) else (if q < 23932973 then (q == 23913554) else (q == 23932973)))))) else (if q < 24611969 then (if q < 24197826 then (if q < 24065375 then (if q < 24029355 then (q == 23948521) else (if q < 24057838 then (q == 24029355) else (q == 24057838))) else (if q < 24154727 then (if q < 24118619 then (q == 24065375) else (q == 24118619)) else (if q < 24177018 then (q == 24154727) else (q == 24177018)))) else (if q < 24368427 then (if q < 24365022 then (if q < 24263429 then (q == 24197826) else (q == 24263429)) else (if q < 24365817 then (q == 24365022) else (q == 24365817))) else (if q < 24587354 then (if q < 24519670 then (q == 24368427) else (q == 24519670)) else (if q < 24590256 then (q == 24587354) else (q == 24590256))))) else (if q < 24757452 then (if q < 24696056 then (if q < 24630670 then (q == 24611969) else (if q < 24661089 then (q == 24630670) else (q == 24661089))) else (if q < 24698958 then (if q < 24698059 then (q == 24696056) else (q == 24698059)) else (if q < 24716900 then (q == 24698958) else (q == 24716900)))) else (if q < 24955199 then (if q < 24926520 then (if q < 24866154 then (q == 24757452) else (q == 24866154)) else (if q < 24945361 then (q == 24926520) else (q == 24945361))) else (if q < 25077763 then (if q < 25032488 then (q == 24955199) else (q == 25032488)) else (if q < 25131007 then (q == 25077763) else (q == 25131007))))))) else (if q < 26525680 then (if q < 25769840 then (if q < 25378205 then (if q < 25247861 then (if q < 25149744 then (q == 25149527) else (if q < 25240324 then (q == 25149744) else (q == 25240324))) else (if q < 25337791 then (if q < 25266562 then (q == 25247861) else (q == 25266562)) else (if q < 25359504 then (q == 25337791) else (q == 25359504)))) else (if q < 25702734 then (if q < 25513292 then (if q < 25445594 then (q == 25378205) else (q == 25445594)) else (if q < 25602644 then (q == 25513292) else (q == 25602644))) else (if q < 25710447 then (if q < 25707837 then (q == 25702734) else (q == 25707837)) else (if q < 25711346 then (q == 25710447) else (q == 25711346))))) else (if q < 26109006 then (if q < 25880545 then (if q < 25831676 then (q == 25769840) else (if q < 25878542 then (q == 25831676) else (q == 25878542))) else (if q < 25967587 then (if q < 25964977 then (q == 25880545) else (q == 25964977)) else (if q < 26044876 then (q == 25967587) else (q == 26044876)))) else (if q < 26260827 then (if q < 26164817 then (if q < 26121718 then (q == 26109006) else (q == 26121718)) else (if q < 26260249 then (q == 26164817) else (q == 26260249))) else (if q < 26350179 then (if q < 26332013 then (q == 26260827) else (q == 26332013)) else (if q < 26457982 then (q == 26350179) else (q == 26457982)))))) else (if q < 27273215 then (if q < 26890323 then (if q < 26628080 then (if q < 26554345 then (q == 26525680) else (if q < 26597661 then (q == 26554345) else (q == 26597661))) else (if q < 26714479 then (if q < 26695778 then (q == 26628080) else (q == 26695778)) else (if q < 26715122 then (q == 26714479) else (q == 26715122)))) else (if q < 27044754 then (if q < 26893511 then (if q < 26892933 then (q == 26890323) else (q == 26892933)) else (if q < 26912352 then (q == 26893511) else (q == 26912352))) else (if q < 27233553 then (if q < 27155754 then (q == 27044754) else (q == 27155754)) else (if q < 27236494 then (q == 27233553) else (q == 27236494))))) else (if q < 27708166 then (if q < 27461115 then (if q < 27345196 then (q == 27273215) else (if q < 27443313 then (q == 27345196) else (q == 27443313))) else (if q < 27569635 then (if q < 27462014 then (q == 27461115) else (q == 27462014)) else (if q < 27640468 then (q == 27569635) else (q == 27640468)))) else (if q < 27794256 then (if q < 27736831 then (if q < 27726903 then (q == 27708166) else (q == 27726903)) else (if q < 27791646 then (q == 27736831) else (q == 27791646))) else (if q < 27905899 then (if q < 27903289 then (q == 27794256) else (q == 27903289)) else (if q < 27915485 then (q == 27905899) else (q == 27915485))))))))) else (if q < 35401904 then (if q < 31190931 then (if q < 29656567 then (if q < 28804034 then (if q < 28455701 then (if q < 28227240 then (if q < 28075997 then (q == 28011867) else (if q < 28159530 then (q == 28075997) else (q == 28159530))) else (if q < 28317170 then (if q < 28245941 then (q == 28227240) else (q == 28245941)) else (if q < 28338240 then (q == 28317170) else (q == 28338240)))) else (if q < 28541791 then (if q < 28476405 then (q == 28455701) else (if q < 28492671 then (q == 28476405) else (q == 28492671))) else (if q < 28643601 then (if q < 28569960 then (q == 28541791) else (q == 28569960)) else (if q < 28681470 then (q == 28643601) else (q == 28681470))))) else (if q < 29174820 then (if q < 28974132 then (if q < 28909032 then (q == 28804034) else (if q < 28927873 then (q == 28909032) else (q == 28927873))) else (if q < 29085775 then (if q < 28976742 then (q == 28974132) else (q == 28976742)) else (if q < 29088385 then (q == 29085775) else (q == 29088385)))) else (if q < 29320303 then (if q < 29239563 then (if q < 29223940 then (q == 29174820) else (q == 29223940)) else (if q < 29240206 then (q == 29239563) else (q == 29240206))) else (if q < 29428106 then (if q < 29342016 then (q == 29320303) else (q == 29342016)) else (if q < 29429005 then (q == 29428106) else (q == 29429005)))))) else (if q < 30422049 then (if q < 29922355 then (if q < 29724277 then (if q < 29675157 then (q == 29656567) else (if q < 29693858 then (q == 29675157) else (q == 29693858))) else (if q < 29803175 then (if q < 29752446 then (q == 29724277) else (q == 29752446)) else (if q < 29810712 then (q == 29803175) else (q == 29810712)))) else (if q < 30091518 then (if q < 29987098 then (if q < 29986520 then (q == 29922355) else (q == 29986520)) else (if q < 29989708 then (q == 29987098) else (q == 29989708))) else (if q < 30251951 then (if q < 30243339 then (q == 30091518) else (q == 30243339)) else (if q < 30332691 then (q == 30251951) else (q == 30332691))))) else (if q < 30771025 then (if q < 30441393 then (if q < 30422692 then (q == 30422049) else (if q < 30440494 then (q == 30422692) else (q == 30440494))) else (if q < 30610592 then (if q < 30443396 then (q == 30441393) else (q == 30443396)) else (if q < 30671857 then (q == 30610592) else (q == 30671857)))) else (if q < 30894864 then (if q < 30839053 then (if q < 30823100 then (q == 30771025) else (q == 30823100)) else (if q < 30876023 then (q == 30839053) else (q == 30876023))) else (if q < 31169584 then (if q < 30999486 then (q == 30894864) else (q == 30999486)) else (if q < 31172194 then (q == 31169584) else (q == 31172194))))))) else (if q < 33018552 then (if q < 32181972 then (if q < 31455784 then (if q < 31425825 then (if q < 31255727 then (q == 31190931) else (if q < 31258629 then (q == 31255727) else (q == 31258629))) else (if q < 31452957 then (if q < 31434437 then (q == 31425825) else (q == 31434437)) else (if q < 31453174 then (q == 31452957) else (q == 31453174)))) else (if q < 31888411 then (if q < 31623558 then (if q < 31622980 then (q == 31455784) else (q == 31622980)) else (if q < 31885801 then (q == 31623558) else (q == 31885801))) else (if q < 32006164 then (if q < 31953511 then (q == 31888411) else (q == 31953511)) else (if q < 32058509 then (q == 32006164) else (q == 32058509))))) else (if q < 32635443 then (if q < 32271017 then (if q < 32203319 then (q == 32181972) else (if q < 32218942 then (q == 32203319) else (q == 32218942))) else (if q < 32438213 then (if q < 32299682 then (q == 32271017) else (q == 32299682)) else (if q < 32524303 then (q == 32438213) else (q == 32524303)))) else (if q < 32806044 then (if q < 32638848 then (if q < 32635946 then (q == 32635443) else (q == 32635946)) else (if q < 32790091 then (q == 32638848) else (q == 32790091))) else (if q < 32901091 then (if q < 32857775 then (q == 32806044) else (q == 32857775)) else (if q < 32966477 then (q == 32901091) else (q == 32966477)))))) else (if q < 34040261 then (if q < 33539593 then (if q < 33206452 then (if q < 33068287 then (q == 33018552) else (if q < 33070897 then (q == 33068287) else (q == 33070897))) else (if q < 33401428 then (if q < 33222718 then (q == 33206452) else (q == 33222718)) else (if q < 33536983 then (q == 33401428) else (q == 33536983)))) else (if q < 33818432 then (if q < 33651236 then (if q < 33648626 then (q == 33539593) else (q == 33648626)) else (if q < 33706789 then (q == 33651236) else (q == 33706789))) else (if q < 33969610 then (if q < 33904867 then (q == 33818432) else (q == 33904867)) else (if q < 33972220 then (q == 33969610) else (q == 33972220))))) else (if q < 34654369 then (if q < 34287128 then (if q < 34148963 then (q == 34040261) else (if q < 34238008 then (q == 34148963) else (q == 34238008))) else (if q < 34405204 then (if q < 34315297 then (q == 34287128) else (q == 34315297)) else (if q < 34549371 then (q == 34405204) else (q == 34549371)))) else (if q < 34985543 then (if q < 34981998 then (if q < 34719755 then (q == 34654369) else (q == 34719755)) else (if q < 34984900 then (q == 34981998) else (q == 34984900))) else (if q < 35154706 then (if q < 35152096 then (q == 34985543) else (q == 35152096)) else (if q < 35173443 then (q == 35154706) else (q == 35173443)))))))) else (if q < 42242641 then (if q < 38603112 then (if q < 36948989 then (if q < 36164484 then (if q < 35735045 then (if q < 35731536 then (q == 35401904) else (if q < 35732435 then (q == 35731536) else (q == 35732435))) else (if q < 35988676 then (if q < 35902241 then (q == 35735045) else (q == 35902241)) else (if q < 35997288 then (q == 35988676) else (q == 35997288)))) else (if q < 36621360 then (if q < 36185831 then (q == 36164484) else (if q < 36516362 then (q == 36185831) else (q == 36516362))) else (if q < 36744823 then (if q < 36743924 then (q == 36621360) else (q == 36743924)) else (if q < 36914022 then (q == 36744823) else (q == 36914022))))) else (if q < 37926410 then (if q < 37198294 then (if q < 37001064 then (q == 36948989) else (if q < 37179453 then (q == 37001064) else (q == 37179453))) else (if q < 37631138 then (if q < 37368895 then (q == 37198294) else (q == 37368895)) else (if q < 37633748 then (q == 37631138) else (q == 37633748)))) else (if q < 38191841 then (if q < 37964279 then (if q < 37926988 then (q == 37926410) else (q == 37926988)) else (if q < 38131475 then (q == 37964279) else (q == 38131475))) else (if q < 38361939 then (if q < 38269640 then (q == 38191841) else (q == 38269640)) else (if q < 38381283 then (q == 38361939) else (q == 38381283)))))) else (if q < 40275650 then (if q < 39374327 then (if q < 38827733 then (if q < 38710915 then (q == 38603112) else (if q < 38711814 then (q == 38710915) else (q == 38711814))) else (if q < 38968055 then (if q < 38939376 then (q == 38827733) else (q == 38939376)) else (if q < 39109474 then (q == 38968055) else (q == 39109474)))) else (if q < 39893401 then (if q < 39714947 then (if q < 39526148 then (q == 39374327) else (q == 39526148)) else (if q < 39717557 then (q == 39714947) else (q == 39717557))) else (if q < 40121862 then (if q < 40010219 then (q == 39893401) else (q == 40010219)) else (if q < 40158832 then (q == 40121862) else (q == 40158832))))) else (if q < 41341318 then (if q < 40727335 then (if q < 40465092 then (q == 40275650) else (if q < 40708634 then (q == 40465092) else (q == 40708634))) else (if q < 40906367 then (if q < 40794724 then (q == 40727335) else (q == 40794724)) else (if q < 41023185 then (q == 40906367) else (q == 41023185)))) else (if q < 41909500 then (if q < 41476873 then (if q < 41458136 then (q == 41341318) else (q == 41458136)) else (if q < 41807112 then (q == 41476873) else (q == 41807112))) else (if q < 42088853 then (if q < 41977210 then (q == 41909500) else (q == 41977210)) else (if q < 42205671 then (q == 42088853) else (q == 42205671))))))) else (if q < 46651704 then (if q < 44172662 then (if q < 43091986 then (if q < 42921888 then (if q < 42489261 then (q == 42242641) else (if q < 42694326 then (q == 42489261) else (q == 42694326))) else (if q < 42989598 then (if q < 42924790 then (q == 42921888) else (q == 42924790)) else (if q < 42990176 then (q == 42989598) else (q == 42990176)))) else (if q < 43672325 then (if q < 43255029 then (if q < 43252419 then (q == 43091986) else (q == 43252419)) else (if q < 43425127 then (q == 43255029) else (q == 43425127))) else (if q < 44002564 then (if q < 43937178 then (q == 43672325) else (q == 43937178)) else (if q < 44104374 then (q == 44002564) else (q == 44104374))))) else (if q < 45005697 then (if q < 44456252 then (if q < 44434905 then (q == 44172662) else (if q < 44437515 then (q == 44434905) else (q == 44437515))) else (if q < 44684713 then (if q < 44573070 then (q == 44456252) else (q == 44573070)) else (if q < 44888879 then (q == 44684713) else (q == 44888879)))) else (if q < 46020987 then (if q < 45271485 then (if q < 45185050 then (q == 45005697) else (q == 45185050)) else (if q < 45904169 then (q == 45271485) else (q == 45904169))) else (if q < 46188183 then (if q < 46071365 then (q == 46020987) else (q == 46071365)) else (if q < 46540061 then (q == 46188183) else (q == 46540061)))))) else (if q < 50751034 then (if q < 48155174 then (if q < 47552449 then (if q < 46768522 then (q == 46651704) else (if q < 46972688 then (q == 46768522) else (q == 46972688))) else (if q < 47985076 then (if q < 47654837 then (q == 47552449) else (q == 47654837)) else (if q < 47987978 then (q == 47985076) else (q == 47987978)))) else (if q < 49000366 then (if q < 48735513 then (if q < 48667225 then (q == 48155174) else (q == 48667225)) else (if q < 48997756 then (q == 48735513) else (q == 48997756))) else (if q < 49747901 then (if q < 49167562 then (q == 49000366) else (q == 49167562)) else (if q < 50634216 then (q == 49747901) else (q == 50634216))))) else (if q < 54458604 then (if q < 52718025 then (if q < 51192309 then (q == 50751034) else (if q < 52374795 then (q == 51192309) else (q == 52374795))) else (if q < 53730413 then (if q < 53276118 then (q == 52718025) else (q == 53276118)) else (if q < 54288506 then (q == 53730413) else (q == 54288506)))) else (if q < 57437983 then (if q < 56255497 then (if q < 55470992 then (q == 54458604) else (q == 55470992)) else (if q < 56937646 then (q == 56255497) else (q == 56937646))) else (if q < 60033843 then (if q < 59021455 then (q == 57437983) else (q == 59021455)) else (if q < 62000834 then (q == 60033843) else (q == 62000834))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 252431277 19071070 hit5) (upCost.drop 0) 5 75519136 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 15) 2 62000834 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 15) 1 42468881 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 14) 2 62000834 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 62000834 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 62000834 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 14) 1 42768400 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 13) 2 62000834 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 62000834 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 62000834 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 13) 1 43259853 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 12) 2 62000834 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 62000834 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 62000834 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 12) 1 43805189 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 11) 2 62000834 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 62000834 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 62000834 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 11) 1 43999595 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 10) 2 62000834 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 62000834 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 62000834 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 10) 1 45072846 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 9) 2 62000834 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 62000834 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 62000834 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 9) 1 45308782 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 8) 2 62000834 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 62000834 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 62000834 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 8) 1 45803159 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 7) 2 62000834 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 62000834 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 62000834 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 7) 1 46061912 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 6) 2 62000834 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 62000834 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 62000834 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 6) 1 47786413 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 5) 2 62000834 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 62000834 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 62000834 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 5) 1 49831638 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 4) 2 62000834 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 62000834 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 62000834 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 4) 1 50591073 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 3) 2 62000834 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 2 62000834 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 2 62000834 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 3) 1 50986159 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 2) 2 62000834 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 2 62000834 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 2 62000834 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 2) 1 51807980 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 1) 2 62000834 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 2) 2 62000834 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 2) 2 62000834 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 1) 1 53122618 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 2 62000834 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 1) 2 62000834 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 1) 2 62000834 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 252431277 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 252431277 94590206 2 5 19071070 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([8878216,10192854] : List ℕ).toFinset downCost.toFinset 2 10192854 19071070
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := SparseExchangePoints.answer
