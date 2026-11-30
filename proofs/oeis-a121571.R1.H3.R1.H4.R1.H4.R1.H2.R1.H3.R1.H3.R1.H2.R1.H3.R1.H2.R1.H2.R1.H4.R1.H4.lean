import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def hit3 (q : ℕ) : Bool := (if q < 43459908 then (if q < 36266089 then (if q < 33239519 then (if q < 31616054 then (if q < 30934633 then (if q < 30433193 then (if q < 30290950 then (if q < 30168137 then (if q < 30150706 then (if q < 30117878 then (q == 30107633) else (q == 30117878)) else (if q < 30160977 then (q == 30150706) else (q == 30160977))) else (if q < 30264519 then (if q < 30260140 then (q == 30168137) else (q == 30260140)) else (if q < 30277350 then (q == 30264519) else (q == 30277350)))) else (if q < 30386784 then (if q < 30321550 then (if q < 30314013 then (q == 30290950) else (q == 30314013)) else (if q < 30321602 then (q == 30321550) else (q == 30321602))) else (if q < 30417984 then (if q < 30417594 then (q == 30386784) else (q == 30417594)) else (if q < 30432990 then (q == 30417984) else (q == 30432990))))) else (if q < 30743012 then (if q < 30586455 then (if q < 30518063 then (if q < 30440774 then (q == 30433193) else (q == 30440774)) else (if q < 30553407 then (q == 30518063) else (q == 30553407))) else (if q < 30641115 then (if q < 30633578 then (q == 30586455) else (q == 30633578)) else (if q < 30680051 then (q == 30641115) else (q == 30680051)))) else (if q < 30825420 then (if q < 30773822 then (if q < 30750549 then (q == 30743012) else (q == 30750549)) else (if q < 30781359 then (q == 30773822) else (q == 30781359))) else (if q < 30857135 then (if q < 30843623 then (q == 30825420) else (q == 30843623)) else (if q < 30934122 then (q == 30857135) else (q == 30934122)))))) else (if q < 31261327 then (if q < 31074877 then (if q < 31043816 then (if q < 30978885 then (if q < 30937063 then (q == 30934633) else (q == 30937063)) else (if q < 31036279 then (q == 30978885) else (q == 31036279))) else (if q < 31061548 then (if q < 31044067 then (q == 31043816) else (q == 31044067)) else (if q < 31069085 then (q == 31061548) else (q == 31069085)))) else (if q < 31107862 then (if q < 31087587 then (if q < 31077697 then (q == 31074877) else (q == 31077697)) else (if q < 31090528 then (q == 31087587) else (q == 31090528))) else (if q < 31180525 then (if q < 31163094 then (q == 31107862) else (q == 31163094)) else (if q < 31187666 then (q == 31180525) else (q == 31187666))))) else (if q < 31436370 then (if q < 31333938 then (if q < 31303338 then (if q < 31272528 then (q == 31261327) else (q == 31272528)) else (if q < 31308292 then (q == 31303338) else (q == 31308292))) else (if q < 31337334 then (if q < 31333990 then (q == 31333938) else (q == 31333990)) else (if q < 31427472 then (q == 31337334) else (q == 31427472)))) else (if q < 31555550 then (if q < 31461757 then (if q < 31443907 then (q == 31436370) else (q == 31443907)) else (if q < 31531168 then (q == 31461757) else (q == 31531168))) else (if q < 31572955 then (if q < 31565795 then (q == 31555550) else (q == 31565795)) else (if q < 31580937 then (q == 31572955) else (q == 31580937))))))) else (if q < 32278703 then (if q < 31865901 then (if q < 31769519 then (if q < 31712436 then (if q < 31682168 then (if q < 31653503 then (q == 31616054) else (q == 31653503)) else (if q < 31701769 then (q == 31682168) else (q == 31701769))) else (if q < 31726420 then (if q < 31725267 then (q == 31712436) else (q == 31725267)) else (if q < 31762937 then (q == 31726420) else (q == 31762937)))) else (if q < 31834701 then (if q < 31793747 then (if q < 31791602 then (q == 31769519) else (q == 31791602)) else (if q < 31822412 then (q == 31793747) else (q == 31822412))) else (if q < 31855397 then (if q < 31837808 then (q == 31834701) else (q == 31837808)) else (if q < 31865511 then (q == 31855397) else (q == 31865511))))) else (if q < 32081473 then (if q < 31991273 then (if q < 31964012 then (if q < 31946510 then (q == 31865901) else (q == 31946510)) else (if q < 31965980 then (q == 31964012) else (q == 31965980))) else (if q < 32055827 then (if q < 32008862 then (q == 31991273) else (q == 32008862)) else (if q < 32056204 then (q == 32055827) else (q == 32056204)))) else (if q < 32183905 then (if q < 32099975 then (if q < 32084869 then (q == 32081473) else (q == 32084869)) else (if q < 32127968 then (q == 32099975) else (q == 32127968))) else (if q < 32200054 then (if q < 32191442 then (q == 32183905) else (q == 32191442)) else (if q < 32209292 then (q == 32200054) else (q == 32209292)))))) else (if q < 32714157 then (if q < 32553446 then (if q < 32423821 then (if q < 32393011 then (if q < 32283577 then (q == 32278703) else (q == 32283577)) else (if q < 32399981 then (q == 32393011) else (q == 32399981))) else (if q < 32517002 then (if q < 32456295 then (q == 32423821) else (q == 32456295)) else (if q < 32539818 then (q == 32517002) else (q == 32539818)))) else (if q < 32653525 then (if q < 32628442 then (if q < 32585343 then (q == 32553446) else (q == 32585343)) else (if q < 32649252 then (q == 32628442) else (q == 32649252))) else (if q < 32686278 then (if q < 32680062 then (q == 32653525) else (q == 32680062)) else (if q < 32711547 then (q == 32686278) else (q == 32711547))))) else (if q < 33044688 then (if q < 32935986 then (if q < 32781907 then (if q < 32738808 then (q == 32714157) else (q == 32738808)) else (if q < 32824126 then (q == 32781907) else (q == 32824126))) else (if q < 32950248 then (if q < 32942519 then (q == 32935986) else (q == 32942519)) else (if q < 33020872 then (q == 32950248) else (q == 33020872)))) else (if q < 33130085 then (if q < 33086369 then (if q < 33059682 then (q == 33044688) else (q == 33059682)) else (if q < 33090492 then (q == 33086369) else (q == 33090492))) else (if q < 33168173 then (if q < 33147516 then (q == 33130085) else (q == 33147516)) else (if q < 33174337 then (q == 33168173) else (if q < 33203830 then (q == 33174337) else (q == 33203830))))))))) else (if q < 34763871 then (if q < 33958264 then (if q < 33570874 then (if q < 33378218 then (if q < 33300929 then (if q < 33277607 then (if q < 33270329 then (q == 33239519) else (q == 33270329)) else (if q < 33287353 then (q == 33277607) else (q == 33287353))) else (if q < 33308417 then (if q < 33300981 then (q == 33300929) else (q == 33300981)) else (if q < 33352949 then (q == 33308417) else (q == 33352949)))) else (if q < 33503744 then (if q < 33401060 then (if q < 33396787 then (q == 33378218) else (q == 33396787)) else (if q < 33427597 then (q == 33401060) else (q == 33427597))) else (if q < 33529390 then (if q < 33511281 then (q == 33503744) else (q == 33511281)) else (if q < 33532786 then (q == 33529390) else (q == 33532786))))) else (if q < 33726620 then (if q < 33664746 then (if q < 33639359 then (if q < 33620494 then (q == 33570874) else (q == 33620494)) else (if q < 33657209 then (q == 33639359) else (q == 33657209))) else (if q < 33690054 then (if q < 33683521 then (q == 33664746) else (q == 33683521)) else (if q < 33697783 then (q == 33690054) else (q == 33697783)))) else (if q < 33807217 then (if q < 33760738 then (if q < 33729928 then (q == 33726620) else (q == 33729928)) else (if q < 33804799 then (q == 33760738) else (q == 33804799))) else (if q < 33836514 then (if q < 33833904 then (q == 33807217) else (q == 33833904)) else (if q < 33838027 then (q == 33836514) else (q == 33838027)))))) else (if q < 34476820 then (if q < 34146289 then (if q < 34047821 then (if q < 34033260 then (if q < 34023195 then (q == 33958264) else (q == 34023195)) else (if q < 34036855 then (q == 34033260) else (q == 34036855))) else (if q < 34058343 then (if q < 34048464 then (q == 34047821) else (q == 34048464)) else (if q < 34100484 then (q == 34058343) else (q == 34100484)))) else (if q < 34186725 then (if q < 34167045 then (if q < 34159464 then (q == 34146289) else (q == 34159464)) else (if q < 34177099 then (q == 34167045) else (q == 34177099))) else (if q < 34423286 then (if q < 34367386 then (q == 34186725) else (q == 34367386)) else (if q < 34439556 then (q == 34423286) else (q == 34439556))))) else (if q < 34651747 then (if q < 34552334 then (if q < 34507630 then (if q < 34500575 then (q == 34476820) else (q == 34500575)) else (if q < 34523669 then (q == 34507630) else (q == 34523669))) else (if q < 34616090 then (if q < 34595433 then (q == 34552334) else (q == 34595433)) else (if q < 34623627 then (q == 34616090) else (q == 34623627)))) else (if q < 34733061 then (if q < 34705799 then (if q < 34677134 then (q == 34651747) else (q == 34677134)) else (if q < 34725524 then (q == 34705799) else (q == 34725524))) else (if q < 34748898 then (if q < 34735270 then (q == 34733061) else (q == 34735270)) else (if q < 34756334 then (q == 34748898) else (q == 34756334))))))) else (if q < 35520018 then (if q < 35170178 then (if q < 34875514 then (if q < 34805878 then (if q < 34795356 then (if q < 34770087 then (q == 34763871) else (q == 34770087)) else (if q < 34797966 then (q == 34795356) else (q == 34797966))) else (if q < 34844704 then (if q < 34826135 then (q == 34805878) else (q == 34826135)) else (if q < 34848977 then (q == 34844704) else (q == 34848977)))) else (if q < 35131438 then (if q < 35026328 then (if q < 35018791 then (q == 34875514) else (q == 35018791)) else (if q < 35060209 then (q == 35026328) else (q == 35060209))) else (if q < 35145700 then (if q < 35137971 then (q == 35131438) else (q == 35137971)) else (if q < 35153743 then (q == 35145700) else (q == 35153743))))) else (if q < 35379774 then (if q < 35285944 then (if q < 35255134 then (if q < 35170821 then (q == 35170178) else (q == 35170821)) else (if q < 35281821 then (q == 35255134) else (q == 35281821))) else (if q < 35363625 then (if q < 35307208 then (q == 35285944) else (q == 35307208)) else (if q < 35371162 then (q == 35363625) else (q == 35371162)))) else (if q < 35489208 then (if q < 35473059 then (if q < 35409984 then (q == 35379774) else (q == 35409984)) else (if q < 35480596 then (q == 35473059) else (q == 35480596))) else (if q < 35503869 then (if q < 35496381 then (q == 35489208) else (q == 35496381)) else (if q < 35511406 then (q == 35503869) else (q == 35511406)))))) else (if q < 35948492 then (if q < 35776259 then (if q < 35636015 then (if q < 35563449 then (if q < 35548401 then (q == 35520018) else (q == 35548401)) else (if q < 35573670 then (q == 35563449) else (q == 35573670))) else (if q < 35766326 then (if q < 35745449 then (q == 35636015) else (q == 35745449)) else (if q < 35773863 then (q == 35766326) else (q == 35773863)))) else (if q < 35833245 then (if q < 35807744 then (if q < 35782475 then (q == 35776259) else (q == 35782475)) else (if q < 35820414 then (q == 35807744) else (q == 35820414))) else (if q < 35920323 then (if q < 35917713 then (q == 35833245) else (q == 35917713)) else (if q < 35942679 then (q == 35920323) else (q == 35942679))))) else (if q < 36144090 then (if q < 36003846 then (if q < 35973879 then (if q < 35973489 then (q == 35948492) else (q == 35973489)) else (if q < 36000251 then (q == 35973879) else (q == 36000251))) else (if q < 36038716 then (if q < 36038339 then (q == 36003846) else (q == 36038339)) else (if q < 36113280 then (q == 36038716) else (q == 36113280)))) else (if q < 36191804 then (if q < 36157519 then (if q < 36153716 then (q == 36144090) else (q == 36153716)) else (if q < 36182566 then (q == 36157519) else (q == 36182566))) else (if q < 36243273 then (if q < 36235946 then (q == 36191804) else (q == 36235946)) else (if q < 36253795 then (q == 36243273) else (if q < 36261215 then (q == 36253795) else (q == 36261215)))))))))) else (if q < 39433515 then (if q < 37831467 then (if q < 37156478 then (if q < 36721024 then (if q < 36523794 then (if q < 36406333 then (if q < 36375523 then (if q < 36310984 then (q == 36266089) else (q == 36310984)) else (if q < 36383550 then (q == 36375523) else (q == 36383550))) else (if q < 36490660 then (if q < 36406547 then (q == 36406333) else (q == 36406547)) else (if q < 36492984 then (q == 36490660) else (q == 36492984)))) else (if q < 36644125 then (if q < 36580780 then (if q < 36567949 then (q == 36523794) else (q == 36567949)) else (if q < 36618738 then (q == 36580780) else (q == 36618738))) else (if q < 36690214 then (if q < 36668790 then (q == 36644125) else (q == 36668790)) else (if q < 36696027 then (q == 36690214) else (q == 36696027))))) else (if q < 36983481 then (if q < 36907021 then (if q < 36786251 then (if q < 36721414 then (q == 36721024) else (q == 36721414)) else (if q < 36819079 then (q == 36786251) else (q == 36819079))) else (if q < 36930101 then (if q < 36928513 then (q == 36907021) else (q == 36928513)) else (if q < 36959323 then (q == 36930101) else (q == 36959323)))) else (if q < 37060486 then (if q < 37016234 then (if q < 37013624 then (q == 36983481) else (q == 37013624)) else (if q < 37027200 then (q == 37016234) else (q == 37027200))) else (if q < 37125668 then (if q < 37123058 then (q == 37060486) else (q == 37123058)) else (if q < 37153868 then (q == 37125668) else (q == 37153868)))))) else (if q < 37493793 then (if q < 37378307 then (if q < 37255661 then (if q < 37237552 then (if q < 37221780 then (q == 37156478) else (q == 37221780)) else (if q < 37238063 then (q == 37237552) else (q == 37238063))) else (if q < 37347497 then (if q < 37346765 then (q == 37255661) else (q == 37346765)) else (if q < 37365630 then (q == 37347497) else (q == 37365630)))) else (if q < 37418935 then (if q < 37391017 then (if q < 37383572 then (q == 37378307) else (q == 37383572)) else (if q < 37416325 then (q == 37391017) else (q == 37416325))) else (if q < 37486256 then (if q < 37456199 then (q == 37418935) else (q == 37456199)) else (if q < 37487009 then (q == 37486256) else (q == 37487009))))) else (if q < 37709132 then (if q < 37640764 then (if q < 37605436 then (if q < 37603006 then (q == 37493793) else (q == 37603006)) else (if q < 37639721 then (q == 37605436) else (q == 37639721))) else (if q < 37666033 then (if q < 37647258 then (q == 37640764) else (q == 37647258)) else (if q < 37680295 then (q == 37666033) else (q == 37680295)))) else (if q < 37758901 then (if q < 37743250 then (if q < 37712440 then (q == 37709132) else (q == 37712440)) else (if q < 37749466 then (q == 37743250) else (q == 37749466))) else (if q < 37789729 then (if q < 37774735 then (q == 37758901) else (q == 37774735)) else (if q < 37820539 then (q == 37789729) else (q == 37820539))))))) else (if q < 38490785 then (if q < 38234168 then (if q < 38082996 then (if q < 38005199 then (if q < 37971711 then (if q < 37940901 then (q == 37831467) else (q == 37940901)) else (if q < 37985598 then (q == 37971711) else (q == 37985598))) else (if q < 38015866 then (if q < 38005707 then (q == 38005199) else (q == 38005707)) else (if q < 38028697 then (q == 38015866) else (q == 38028697)))) else (if q < 38149557 then (if q < 38125842 then (if q < 38095032 then (q == 38082996) else (q == 38095032)) else (if q < 38138131 then (q == 38125842) else (q == 38138131))) else (if q < 38169331 then (if q < 38168941 then (q == 38149557) else (q == 38168941)) else (if q < 38233791 then (q == 38169331) else (q == 38233791))))) else (if q < 38394793 then (if q < 38350541 then (if q < 38249940 then (if q < 38241328 then (q == 38234168) else (q == 38241328)) else (if q < 38349898 then (q == 38249940) else (q == 38349898))) else (if q < 38387256 then (if q < 38378018 then (q == 38350541) else (q == 38378018)) else (if q < 38388299 then (q == 38387256) else (q == 38388299)))) else (if q < 38459332 then (if q < 38431398 then (if q < 38403405 then (q == 38394793) else (q == 38403405)) else (if q < 38456667 then (q == 38431398) else (q == 38456667))) else (if q < 38461541 then (if q < 38459975 then (q == 38459332) else (q == 38459975)) else (if q < 38490142 then (q == 38461541) else (q == 38490142)))))) else (if q < 39097433 then (if q < 38788390 then (if q < 38659646 then (if q < 38570975 then (if q < 38506181 then (q == 38490785) else (q == 38506181)) else (if q < 38601785 then (q == 38570975) else (q == 38601785))) else (if q < 38752599 then (if q < 38703411 then (q == 38659646) else (q == 38703411)) else (if q < 38753242 then (q == 38752599) else (q == 38753242)))) else (if q < 38874012 then (if q < 38856876 then (if q < 38831489 then (q == 38788390) else (q == 38831489)) else (if q < 38864242 then (q == 38856876) else (q == 38864242))) else (if q < 39017587 then (if q < 38897092 then (q == 38874012) else (q == 38897092)) else (if q < 39027477 then (q == 39017587) else (q == 39027477))))) else (if q < 39222652 then (if q < 39128212 then (if q < 39113950 then (if q < 39100043 then (q == 39097433) else (q == 39100043)) else (if q < 39127556 then (q == 39113950) else (q == 39127556))) else (if q < 39206867 then (if q < 39136255 then (q == 39128212) else (q == 39136255)) else (if q < 39209477 then (q == 39206867) else (q == 39209477)))) else (if q < 39253716 then (if q < 39237677 then (if q < 39237646 then (q == 39222652) else (q == 39237646)) else (if q < 39240287 then (q == 39237677) else (q == 39240287))) else (if q < 39289720 then (if q < 39268456 then (q == 39253716) else (q == 39268456)) else (if q < 39362286 then (q == 39289720) else (if q < 39407181 then (q == 39362286) else (q == 39407181))))))))) else (if q < 41220707 then (if q < 40219255 then (if q < 39842710 then (if q < 39573759 then (if q < 39502530 then (if q < 39471720 then (if q < 39450946 then (q == 39433515) else (q == 39450946)) else (if q < 39500134 then (q == 39471720) else (q == 39500134))) else (if q < 39530913 then (if q < 39502744 then (q == 39502530) else (q == 39502744)) else (if q < 39542949 then (q == 39530913) else (q == 39542949)))) else (if q < 39689245 then (if q < 39604359 then (if q < 39579024 then (q == 39573759) else (q == 39579024)) else (if q < 39604411 then (q == 39604359) else (q == 39604411))) else (if q < 39798458 then (if q < 39764987 then (q == 39689245) else (q == 39764987)) else (if q < 39836216 then (q == 39798458) else (q == 39836216))))) else (if q < 40015991 then (if q < 39886400 then (if q < 39875747 then (if q < 39861485 then (q == 39842710) else (q == 39861485)) else (if q < 39883790 then (q == 39875747) else (q == 39883790))) else (if q < 39938702 then (if q < 39907892 then (q == 39886400) else (q == 39907892)) else (if q < 39985181 then (q == 39938702) else (q == 39985181)))) else (if q < 40109821 then (if q < 40039865 then (if q < 40037255 then (q == 40015991) else (q == 40037255)) else (if q < 40108229 then (q == 40039865) else (q == 40108229))) else (if q < 40201159 then (if q < 40139944 then (q == 40109821) else (q == 40139944)) else (if q < 40216931 then (q == 40201159) else (q == 40216931)))))) else (if q < 40685594 then (if q < 40473172 then (if q < 40278448 then (if q < 40250065 then (if q < 40236307 then (q == 40219255) else (q == 40236307)) else (if q < 40261694 then (q == 40250065) else (q == 40261694))) else (if q < 40351894 then (if q < 40345009 then (q == 40278448) else (q == 40345009)) else (if q < 40370396 then (q == 40351894) else (q == 40370396)))) else (if q < 40563292 then (if q < 40545350 then (if q < 40512522 then (q == 40473172) else (q == 40512522)) else (if q < 40550461 then (q == 40545350) else (q == 40550461))) else (if q < 40654784 then (if q < 40626637 then (q == 40563292) else (q == 40626637)) else (if q < 40672726 then (q == 40654784) else (q == 40672726))))) else (if q < 40948051 then (if q < 40726716 then (if q < 40703536 then (if q < 40701633 then (q == 40685594) else (q == 40701633)) else (if q < 40703926 then (q == 40703536) else (q == 40703926))) else (if q < 40855764 then (if q < 40855098 then (q == 40726716) else (q == 40855098)) else (if q < 40898863 then (q == 40855764) else (q == 40898863)))) else (if q < 41009229 then (if q < 40983842 then (if q < 40965993 then (q == 40948051) else (q == 40965993)) else (if q < 40984578 then (q == 40983842) else (q == 40984578))) else (if q < 41101396 then (if q < 41052328 then (q == 41009229) else (q == 41052328)) else (if q < 41220064 then (q == 41101396) else (q == 41220064))))))) else (if q < 42223753 then (if q < 41968110 then (if q < 41485172 then (if q < 41374172 then (if q < 41331707 then (if q < 41329277 then (q == 41220707) else (q == 41329277)) else (if q < 41373529 then (q == 41331707) else (q == 41373529))) else (if q < 41469521 then (if q < 41438711 then (q == 41374172) else (q == 41438711)) else (if q < 41474251 then (q == 41469521) else (q == 41474251)))) else (if q < 41731978 then (if q < 41667172 then (if q < 41557738 then (q == 41485172) else (q == 41557738)) else (if q < 41697982 then (q == 41667172) else (q == 41697982))) else (if q < 41960439 then (if q < 41799811 then (q == 41731978) else (q == 41799811)) else (if q < 41967599 then (q == 41960439) else (q == 41967599))))) else (if q < 42108354 then (if q < 42011209 then (if q < 41987711 then (if q < 41970209 then (q == 41968110) else (q == 41970209)) else (if q < 41998378 then (q == 41987711) else (q == 41998378))) else (if q < 42077544 then (if q < 42076812 then (q == 42011209) else (q == 42076812)) else (if q < 42106935 then (q == 42077544) else (q == 42106935)))) else (if q < 42151453 then (if q < 42121064 then (if q < 42120643 then (q == 42108354) else (q == 42120643)) else (if q < 42123674 then (q == 42121064) else (q == 42123674))) else (if q < 42186246 then (if q < 42151843 then (q == 42151453) else (q == 42151843)) else (if q < 42217056 then (q == 42186246) else (q == 42217056)))))) else (if q < 42822089 then (if q < 42447520 then (if q < 42370811 then (if q < 42303681 then (if q < 42232452 then (q == 42223753) else (q == 42232452)) else (if q < 42307276 then (q == 42303681) else (q == 42307276))) else (if q < 42413910 then (if q < 42385917 then (q == 42370811) else (q == 42385917)) else (if q < 42416710 then (q == 42413910) else (q == 42416710)))) else (if q < 42709977 then (if q < 42479513 then (if q < 42457146 then (q == 42447520) else (q == 42457146)) else (if q < 42668624 then (q == 42479513) else (q == 42668624))) else (if q < 42745913 then (if q < 42735246 then (q == 42709977) else (q == 42735246)) else (if q < 42758744 then (q == 42745913) else (q == 42758744))))) else (if q < 43110068 then (if q < 42922168 then (if q < 42898988 then (if q < 42868178 then (q == 42822089) else (q == 42868178)) else (if q < 42899378 then (q == 42898988) else (q == 42899378))) else (if q < 43000099 then (if q < 42979987 then (q == 42922168) else (q == 42979987)) else (if q < 43068387 then (q == 43000099) else (q == 43068387)))) else (if q < 43330630 then (if q < 43161445 then (if q < 43133452 then (q == 43110068) else (q == 43133452)) else (if q < 43319664 then (q == 43161445) else (q == 43319664))) else (if q < 43416027 then (if q < 43415516 then (q == 43330630) else (q == 43415516)) else (if q < 43429098 then (q == 43416027) else (if q < 43433458 then (q == 43429098) else (q == 43433458))))))))))) else (if q < 53515600 then (if q < 48452412 then (if q < 45806174 then (if q < 44653971 then (if q < 44078165 then (if q < 43722365 then (if q < 43568981 then (if q < 43525461 then (if q < 43524729 then (q == 43459908) else (q == 43524729)) else (if q < 43556271 then (q == 43525461) else (q == 43556271))) else (if q < 43634163 then (if q < 43586923 then (q == 43568981) else (q == 43586923)) else (if q < 43664973 then (q == 43634163) else (q == 43664973)))) else (if q < 43906436 then (if q < 43818728 then (if q < 43747634 then (q == 43722365) else (q == 43747634)) else (if q < 43857603 then (q == 43818728) else (q == 43857603))) else (if q < 44015870 then (if q < 43927430 then (q == 43906436) else (q == 43927430)) else (if q < 44046680 then (q == 44015870) else (q == 44046680))))) else (if q < 44303806 then (if q < 44183163 then (if q < 44122456 then (if q < 44080775 then (q == 44078165) else (q == 44080775)) else (if q < 44163562 then (q == 44122456) else (q == 44163562))) else (if q < 44199443 then (if q < 44190744 then (q == 44183163) else (q == 44190744)) else (if q < 44272996 then (q == 44199443) else (q == 44272996)))) else (if q < 44427904 then (if q < 44334406 then (if q < 44309137 then (q == 44303806) else (q == 44309137)) else (if q < 44352908 then (q == 44334406) else (q == 44352908))) else (if q < 44566263 then (if q < 44452987 then (q == 44427904) else (q == 44452987)) else (if q < 44581369 then (q == 44566263) else (q == 44581369)))))) else (if q < 45203132 then (if q < 44991741 then (if q < 44869991 then (if q < 44794215 then (if q < 44763405 then (q == 44653971) else (q == 44763405)) else (if q < 44838276 then (q == 44794215) else (q == 44838276))) else (if q < 44946978 then (if q < 44881375 then (q == 44869991) else (q == 44881375)) else (if q < 44967090 then (q == 44946978) else (q == 44967090)))) else (if q < 45100443 then (if q < 45056672 then (if q < 45034840 then (q == 44991741) else (q == 45034840)) else (if q < 45083908 then (q == 45056672) else (q == 45083908))) else (if q < 45195551 then (if q < 45177442 then (q == 45100443) else (q == 45177442)) else (if q < 45200522 then (q == 45195551) else (q == 45200522))))) else (if q < 45512907 then (if q < 45396089 then (if q < 45305520 then (if q < 45286655 then (q == 45203132) else (q == 45286655)) else (if q < 45330907 then (q == 45305520) else (q == 45330907))) else (if q < 45426899 then (if q < 45403473 then (q == 45396089) else (q == 45403473)) else (if q < 45456763 then (q == 45426899) else (q == 45456763)))) else (if q < 45689356 then (if q < 45543717 then (if q < 45526082 then (q == 45512907) else (q == 45526082)) else (if q < 45628910 then (q == 45543717) else (q == 45628910))) else (if q < 45782323 then (if q < 45714625 then (q == 45689356) else (q == 45714625)) else (if q < 45782375 then (q == 45782323) else (q == 45782375))))))) else (if q < 47187193 then (if q < 46504589 then (if q < 46286193 then (if q < 46189830 then (if q < 46089447 then (if q < 45831443 then (q == 45806174) else (q == 45831443)) else (if q < 46101888 then (q == 46089447) else (q == 46101888))) else (if q < 46211322 then (if q < 46206265 then (q == 46189830) else (q == 46206265)) else (if q < 46242132 then (q == 46211322) else (q == 46242132)))) else (if q < 46394895 then (if q < 46317908 then (if q < 46289788 then (q == 46286193) else (q == 46289788)) else (if q < 46343295 then (q == 46317908) else (q == 46343295))) else (if q < 46430032 then (if q < 46399222 then (q == 46394895) else (q == 46399222)) else (if q < 46439658 then (q == 46430032) else (q == 46439658))))) else (if q < 46930067 then (if q < 46692489 then (if q < 46548360 then (if q < 46529858 then (q == 46504589) else (q == 46529858)) else (if q < 46648439 then (q == 46548360) else (q == 46648439))) else (if q < 46836982 then (if q < 46776602 then (q == 46692489) else (q == 46776602)) else (if q < 46904680 then (q == 46836982) else (q == 46904680)))) else (if q < 47050899 then (if q < 47033728 then (if q < 46953800 then (q == 46930067) else (q == 46953800)) else (if q < 47037323 then (q == 47033728) else (q == 47037323))) else (if q < 47162542 then (if q < 47146757 then (q == 47050899) else (q == 47146757)) else (if q < 47177567 then (q == 47162542) else (q == 47177567)))))) else (if q < 47773165 then (if q < 47510708 then (if q < 47411610 then (if q < 47302176 then (if q < 47279360 then (q == 47187193) else (q == 47279360)) else (if q < 47370464 then (q == 47302176) else (q == 47370464))) else (if q < 47442420 then (if q < 47440024 then (q == 47411610) else (q == 47440024)) else (if q < 47479898 then (q == 47442420) else (q == 47479898)))) else (if q < 47677602 then (if q < 47632707 then (if q < 47524137 then (q == 47510708) else (q == 47524137)) else (if q < 47652215 then (q == 47632707) else (q == 47652215))) else (if q < 47742141 then (if q < 47704877 then (q == 47677602) else (q == 47704877)) else (if q < 47772951 then (q == 47742141) else (q == 47772951))))) else (if q < 48173256 then (if q < 48060677 then (if q < 48035408 then (if q < 47798434 then (q == 47773165) else (q == 47798434)) else (if q < 48049711 then (q == 48035408) else (q == 48049711))) else (if q < 48156821 then (if q < 48063287 then (q == 48060677) else (q == 48063287)) else (if q < 48159145 then (q == 48156821) else (q == 48159145)))) else (if q < 48310286 then (if q < 48273639 then (if q < 48189955 then (q == 48173256) else (q == 48189955)) else (if q < 48284899 then (q == 48273639) else (q == 48284899))) else (if q < 48382852 then (if q < 48380242 then (q == 48310286) else (q == 48380242)) else (if q < 48401717 then (q == 48382852) else (if q < 48427104 then (q == 48401717) else (q == 48427104))))))))) else (if q < 50630951 then (if q < 49607062 then (if q < 48972054 then (if q < 48636483 then (if q < 48520486 then (if q < 48489676 then (if q < 48485240 then (q == 48452412) else (q == 48485240)) else (if q < 48492286 then (q == 48489676) else (q == 48492286))) else (if q < 48594674 then (if q < 48523096 then (q == 48520486) else (q == 48523096)) else (if q < 48625484 then (q == 48594674) else (q == 48625484)))) else (if q < 48785553 then (if q < 48776727 then (if q < 48745917 then (q == 48636483) else (q == 48745917)) else (if q < 48782943 then (q == 48776727) else (q == 48782943))) else (if q < 48887941 then (if q < 48810822 then (q == 48785553) else (q == 48810822)) else (if q < 48920791 then (q == 48887941) else (q == 48920791))))) else (if q < 49313419 then (if q < 49183034 then (if q < 49125519 then (if q < 49039184 then (q == 48972054) else (q == 49039184)) else (if q < 49159954 then (q == 49125519) else (q == 49159954))) else (if q < 49246351 then (if q < 49185644 then (q == 49183034) else (q == 49185644)) else (if q < 49269167 then (q == 49246351) else (q == 49269167)))) else (if q < 49495419 then (if q < 49385985 then (if q < 49378601 then (q == 49313419) else (q == 49378601)) else (if q < 49409411 then (q == 49385985) else (q == 49409411))) else (if q < 49508594 then (if q < 49497628 then (q == 49495419) else (q == 49497628)) else (if q < 49526229 then (q == 49508594) else (q == 49526229)))))) else (if q < 50172342 then (if q < 49937593 then (if q < 49828159 then (if q < 49671868 then (if q < 49637872 then (q == 49607062) else (q == 49637872)) else (if q < 49788686 then (q == 49671868) else (q == 49788686))) else (if q < 49907489 then (if q < 49900329 then (q == 49828159) else (q == 49900329)) else (if q < 49933179 then (q == 49907489) else (q == 49933179)))) else (if q < 50084400 then (if q < 50016702 then (if q < 49968403 then (q == 49937593) else (q == 49968403)) else (if q < 50060954 then (q == 50016702) else (q == 50060954))) else (if q < 50133520 then (if q < 50126136 then (q == 50084400) else (q == 50126136)) else (if q < 50156946 then (q == 50133520) else (q == 50156946))))) else (if q < 50273764 then (if q < 50240630 then (if q < 50224644 then (if q < 50193834 then (q == 50172342) else (q == 50193834)) else (if q < 50230860 then (q == 50224644) else (q == 50230860))) else (if q < 50256129 then (if q < 50242954 then (q == 50240630) else (q == 50242954)) else (if q < 50258739 then (q == 50256129) else (q == 50258739)))) else (if q < 50419403 then (if q < 50368708 then (if q < 50325807 then (q == 50273764) else (q == 50325807)) else (if q < 50394095 then (q == 50368708) else (q == 50394095))) else (if q < 50502873 then (if q < 50487101 then (q == 50419403) else (q == 50487101)) else (if q < 50536221 then (q == 50502873) else (q == 50536221))))))) else (if q < 52100511 then (if q < 51406483 then (if q < 51250408 then (if q < 50941369 then (if q < 50831935 then (if q < 50656338 then (q == 50630951) else (q == 50656338)) else (if q < 50919877 then (q == 50831935) else (q == 50919877))) else (if q < 51073342 then (if q < 50972179 then (q == 50941369) else (q == 50972179)) else (if q < 51234636 then (q == 51073342) else (q == 51234636)))) else (if q < 51355406 then (if q < 51270520 then (if q < 51253018 then (q == 51250408) else (q == 51253018)) else (if q < 51352976 then (q == 51270520) else (q == 51352976))) else (if q < 51381096 then (if q < 51378486 then (q == 51355406) else (q == 51378486)) else (if q < 51403873 then (q == 51381096) else (q == 51403873))))) else (if q < 51604863 then (if q < 51506649 then (if q < 51464619 then (if q < 51462410 then (q == 51406483) else (q == 51462410)) else (if q < 51493220 then (q == 51464619) else (q == 51493220))) else (if q < 51574053 then (if q < 51508871 then (q == 51506649) else (q == 51508871)) else (if q < 51581437 then (q == 51574053) else (q == 51581437)))) else (if q < 51755677 then (if q < 51690871 then (if q < 51660114 then (q == 51604863) else (q == 51660114)) else (if q < 51721681 then (q == 51690871) else (q == 51721681))) else (if q < 51984138 then (if q < 51867320 then (q == 51755677) else (q == 51867320)) else (if q < 52018055 then (q == 51984138) else (q == 52018055)))))) else (if q < 52521259 then (if q < 52367794 then (if q < 52256151 then (if q < 52209945 then (if q < 52139333 then (q == 52100511) else (q == 52139333)) else (if q < 52240755 then (q == 52209945) else (q == 52240755))) else (if q < 52362754 then (if q < 52292798 then (q == 52256151) else (q == 52292798)) else (if q < 52365364 then (q == 52362754) else (q == 52365364)))) else (if q < 52474798 then (if q < 52409616 then (if q < 52392877 then (q == 52367794) else (q == 52392877)) else (if q < 52472188 then (q == 52409616) else (q == 52472188))) else (if q < 52503212 then (if q < 52502998 then (q == 52474798) else (q == 52502998)) else (if q < 52505608 then (q == 52503212) else (q == 52505608))))) else (if q < 53040333 then (if q < 52851790 then (if q < 52765455 then (if q < 52698325 then (q == 52521259) else (q == 52698325)) else (if q < 52768065 then (q == 52765455) else (q == 52768065))) else (if q < 52954566 then (if q < 52886868 then (q == 52851790) else (q == 52886868)) else (if q < 53003686 then (q == 52954566) else (q == 53003686)))) else (if q < 53157151 then (if q < 53112899 then (if q < 53108031 then (q == 53040333) else (q == 53108031)) else (if q < 53140412 then (q == 53112899) else (q == 53140412))) else (if q < 53253143 then (if q < 53222333 then (q == 53157151) else (q == 53222333)) else (if q < 53354329 then (q == 53253143) else (if q < 53465972 then (q == 53354329) else (q == 53465972)))))))))) else (if q < 61402185 then (if q < 57581837 then (if q < 55224221 then (if q < 54451603 then (if q < 53950915 then (if q < 53702101 then (if q < 53657862 then (if q < 53548428 then (q == 53515600) else (q == 53548428)) else (if q < 53688672 then (q == 53657862) else (q == 53688672))) else (if q < 53855566 then (if q < 53810671 then (q == 53702101) else (q == 53810671)) else (if q < 53920105 then (q == 53855566) else (q == 53920105)))) else (if q < 54223142 then (if q < 54101864 then (if q < 53951129 then (q == 53950915) else (q == 53951129)) else (if q < 54213372 then (q == 54101864) else (q == 54213372))) else (if q < 54366717 then (if q < 54334785 then (q == 54223142) else (q == 54334785)) else (if q < 54376607 then (q == 54366717) else (q == 54376607))))) else (if q < 54670250 then (if q < 54560816 then (if q < 54488250 then (if q < 54476686 then (q == 54451603) else (q == 54476686)) else (if q < 54558206 then (q == 54488250) else (q == 54558206))) else (if q < 54605068 then (if q < 54588329 then (q == 54560816) else (q == 54588329)) else (if q < 54667640 then (q == 54605068) else (q == 54667640)))) else (if q < 54963517 then (if q < 54701060 then (if q < 54698450 then (q == 54670250) else (q == 54698450)) else (if q < 54960907 then (q == 54701060) else (q == 54960907))) else (if q < 55114252 then (if q < 54970677 then (q == 54963517) else (q == 54970677)) else (if q < 55124142 then (q == 55114252) else (q == 55124142)))))) else (if q < 56333708 then (if q < 55682031 then (if q < 55388995 then (if q < 55235530 then (if q < 55232920 then (q == 55224221) else (q == 55232920)) else (if q < 55386385 then (q == 55235530) else (q == 55386385))) else (if q < 55549781 then (if q < 55489074 then (q == 55388995) else (q == 55489074)) else (if q < 55572597 then (q == 55549781) else (q == 55572597)))) else (if q < 56000567 then (if q < 55975298 then (if q < 55712841 then (q == 55682031) else (q == 55712841)) else (if q < 55983065 then (q == 55975298) else (q == 55983065))) else (if q < 56236609 then (if q < 56136530 then (q == 56000567) else (q == 56136530)) else (if q < 56320132 then (q == 56236609) else (q == 56320132))))) else (if q < 56722833 then (if q < 56562169 then (if q < 56429566 then (if q < 56418594 then (q == 56333708) else (q == 56418594)) else (if q < 56460376 then (q == 56429566) else (q == 56460376))) else (if q < 56672138 then (if q < 56572059 then (q == 56562169) else (q == 56572059)) else (if q < 56680837 then (q == 56672138) else (q == 56680837)))) else (if q < 57428372 then (if q < 57081243 then (if q < 56834302 then (q == 56722833) else (q == 56834302)) else (if q < 57122924 then (q == 57081243) else (q == 57122924))) else (if q < 57448484 then (if q < 57430982 then (q == 57428372) else (q == 57430982)) else (if q < 57456065 then (q == 57448484) else (q == 57456065))))))) else (if q < 59525763 then (if q < 58513375 then (if q < 57908293 then (if q < 57765840 then (if q < 57656406 then (if q < 57584447 then (q == 57581837) else (q == 57584447)) else (if q < 57684526 then (q == 57656406) else (q == 57684526))) else (if q < 57796650 then (if q < 57768049 then (q == 57765840) else (q == 57768049)) else (if q < 57877483 then (q == 57796650) else (q == 57877483)))) else (if q < 58196019 then (if q < 58084376 then (if q < 58059107 then (q == 57908293) else (q == 58059107)) else (if q < 58170750 then (q == 58084376) else (q == 58170750))) else (if q < 58403941 then (if q < 58203600 then (q == 58196019) else (q == 58203600)) else (if q < 58442763 then (q == 58403941) else (q == 58442763))))) else (if q < 58809038 then (if q < 58596228 then (if q < 58544185 then (if q < 58529160 then (q == 58513375) else (q == 58529160)) else (if q < 58570841 then (q == 58544185) else (q == 58570841))) else (if q < 58778228 then (if q < 58668794 then (q == 58596228) else (q == 58668794)) else (if q < 58806642 then (q == 58778228) else (q == 58806642)))) else (if q < 59206733 then (if q < 59096764 then (if q < 59071495 then (q == 58809038) else (q == 59071495)) else (if q < 59190298 then (q == 59096764) else (q == 59190298))) else (if q < 59343763 then (if q < 59318376 then (q == 59206733) else (q == 59318376)) else (if q < 59416329 then (q == 59343763) else (q == 59416329)))))) else (if q < 60635785 then (if q < 60219121 then (if q < 59819030 then (if q < 59556573 then (if q < 59532293 then (q == 59525763) else (q == 59532293)) else (if q < 59651517 then (q == 59556573) else (q == 59651517))) else (if q < 59961292 then (if q < 59851858 then (q == 59819030) else (q == 59851858)) else (if q < 59992102 then (q == 59961292) else (q == 59992102)))) else (if q < 60412078 then (if q < 60279828 then (if q < 60254559 then (q == 60219121) else (q == 60254559)) else (if q < 60302644 then (q == 60279828) else (q == 60302644))) else (if q < 60526572 then (if q < 60442888 then (q == 60412078) else (q == 60442888)) else (if q < 60544681 then (q == 60526572) else (q == 60544681))))) else (if q < 60864246 then (if q < 60705345 then (if q < 60654650 then (if q < 60638215 then (q == 60635785) else (q == 60638215)) else (if q < 60680037 then (q == 60654650) else (q == 60680037))) else (if q < 60776029 then (if q < 60745219 then (q == 60705345) else (q == 60745219)) else (if q < 60791680 then (q == 60776029) else (q == 60791680)))) else (if q < 61063755 then (if q < 61004490 then (if q < 60973680 then (q == 60864246) else (q == 60973680)) else (if q < 61038486 then (q == 61004490) else (q == 61038486))) else (if q < 61274107 then (if q < 61266947 then (q == 61063755) else (q == 61266947)) else (if q < 61292216 then (q == 61274107) else (if q < 61383320 then (q == 61292216) else (q == 61383320))))))))) else (if q < 65506076 then (if q < 63259207 then (if q < 62439960 then (if q < 61786021 then (if q < 61538960 then (if q < 61492754 then (if q < 61427572 then (q == 61402185) else (q == 61427572)) else (if q < 61523564 then (q == 61492754) else (q == 61523564))) else (if q < 61692425 then (if q < 61667038 then (q == 61538960) else (q == 61667038)) else (if q < 61750561 then (q == 61692425) else (q == 61750561)))) else (if q < 62186112 then (if q < 61890805 then (if q < 61859995 then (q == 61786021) else (q == 61859995)) else (if q < 62153262 then (q == 61890805) else (q == 62153262))) else (if q < 62386453 then (if q < 62286495 then (q == 62186112) else (q == 62286495)) else (if q < 62414573 then (q == 62386453) else (q == 62414573))))) else (if q < 62789154 then (if q < 62526697 then (if q < 62498096 then (if q < 62495887 then (q == 62439960) else (q == 62495887)) else (if q < 62511672 then (q == 62498096) else (q == 62511672))) else (if q < 62638340 then (if q < 62607530 then (q == 62526697) else (q == 62607530)) else (if q < 62722024 then (q == 62638340) else (q == 62722024)))) else (if q < 62940671 then (if q < 62875489 then (if q < 62831237 then (q == 62789154) else (q == 62831237)) else (if q < 62900797 then (q == 62875489) else (q == 62900797))) else (if q < 63172810 then (if q < 62971481 then (q == 62940671) else (q == 62971481)) else (if q < 63233938 then (q == 63172810) else (q == 63233938)))))) else (if q < 64381564 then (if q < 63734412 then (if q < 63508275 then (if q < 63398841 then (if q < 63326275 then (q == 63259207) else (q == 63326275)) else (if q < 63505951 then (q == 63398841) else (q == 63505951))) else (if q < 63634029 then (if q < 63539085 then (q == 63508275) else (q == 63539085)) else (if q < 63659416 then (q == 63634029) else (q == 63659416)))) else (if q < 63943804 then (if q < 63834370 then (if q < 63801542 then (q == 63734412) else (q == 63801542)) else (if q < 63887877 then (q == 63834370) else (q == 63887877))) else (if q < 64237071 then (if q < 63974614 then (q == 63943804) else (q == 63974614)) else (if q < 64253486 then (q == 64237071) else (q == 64253486))))) else (if q < 64956192 then (if q < 64691339 then (if q < 64581905 then (if q < 64406951 then (q == 64381564) else (q == 64406951)) else (if q < 64620727 then (q == 64581905) else (q == 64620727))) else (if q < 64774192 then (if q < 64722149 then (q == 64691339) else (q == 64722149)) else (if q < 64846758 then (q == 64774192) else (q == 64846758)))) else (if q < 65256619 then (if q < 64987002 then (if q < 64984606 then (q == 64956192) else (q == 64984606)) else (if q < 65249459 then (q == 64987002) else (q == 65249459))) else (if q < 65368262 then (if q < 65365832 then (q == 65256619) else (q == 65365832)) else (if q < 65410084 then (q == 65368262) else (if q < 65475266 then (q == 65410084) else (q == 65475266)))))))) else (if q < 69562637 then (if q < 67216450 then (if q < 65996994 then (if q < 65703727 then (if q < 65594293 then (if q < 65521727 then (q == 65506076) else (q == 65521727)) else (if q < 65701403 then (q == 65594293) else (q == 65701403))) else (if q < 65768533 then (if q < 65734537 then (q == 65703727) else (q == 65734537)) else (if q < 65854868 then (q == 65768533) else (q == 65854868)))) else (if q < 66813749 then (if q < 66422472 then (if q < 66269007 then (q == 65996994) else (q == 66269007)) else (if q < 66704536 then (q == 66422472) else (q == 66704536))) else (if q < 66923183 then (if q < 66858001 then (q == 66813749) else (q == 66858001)) else (if q < 66953993 then (q == 66923183) else (q == 66953993))))) else (if q < 67870389 then (if q < 67605536 then (if q < 67452071 then (if q < 67367185 then (q == 67216450) else (q == 67367185)) else (if q < 67561284 then (q == 67452071) else (q == 67561284))) else (if q < 67701528 then (if q < 67670718 then (q == 67605536) else (q == 67670718)) else (if q < 67716924 then (q == 67701528) else (q == 67716924)))) else (if q < 68464459 then (if q < 68235998 then (if q < 67963985 then (q == 67870389) else (q == 67963985)) else (if q < 68389463 then (q == 68235998) else (q == 68389463))) else (if q < 68617924 then (if q < 68489542 then (q == 68464459) else (q == 68489542)) else (if q < 68815102 then (q == 68617924) else (q == 68815102)))))) else (if q < 73864714 then (if q < 71778696 then (if q < 70431450 then (if q < 69837380 then (if q < 69683915 then (q == 69562637) else (q == 69683915)) else (if q < 69937459 then (q == 69837380) else (q == 69937459))) else (if q < 70684994 then (if q < 70584915 then (q == 70431450) else (q == 70584915)) else (if q < 71669262 then (q == 70684994) else (q == 71669262)))) else (if q < 73226613 then (if q < 72071963 then (if q < 71809506 then (q == 71778696) else (q == 71809506)) else (if q < 73117179 then (q == 72071963) else (q == 73117179))) else (if q < 73519880 then (if q < 73257423 then (q == 73226613) else (q == 73257423)) else (if q < 73545149 then (q == 73519880) else (q == 73545149))))) else (if q < 76140810 then (if q < 74539428 then (if q < 74004958 then (if q < 73974148 then (q == 73864714) else (q == 73974148)) else (if q < 74267415 then (q == 74004958) else (q == 74267415))) else (if q < 74692893 then (if q < 74667506 then (q == 74539428) else (q == 74667506)) else (if q < 75987345 then (q == 74692893) else (q == 75987345)))) else (if q < 77956660 then (if q < 76888345 then (if q < 76734880 then (q == 76140810) else (q == 76734880)) else (if q < 77847226 then (q == 76888345) else (q == 77847226))) else (if q < 78249927 then (if q < 77987470 then (q == 77956660) else (q == 77987470)) else (if q < 80717392 then (q == 78249927) else (if q < 80870857 then (q == 80717392) else (q == 80870857))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up3 : scan (rejectedDemand queries 239061468 30085745 hit3) (upCost.drop 0) 3 60600468 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk0 : scan (hit3) (downCost.drop 34) 3 80870857 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk1 : scan (hit3) (downCost.drop 34) 2 58481568 22389289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk2 : scan (hit3) (downCost.drop 33) 3 80870857 0 = false := by
  change scan (hit3) (22389289 :: downCost.drop 34) 3 80870857 0 = false
  exact scan_reassemble (hit3) 22389289 (downCost.drop 34) 3 80870857 0
    (by decide) (by decide) down3Chunk0 down3Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk3 : scan (hit3) (downCost.drop 33) 2 58503487 22367370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk4 : scan (hit3) (downCost.drop 32) 3 80870857 0 = false := by
  change scan (hit3) (22367370 :: downCost.drop 33) 3 80870857 0 = false
  exact scan_reassemble (hit3) 22367370 (downCost.drop 33) 3 80870857 0
    (by decide) (by decide) down3Chunk2 down3Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk5 : scan (hit3) (downCost.drop 32) 2 58515931 22354926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk6 : scan (hit3) (downCost.drop 31) 3 80870857 0 = false := by
  change scan (hit3) (22354926 :: downCost.drop 32) 3 80870857 0 = false
  exact scan_reassemble (hit3) 22354926 (downCost.drop 32) 3 80870857 0
    (by decide) (by decide) down3Chunk4 down3Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk7 : scan (hit3) (downCost.drop 31) 2 58559897 22310960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk8 : scan (hit3) (downCost.drop 30) 3 80870857 0 = false := by
  change scan (hit3) (22310960 :: downCost.drop 31) 3 80870857 0 = false
  exact scan_reassemble (hit3) 22310960 (downCost.drop 31) 3 80870857 0
    (by decide) (by decide) down3Chunk6 down3Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk9 : scan (hit3) (downCost.drop 30) 2 58595348 22275509 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk10 : scan (hit3) (downCost.drop 29) 3 80870857 0 = false := by
  change scan (hit3) (22275509 :: downCost.drop 30) 3 80870857 0 = false
  exact scan_reassemble (hit3) 22275509 (downCost.drop 30) 3 80870857 0
    (by decide) (by decide) down3Chunk8 down3Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk11 : scan (hit3) (downCost.drop 29) 2 58659031 22211826 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk12 : scan (hit3) (downCost.drop 28) 3 80870857 0 = false := by
  change scan (hit3) (22211826 :: downCost.drop 29) 3 80870857 0 = false
  exact scan_reassemble (hit3) 22211826 (downCost.drop 29) 3 80870857 0
    (by decide) (by decide) down3Chunk10 down3Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk13 : scan (hit3) (downCost.drop 28) 2 58766477 22104380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk14 : scan (hit3) (downCost.drop 27) 3 80870857 0 = false := by
  change scan (hit3) (22104380 :: downCost.drop 28) 3 80870857 0 = false
  exact scan_reassemble (hit3) 22104380 (downCost.drop 28) 3 80870857 0
    (by decide) (by decide) down3Chunk12 down3Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk15 : scan (hit3) (downCost.drop 27) 2 58831190 22039667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk16 : scan (hit3) (downCost.drop 26) 3 80870857 0 = false := by
  change scan (hit3) (22039667 :: downCost.drop 27) 3 80870857 0 = false
  exact scan_reassemble (hit3) 22039667 (downCost.drop 27) 3 80870857 0
    (by decide) (by decide) down3Chunk14 down3Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk17 : scan (hit3) (downCost.drop 26) 2 58866567 22004290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk18 : scan (hit3) (downCost.drop 25) 3 80870857 0 = false := by
  change scan (hit3) (22004290 :: downCost.drop 26) 3 80870857 0 = false
  exact scan_reassemble (hit3) 22004290 (downCost.drop 26) 3 80870857 0
    (by decide) (by decide) down3Chunk16 down3Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk19 : scan (hit3) (downCost.drop 25) 2 58943770 21927087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk20 : scan (hit3) (downCost.drop 24) 3 80870857 0 = false := by
  change scan (hit3) (21927087 :: downCost.drop 25) 3 80870857 0 = false
  exact scan_reassemble (hit3) 21927087 (downCost.drop 25) 3 80870857 0
    (by decide) (by decide) down3Chunk18 down3Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk21 : scan (hit3) (downCost.drop 24) 2 58985764 21885093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk22 : scan (hit3) (downCost.drop 23) 3 80870857 0 = false := by
  change scan (hit3) (21885093 :: downCost.drop 24) 3 80870857 0 = false
  exact scan_reassemble (hit3) 21885093 (downCost.drop 24) 3 80870857 0
    (by decide) (by decide) down3Chunk20 down3Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk23 : scan (hit3) (downCost.drop 23) 2 59076969 21793888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk24 : scan (hit3) (downCost.drop 22) 3 80870857 0 = false := by
  change scan (hit3) (21793888 :: downCost.drop 23) 3 80870857 0 = false
  exact scan_reassemble (hit3) 21793888 (downCost.drop 23) 3 80870857 0
    (by decide) (by decide) down3Chunk22 down3Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk25 : scan (hit3) (downCost.drop 22) 2 59481541 21389316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk26 : scan (hit3) (downCost.drop 21) 3 80870857 0 = false := by
  change scan (hit3) (21389316 :: downCost.drop 22) 3 80870857 0 = false
  exact scan_reassemble (hit3) 21389316 (downCost.drop 22) 3 80870857 0
    (by decide) (by decide) down3Chunk24 down3Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk27 : scan (hit3) (downCost.drop 21) 2 59624688 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk28 : scan (hit3) (downCost.drop 20) 3 80870857 0 = false := by
  change scan (hit3) (21246169 :: downCost.drop 21) 3 80870857 0 = false
  exact scan_reassemble (hit3) 21246169 (downCost.drop 21) 3 80870857 0
    (by decide) (by decide) down3Chunk26 down3Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk29 : scan (hit3) (downCost.drop 20) 2 59865419 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk30 : scan (hit3) (downCost.drop 19) 3 80870857 0 = false := by
  change scan (hit3) (21005438 :: downCost.drop 20) 3 80870857 0 = false
  exact scan_reassemble (hit3) 21005438 (downCost.drop 20) 3 80870857 0
    (by decide) (by decide) down3Chunk28 down3Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk31 : scan (hit3) (downCost.drop 19) 2 59953026 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk32 : scan (hit3) (downCost.drop 18) 3 80870857 0 = false := by
  change scan (hit3) (20917831 :: downCost.drop 19) 3 80870857 0 = false
  exact scan_reassemble (hit3) 20917831 (downCost.drop 19) 3 80870857 0
    (by decide) (by decide) down3Chunk30 down3Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk33 : scan (hit3) (downCost.drop 18) 2 60451290 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk34 : scan (hit3) (downCost.drop 17) 3 80870857 0 = false := by
  change scan (hit3) (20419567 :: downCost.drop 18) 3 80870857 0 = false
  exact scan_reassemble (hit3) 20419567 (downCost.drop 18) 3 80870857 0
    (by decide) (by decide) down3Chunk32 down3Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk35 : scan (hit3) (downCost.drop 17) 2 60563795 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk36 : scan (hit3) (downCost.drop 16) 3 80870857 0 = false := by
  change scan (hit3) (20307062 :: downCost.drop 17) 3 80870857 0 = false
  exact scan_reassemble (hit3) 20307062 (downCost.drop 17) 3 80870857 0
    (by decide) (by decide) down3Chunk34 down3Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk37 : scan (hit3) (downCost.drop 16) 2 60929160 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk38 : scan (hit3) (downCost.drop 15) 3 80870857 0 = false := by
  change scan (hit3) (19941697 :: downCost.drop 16) 3 80870857 0 = false
  exact scan_reassemble (hit3) 19941697 (downCost.drop 16) 3 80870857 0
    (by decide) (by decide) down3Chunk36 down3Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk39 : scan (hit3) (downCost.drop 15) 2 61338904 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk40 : scan (hit3) (downCost.drop 14) 3 80870857 0 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 3 80870857 0 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 3 80870857 0
    (by decide) (by decide) down3Chunk38 down3Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk41 : scan (hit3) (downCost.drop 15) 2 61638423 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk42 : scan (hit3) (downCost.drop 15) 1 42106470 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk43 : scan (hit3) (downCost.drop 14) 2 61638423 19232434 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 61638423 19232434 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 61638423 19232434
    (by decide) (by decide) down3Chunk41 down3Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk44 : scan (hit3) (downCost.drop 13) 3 80870857 0 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 3 80870857 0 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 3 80870857 0
    (by decide) (by decide) down3Chunk40 down3Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk45 : scan (hit3) (downCost.drop 15) 2 62129876 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk46 : scan (hit3) (downCost.drop 15) 1 42597923 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk47 : scan (hit3) (downCost.drop 14) 2 62129876 18740981 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 62129876 18740981 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 62129876 18740981
    (by decide) (by decide) down3Chunk45 down3Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk48 : scan (hit3) (downCost.drop 14) 1 42897442 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk49 : scan (hit3) (downCost.drop 13) 2 62129876 18740981 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 62129876 18740981 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 62129876 18740981
    (by decide) (by decide) down3Chunk47 down3Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk50 : scan (hit3) (downCost.drop 12) 3 80870857 0 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 3 80870857 0 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 3 80870857 0
    (by decide) (by decide) down3Chunk44 down3Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk51 : scan (hit3) (downCost.drop 15) 2 62675212 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk52 : scan (hit3) (downCost.drop 15) 1 43143259 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk53 : scan (hit3) (downCost.drop 14) 2 62675212 18195645 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 62675212 18195645 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 62675212 18195645
    (by decide) (by decide) down3Chunk51 down3Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk54 : scan (hit3) (downCost.drop 14) 1 43442778 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk55 : scan (hit3) (downCost.drop 13) 2 62675212 18195645 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 62675212 18195645 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 62675212 18195645
    (by decide) (by decide) down3Chunk53 down3Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk56 : scan (hit3) (downCost.drop 13) 1 43934231 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk57 : scan (hit3) (downCost.drop 12) 2 62675212 18195645 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 62675212 18195645 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 62675212 18195645
    (by decide) (by decide) down3Chunk55 down3Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk58 : scan (hit3) (downCost.drop 11) 3 80870857 0 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 3 80870857 0 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 3 80870857 0
    (by decide) (by decide) down3Chunk50 down3Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk59 : scan (hit3) (downCost.drop 15) 2 62869618 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk60 : scan (hit3) (downCost.drop 15) 1 43337665 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk61 : scan (hit3) (downCost.drop 14) 2 62869618 18001239 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 62869618 18001239 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 62869618 18001239
    (by decide) (by decide) down3Chunk59 down3Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk62 : scan (hit3) (downCost.drop 14) 1 43637184 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk63 : scan (hit3) (downCost.drop 13) 2 62869618 18001239 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 62869618 18001239 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 62869618 18001239
    (by decide) (by decide) down3Chunk61 down3Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk64 : scan (hit3) (downCost.drop 13) 1 44128637 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk65 : scan (hit3) (downCost.drop 12) 2 62869618 18001239 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 62869618 18001239 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 62869618 18001239
    (by decide) (by decide) down3Chunk63 down3Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk66 : scan (hit3) (downCost.drop 12) 1 44673973 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk67 : scan (hit3) (downCost.drop 11) 2 62869618 18001239 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 62869618 18001239 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 62869618 18001239
    (by decide) (by decide) down3Chunk65 down3Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk68 : scan (hit3) (downCost.drop 10) 3 80870857 0 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 3 80870857 0 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 3 80870857 0
    (by decide) (by decide) down3Chunk58 down3Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk69 : scan (hit3) (downCost.drop 15) 2 63942869 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk70 : scan (hit3) (downCost.drop 15) 1 44410916 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk71 : scan (hit3) (downCost.drop 14) 2 63942869 16927988 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 63942869 16927988 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 63942869 16927988
    (by decide) (by decide) down3Chunk69 down3Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk72 : scan (hit3) (downCost.drop 14) 1 44710435 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk73 : scan (hit3) (downCost.drop 13) 2 63942869 16927988 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 63942869 16927988 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 63942869 16927988
    (by decide) (by decide) down3Chunk71 down3Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk74 : scan (hit3) (downCost.drop 13) 1 45201888 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk75 : scan (hit3) (downCost.drop 12) 2 63942869 16927988 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 63942869 16927988 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 63942869 16927988
    (by decide) (by decide) down3Chunk73 down3Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk76 : scan (hit3) (downCost.drop 12) 1 45747224 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk77 : scan (hit3) (downCost.drop 11) 2 63942869 16927988 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 63942869 16927988 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 63942869 16927988
    (by decide) (by decide) down3Chunk75 down3Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk78 : scan (hit3) (downCost.drop 11) 1 45941630 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk79 : scan (hit3) (downCost.drop 10) 2 63942869 16927988 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 2 63942869 16927988 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 2 63942869 16927988
    (by decide) (by decide) down3Chunk77 down3Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk80 : scan (hit3) (downCost.drop 9) 3 80870857 0 = false := by
  change scan (hit3) (16927988 :: downCost.drop 10) 3 80870857 0 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 10) 3 80870857 0
    (by decide) (by decide) down3Chunk68 down3Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk81 : scan (hit3) (downCost.drop 15) 2 64178805 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk82 : scan (hit3) (downCost.drop 15) 1 44646852 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk83 : scan (hit3) (downCost.drop 14) 2 64178805 16692052 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 64178805 16692052 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 64178805 16692052
    (by decide) (by decide) down3Chunk81 down3Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk84 : scan (hit3) (downCost.drop 14) 1 44946371 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk85 : scan (hit3) (downCost.drop 13) 2 64178805 16692052 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 64178805 16692052 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 64178805 16692052
    (by decide) (by decide) down3Chunk83 down3Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk86 : scan (hit3) (downCost.drop 13) 1 45437824 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk87 : scan (hit3) (downCost.drop 12) 2 64178805 16692052 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 64178805 16692052 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 64178805 16692052
    (by decide) (by decide) down3Chunk85 down3Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk88 : scan (hit3) (downCost.drop 12) 1 45983160 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk89 : scan (hit3) (downCost.drop 11) 2 64178805 16692052 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 64178805 16692052 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 64178805 16692052
    (by decide) (by decide) down3Chunk87 down3Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk90 : scan (hit3) (downCost.drop 11) 1 46177566 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk91 : scan (hit3) (downCost.drop 10) 2 64178805 16692052 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 2 64178805 16692052 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 2 64178805 16692052
    (by decide) (by decide) down3Chunk89 down3Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk92 : scan (hit3) (downCost.drop 10) 1 47250817 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk93 : scan (hit3) (downCost.drop 9) 2 64178805 16692052 = false := by
  change scan (hit3) (16927988 :: downCost.drop 10) 2 64178805 16692052 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 10) 2 64178805 16692052
    (by decide) (by decide) down3Chunk91 down3Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk94 : scan (hit3) (downCost.drop 8) 3 80870857 0 = false := by
  change scan (hit3) (16692052 :: downCost.drop 9) 3 80870857 0 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 9) 3 80870857 0
    (by decide) (by decide) down3Chunk80 down3Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk95 : scan (hit3) (downCost.drop 15) 2 64673182 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk96 : scan (hit3) (downCost.drop 15) 1 45141229 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk97 : scan (hit3) (downCost.drop 14) 2 64673182 16197675 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 64673182 16197675 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 64673182 16197675
    (by decide) (by decide) down3Chunk95 down3Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk98 : scan (hit3) (downCost.drop 14) 1 45440748 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk99 : scan (hit3) (downCost.drop 13) 2 64673182 16197675 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 64673182 16197675 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 64673182 16197675
    (by decide) (by decide) down3Chunk97 down3Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk100 : scan (hit3) (downCost.drop 13) 1 45932201 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk101 : scan (hit3) (downCost.drop 12) 2 64673182 16197675 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 64673182 16197675 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 64673182 16197675
    (by decide) (by decide) down3Chunk99 down3Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk102 : scan (hit3) (downCost.drop 12) 1 46477537 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk103 : scan (hit3) (downCost.drop 11) 2 64673182 16197675 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 64673182 16197675 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 64673182 16197675
    (by decide) (by decide) down3Chunk101 down3Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk104 : scan (hit3) (downCost.drop 11) 1 46671943 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk105 : scan (hit3) (downCost.drop 10) 2 64673182 16197675 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 2 64673182 16197675 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 2 64673182 16197675
    (by decide) (by decide) down3Chunk103 down3Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk106 : scan (hit3) (downCost.drop 10) 1 47745194 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk107 : scan (hit3) (downCost.drop 9) 2 64673182 16197675 = false := by
  change scan (hit3) (16927988 :: downCost.drop 10) 2 64673182 16197675 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 10) 2 64673182 16197675
    (by decide) (by decide) down3Chunk105 down3Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk108 : scan (hit3) (downCost.drop 9) 1 47981130 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk109 : scan (hit3) (downCost.drop 8) 2 64673182 16197675 = false := by
  change scan (hit3) (16692052 :: downCost.drop 9) 2 64673182 16197675 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 9) 2 64673182 16197675
    (by decide) (by decide) down3Chunk107 down3Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk110 : scan (hit3) (downCost.drop 7) 3 80870857 0 = false := by
  change scan (hit3) (16197675 :: downCost.drop 8) 3 80870857 0 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 8) 3 80870857 0
    (by decide) (by decide) down3Chunk94 down3Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk111 : scan (hit3) (downCost.drop 15) 2 64931935 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk112 : scan (hit3) (downCost.drop 15) 1 45399982 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk113 : scan (hit3) (downCost.drop 14) 2 64931935 15938922 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 64931935 15938922 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 64931935 15938922
    (by decide) (by decide) down3Chunk111 down3Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk114 : scan (hit3) (downCost.drop 14) 1 45699501 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk115 : scan (hit3) (downCost.drop 13) 2 64931935 15938922 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 64931935 15938922 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 64931935 15938922
    (by decide) (by decide) down3Chunk113 down3Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk116 : scan (hit3) (downCost.drop 13) 1 46190954 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk117 : scan (hit3) (downCost.drop 12) 2 64931935 15938922 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 64931935 15938922 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 64931935 15938922
    (by decide) (by decide) down3Chunk115 down3Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk118 : scan (hit3) (downCost.drop 12) 1 46736290 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk119 : scan (hit3) (downCost.drop 11) 2 64931935 15938922 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 64931935 15938922 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 64931935 15938922
    (by decide) (by decide) down3Chunk117 down3Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk120 : scan (hit3) (downCost.drop 11) 1 46930696 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk121 : scan (hit3) (downCost.drop 10) 2 64931935 15938922 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 2 64931935 15938922 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 2 64931935 15938922
    (by decide) (by decide) down3Chunk119 down3Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk122 : scan (hit3) (downCost.drop 10) 1 48003947 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk123 : scan (hit3) (downCost.drop 9) 2 64931935 15938922 = false := by
  change scan (hit3) (16927988 :: downCost.drop 10) 2 64931935 15938922 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 10) 2 64931935 15938922
    (by decide) (by decide) down3Chunk121 down3Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk124 : scan (hit3) (downCost.drop 9) 1 48239883 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk125 : scan (hit3) (downCost.drop 8) 2 64931935 15938922 = false := by
  change scan (hit3) (16692052 :: downCost.drop 9) 2 64931935 15938922 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 9) 2 64931935 15938922
    (by decide) (by decide) down3Chunk123 down3Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk126 : scan (hit3) (downCost.drop 8) 1 48734260 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk127 : scan (hit3) (downCost.drop 7) 2 64931935 15938922 = false := by
  change scan (hit3) (16197675 :: downCost.drop 8) 2 64931935 15938922 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 8) 2 64931935 15938922
    (by decide) (by decide) down3Chunk125 down3Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk128 : scan (hit3) (downCost.drop 6) 3 80870857 0 = false := by
  change scan (hit3) (15938922 :: downCost.drop 7) 3 80870857 0 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 7) 3 80870857 0
    (by decide) (by decide) down3Chunk110 down3Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk129 : scan (hit3) (downCost.drop 15) 2 66656436 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk130 : scan (hit3) (downCost.drop 15) 1 47124483 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk131 : scan (hit3) (downCost.drop 14) 2 66656436 14214421 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 66656436 14214421 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 66656436 14214421
    (by decide) (by decide) down3Chunk129 down3Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk132 : scan (hit3) (downCost.drop 14) 1 47424002 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk133 : scan (hit3) (downCost.drop 13) 2 66656436 14214421 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 66656436 14214421 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 66656436 14214421
    (by decide) (by decide) down3Chunk131 down3Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk134 : scan (hit3) (downCost.drop 13) 1 47915455 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk135 : scan (hit3) (downCost.drop 12) 2 66656436 14214421 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 66656436 14214421 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 66656436 14214421
    (by decide) (by decide) down3Chunk133 down3Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk136 : scan (hit3) (downCost.drop 12) 1 48460791 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk137 : scan (hit3) (downCost.drop 11) 2 66656436 14214421 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 66656436 14214421 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 66656436 14214421
    (by decide) (by decide) down3Chunk135 down3Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk138 : scan (hit3) (downCost.drop 11) 1 48655197 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk139 : scan (hit3) (downCost.drop 10) 2 66656436 14214421 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 2 66656436 14214421 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 2 66656436 14214421
    (by decide) (by decide) down3Chunk137 down3Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk140 : scan (hit3) (downCost.drop 10) 1 49728448 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk141 : scan (hit3) (downCost.drop 9) 2 66656436 14214421 = false := by
  change scan (hit3) (16927988 :: downCost.drop 10) 2 66656436 14214421 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 10) 2 66656436 14214421
    (by decide) (by decide) down3Chunk139 down3Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk142 : scan (hit3) (downCost.drop 9) 1 49964384 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk143 : scan (hit3) (downCost.drop 8) 2 66656436 14214421 = false := by
  change scan (hit3) (16692052 :: downCost.drop 9) 2 66656436 14214421 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 9) 2 66656436 14214421
    (by decide) (by decide) down3Chunk141 down3Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk144 : scan (hit3) (downCost.drop 8) 1 50458761 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk145 : scan (hit3) (downCost.drop 7) 2 66656436 14214421 = false := by
  change scan (hit3) (16197675 :: downCost.drop 8) 2 66656436 14214421 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 8) 2 66656436 14214421
    (by decide) (by decide) down3Chunk143 down3Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk146 : scan (hit3) (downCost.drop 7) 1 50717514 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk147 : scan (hit3) (downCost.drop 6) 2 66656436 14214421 = false := by
  change scan (hit3) (15938922 :: downCost.drop 7) 2 66656436 14214421 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 7) 2 66656436 14214421
    (by decide) (by decide) down3Chunk145 down3Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk148 : scan (hit3) (downCost.drop 5) 3 80870857 0 = false := by
  change scan (hit3) (14214421 :: downCost.drop 6) 3 80870857 0 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 6) 3 80870857 0
    (by decide) (by decide) down3Chunk128 down3Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk149 : scan (hit3) (downCost.drop 15) 2 68701661 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk150 : scan (hit3) (downCost.drop 15) 1 49169708 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk151 : scan (hit3) (downCost.drop 14) 2 68701661 12169196 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 68701661 12169196 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 68701661 12169196
    (by decide) (by decide) down3Chunk149 down3Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk152 : scan (hit3) (downCost.drop 14) 1 49469227 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk153 : scan (hit3) (downCost.drop 13) 2 68701661 12169196 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 68701661 12169196 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 68701661 12169196
    (by decide) (by decide) down3Chunk151 down3Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk154 : scan (hit3) (downCost.drop 13) 1 49960680 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk155 : scan (hit3) (downCost.drop 12) 2 68701661 12169196 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 68701661 12169196 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 68701661 12169196
    (by decide) (by decide) down3Chunk153 down3Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk156 : scan (hit3) (downCost.drop 12) 1 50506016 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk157 : scan (hit3) (downCost.drop 11) 2 68701661 12169196 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 68701661 12169196 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 68701661 12169196
    (by decide) (by decide) down3Chunk155 down3Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk158 : scan (hit3) (downCost.drop 11) 1 50700422 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk159 : scan (hit3) (downCost.drop 10) 2 68701661 12169196 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 2 68701661 12169196 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 2 68701661 12169196
    (by decide) (by decide) down3Chunk157 down3Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk160 : scan (hit3) (downCost.drop 10) 1 51773673 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk161 : scan (hit3) (downCost.drop 9) 2 68701661 12169196 = false := by
  change scan (hit3) (16927988 :: downCost.drop 10) 2 68701661 12169196 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 10) 2 68701661 12169196
    (by decide) (by decide) down3Chunk159 down3Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk162 : scan (hit3) (downCost.drop 9) 1 52009609 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk163 : scan (hit3) (downCost.drop 8) 2 68701661 12169196 = false := by
  change scan (hit3) (16692052 :: downCost.drop 9) 2 68701661 12169196 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 9) 2 68701661 12169196
    (by decide) (by decide) down3Chunk161 down3Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk164 : scan (hit3) (downCost.drop 8) 1 52503986 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk165 : scan (hit3) (downCost.drop 7) 2 68701661 12169196 = false := by
  change scan (hit3) (16197675 :: downCost.drop 8) 2 68701661 12169196 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 8) 2 68701661 12169196
    (by decide) (by decide) down3Chunk163 down3Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk166 : scan (hit3) (downCost.drop 7) 1 52762739 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk167 : scan (hit3) (downCost.drop 6) 2 68701661 12169196 = false := by
  change scan (hit3) (15938922 :: downCost.drop 7) 2 68701661 12169196 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 7) 2 68701661 12169196
    (by decide) (by decide) down3Chunk165 down3Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk168 : scan (hit3) (downCost.drop 6) 1 54487240 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk169 : scan (hit3) (downCost.drop 5) 2 68701661 12169196 = false := by
  change scan (hit3) (14214421 :: downCost.drop 6) 2 68701661 12169196 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 6) 2 68701661 12169196
    (by decide) (by decide) down3Chunk167 down3Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk170 : scan (hit3) (downCost.drop 4) 3 80870857 0 = false := by
  change scan (hit3) (12169196 :: downCost.drop 5) 3 80870857 0 = false
  exact scan_reassemble (hit3) 12169196 (downCost.drop 5) 3 80870857 0
    (by decide) (by decide) down3Chunk148 down3Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk171 : scan (hit3) (downCost.drop 15) 2 69461096 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk172 : scan (hit3) (downCost.drop 15) 1 49929143 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk173 : scan (hit3) (downCost.drop 14) 2 69461096 11409761 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 69461096 11409761 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 69461096 11409761
    (by decide) (by decide) down3Chunk171 down3Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk174 : scan (hit3) (downCost.drop 14) 1 50228662 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk175 : scan (hit3) (downCost.drop 13) 2 69461096 11409761 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 69461096 11409761 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 69461096 11409761
    (by decide) (by decide) down3Chunk173 down3Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk176 : scan (hit3) (downCost.drop 13) 1 50720115 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk177 : scan (hit3) (downCost.drop 12) 2 69461096 11409761 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 69461096 11409761 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 69461096 11409761
    (by decide) (by decide) down3Chunk175 down3Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk178 : scan (hit3) (downCost.drop 12) 1 51265451 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk179 : scan (hit3) (downCost.drop 11) 2 69461096 11409761 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 69461096 11409761 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 69461096 11409761
    (by decide) (by decide) down3Chunk177 down3Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk180 : scan (hit3) (downCost.drop 11) 1 51459857 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk181 : scan (hit3) (downCost.drop 10) 2 69461096 11409761 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 2 69461096 11409761 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 2 69461096 11409761
    (by decide) (by decide) down3Chunk179 down3Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk182 : scan (hit3) (downCost.drop 10) 1 52533108 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk183 : scan (hit3) (downCost.drop 9) 2 69461096 11409761 = false := by
  change scan (hit3) (16927988 :: downCost.drop 10) 2 69461096 11409761 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 10) 2 69461096 11409761
    (by decide) (by decide) down3Chunk181 down3Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk184 : scan (hit3) (downCost.drop 9) 1 52769044 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk185 : scan (hit3) (downCost.drop 8) 2 69461096 11409761 = false := by
  change scan (hit3) (16692052 :: downCost.drop 9) 2 69461096 11409761 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 9) 2 69461096 11409761
    (by decide) (by decide) down3Chunk183 down3Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk186 : scan (hit3) (downCost.drop 8) 1 53263421 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk187 : scan (hit3) (downCost.drop 7) 2 69461096 11409761 = false := by
  change scan (hit3) (16197675 :: downCost.drop 8) 2 69461096 11409761 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 8) 2 69461096 11409761
    (by decide) (by decide) down3Chunk185 down3Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk188 : scan (hit3) (downCost.drop 7) 1 53522174 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk189 : scan (hit3) (downCost.drop 6) 2 69461096 11409761 = false := by
  change scan (hit3) (15938922 :: downCost.drop 7) 2 69461096 11409761 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 7) 2 69461096 11409761
    (by decide) (by decide) down3Chunk187 down3Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk190 : scan (hit3) (downCost.drop 6) 1 55246675 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk191 : scan (hit3) (downCost.drop 5) 2 69461096 11409761 = false := by
  change scan (hit3) (14214421 :: downCost.drop 6) 2 69461096 11409761 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 6) 2 69461096 11409761
    (by decide) (by decide) down3Chunk189 down3Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk192 : scan (hit3) (downCost.drop 5) 1 57291900 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk193 : scan (hit3) (downCost.drop 4) 2 69461096 11409761 = false := by
  change scan (hit3) (12169196 :: downCost.drop 5) 2 69461096 11409761 = false
  exact scan_reassemble (hit3) 12169196 (downCost.drop 5) 2 69461096 11409761
    (by decide) (by decide) down3Chunk191 down3Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk194 : scan (hit3) (downCost.drop 3) 3 80870857 0 = false := by
  change scan (hit3) (11409761 :: downCost.drop 4) 3 80870857 0 = false
  exact scan_reassemble (hit3) 11409761 (downCost.drop 4) 3 80870857 0
    (by decide) (by decide) down3Chunk170 down3Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk195 : scan (hit3) (downCost.drop 15) 2 69856182 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk196 : scan (hit3) (downCost.drop 15) 1 50324229 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk197 : scan (hit3) (downCost.drop 14) 2 69856182 11014675 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 69856182 11014675 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 69856182 11014675
    (by decide) (by decide) down3Chunk195 down3Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk198 : scan (hit3) (downCost.drop 14) 1 50623748 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk199 : scan (hit3) (downCost.drop 13) 2 69856182 11014675 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 69856182 11014675 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 69856182 11014675
    (by decide) (by decide) down3Chunk197 down3Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk200 : scan (hit3) (downCost.drop 13) 1 51115201 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk201 : scan (hit3) (downCost.drop 12) 2 69856182 11014675 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 69856182 11014675 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 69856182 11014675
    (by decide) (by decide) down3Chunk199 down3Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk202 : scan (hit3) (downCost.drop 12) 1 51660537 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk203 : scan (hit3) (downCost.drop 11) 2 69856182 11014675 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 69856182 11014675 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 69856182 11014675
    (by decide) (by decide) down3Chunk201 down3Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk204 : scan (hit3) (downCost.drop 11) 1 51854943 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk205 : scan (hit3) (downCost.drop 10) 2 69856182 11014675 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 2 69856182 11014675 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 2 69856182 11014675
    (by decide) (by decide) down3Chunk203 down3Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk206 : scan (hit3) (downCost.drop 10) 1 52928194 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk207 : scan (hit3) (downCost.drop 9) 2 69856182 11014675 = false := by
  change scan (hit3) (16927988 :: downCost.drop 10) 2 69856182 11014675 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 10) 2 69856182 11014675
    (by decide) (by decide) down3Chunk205 down3Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk208 : scan (hit3) (downCost.drop 9) 1 53164130 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk209 : scan (hit3) (downCost.drop 8) 2 69856182 11014675 = false := by
  change scan (hit3) (16692052 :: downCost.drop 9) 2 69856182 11014675 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 9) 2 69856182 11014675
    (by decide) (by decide) down3Chunk207 down3Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk210 : scan (hit3) (downCost.drop 8) 1 53658507 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk211 : scan (hit3) (downCost.drop 7) 2 69856182 11014675 = false := by
  change scan (hit3) (16197675 :: downCost.drop 8) 2 69856182 11014675 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 8) 2 69856182 11014675
    (by decide) (by decide) down3Chunk209 down3Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk212 : scan (hit3) (downCost.drop 7) 1 53917260 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk213 : scan (hit3) (downCost.drop 6) 2 69856182 11014675 = false := by
  change scan (hit3) (15938922 :: downCost.drop 7) 2 69856182 11014675 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 7) 2 69856182 11014675
    (by decide) (by decide) down3Chunk211 down3Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk214 : scan (hit3) (downCost.drop 6) 1 55641761 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk215 : scan (hit3) (downCost.drop 5) 2 69856182 11014675 = false := by
  change scan (hit3) (14214421 :: downCost.drop 6) 2 69856182 11014675 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 6) 2 69856182 11014675
    (by decide) (by decide) down3Chunk213 down3Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk216 : scan (hit3) (downCost.drop 5) 1 57686986 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk217 : scan (hit3) (downCost.drop 4) 2 69856182 11014675 = false := by
  change scan (hit3) (12169196 :: downCost.drop 5) 2 69856182 11014675 = false
  exact scan_reassemble (hit3) 12169196 (downCost.drop 5) 2 69856182 11014675
    (by decide) (by decide) down3Chunk215 down3Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk218 : scan (hit3) (downCost.drop 4) 1 58446421 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk219 : scan (hit3) (downCost.drop 3) 2 69856182 11014675 = false := by
  change scan (hit3) (11409761 :: downCost.drop 4) 2 69856182 11014675 = false
  exact scan_reassemble (hit3) 11409761 (downCost.drop 4) 2 69856182 11014675
    (by decide) (by decide) down3Chunk217 down3Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk220 : scan (hit3) (downCost.drop 2) 3 80870857 0 = false := by
  change scan (hit3) (11014675 :: downCost.drop 3) 3 80870857 0 = false
  exact scan_reassemble (hit3) 11014675 (downCost.drop 3) 3 80870857 0
    (by decide) (by decide) down3Chunk194 down3Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk221 : scan (hit3) (downCost.drop 15) 2 70678003 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk222 : scan (hit3) (downCost.drop 15) 1 51146050 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk223 : scan (hit3) (downCost.drop 14) 2 70678003 10192854 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 70678003 10192854 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 70678003 10192854
    (by decide) (by decide) down3Chunk221 down3Chunk222

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk224 : scan (hit3) (downCost.drop 14) 1 51445569 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk225 : scan (hit3) (downCost.drop 13) 2 70678003 10192854 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 70678003 10192854 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 70678003 10192854
    (by decide) (by decide) down3Chunk223 down3Chunk224

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk226 : scan (hit3) (downCost.drop 13) 1 51937022 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk227 : scan (hit3) (downCost.drop 12) 2 70678003 10192854 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 70678003 10192854 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 70678003 10192854
    (by decide) (by decide) down3Chunk225 down3Chunk226

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk228 : scan (hit3) (downCost.drop 12) 1 52482358 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk229 : scan (hit3) (downCost.drop 11) 2 70678003 10192854 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 70678003 10192854 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 70678003 10192854
    (by decide) (by decide) down3Chunk227 down3Chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk230 : scan (hit3) (downCost.drop 11) 1 52676764 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk231 : scan (hit3) (downCost.drop 10) 2 70678003 10192854 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 2 70678003 10192854 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 2 70678003 10192854
    (by decide) (by decide) down3Chunk229 down3Chunk230

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk232 : scan (hit3) (downCost.drop 10) 1 53750015 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk233 : scan (hit3) (downCost.drop 9) 2 70678003 10192854 = false := by
  change scan (hit3) (16927988 :: downCost.drop 10) 2 70678003 10192854 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 10) 2 70678003 10192854
    (by decide) (by decide) down3Chunk231 down3Chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk234 : scan (hit3) (downCost.drop 9) 1 53985951 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk235 : scan (hit3) (downCost.drop 8) 2 70678003 10192854 = false := by
  change scan (hit3) (16692052 :: downCost.drop 9) 2 70678003 10192854 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 9) 2 70678003 10192854
    (by decide) (by decide) down3Chunk233 down3Chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk236 : scan (hit3) (downCost.drop 8) 1 54480328 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk237 : scan (hit3) (downCost.drop 7) 2 70678003 10192854 = false := by
  change scan (hit3) (16197675 :: downCost.drop 8) 2 70678003 10192854 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 8) 2 70678003 10192854
    (by decide) (by decide) down3Chunk235 down3Chunk236

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk238 : scan (hit3) (downCost.drop 7) 1 54739081 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk239 : scan (hit3) (downCost.drop 6) 2 70678003 10192854 = false := by
  change scan (hit3) (15938922 :: downCost.drop 7) 2 70678003 10192854 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 7) 2 70678003 10192854
    (by decide) (by decide) down3Chunk237 down3Chunk238

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk240 : scan (hit3) (downCost.drop 6) 1 56463582 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk241 : scan (hit3) (downCost.drop 5) 2 70678003 10192854 = false := by
  change scan (hit3) (14214421 :: downCost.drop 6) 2 70678003 10192854 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 6) 2 70678003 10192854
    (by decide) (by decide) down3Chunk239 down3Chunk240

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk242 : scan (hit3) (downCost.drop 5) 1 58508807 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk243 : scan (hit3) (downCost.drop 4) 2 70678003 10192854 = false := by
  change scan (hit3) (12169196 :: downCost.drop 5) 2 70678003 10192854 = false
  exact scan_reassemble (hit3) 12169196 (downCost.drop 5) 2 70678003 10192854
    (by decide) (by decide) down3Chunk241 down3Chunk242

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk244 : scan (hit3) (downCost.drop 4) 1 59268242 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk245 : scan (hit3) (downCost.drop 3) 2 70678003 10192854 = false := by
  change scan (hit3) (11409761 :: downCost.drop 4) 2 70678003 10192854 = false
  exact scan_reassemble (hit3) 11409761 (downCost.drop 4) 2 70678003 10192854
    (by decide) (by decide) down3Chunk243 down3Chunk244

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk246 : scan (hit3) (downCost.drop 3) 1 59663328 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk247 : scan (hit3) (downCost.drop 2) 2 70678003 10192854 = false := by
  change scan (hit3) (11014675 :: downCost.drop 3) 2 70678003 10192854 = false
  exact scan_reassemble (hit3) 11014675 (downCost.drop 3) 2 70678003 10192854
    (by decide) (by decide) down3Chunk245 down3Chunk246

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk248 : scan (hit3) (downCost.drop 1) 3 80870857 0 = false := by
  change scan (hit3) (10192854 :: downCost.drop 2) 3 80870857 0 = false
  exact scan_reassemble (hit3) 10192854 (downCost.drop 2) 3 80870857 0
    (by decide) (by decide) down3Chunk220 down3Chunk247

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk249 : scan (hit3) (downCost.drop 15) 2 71992641 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk250 : scan (hit3) (downCost.drop 15) 1 52460688 28410169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk251 : scan (hit3) (downCost.drop 14) 2 71992641 8878216 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 71992641 8878216 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 71992641 8878216
    (by decide) (by decide) down3Chunk249 down3Chunk250

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk252 : scan (hit3) (downCost.drop 14) 1 52760207 28110650 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk253 : scan (hit3) (downCost.drop 13) 2 71992641 8878216 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 71992641 8878216 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 71992641 8878216
    (by decide) (by decide) down3Chunk251 down3Chunk252

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk254 : scan (hit3) (downCost.drop 13) 1 53251660 27619197 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk255 : scan (hit3) (downCost.drop 12) 2 71992641 8878216 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 71992641 8878216 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 71992641 8878216
    (by decide) (by decide) down3Chunk253 down3Chunk254

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk256 : scan (hit3) (downCost.drop 12) 1 53796996 27073861 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk257 : scan (hit3) (downCost.drop 11) 2 71992641 8878216 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 71992641 8878216 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 71992641 8878216
    (by decide) (by decide) down3Chunk255 down3Chunk256

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk258 : scan (hit3) (downCost.drop 11) 1 53991402 26879455 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk259 : scan (hit3) (downCost.drop 10) 2 71992641 8878216 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 2 71992641 8878216 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 2 71992641 8878216
    (by decide) (by decide) down3Chunk257 down3Chunk258

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk260 : scan (hit3) (downCost.drop 10) 1 55064653 25806204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk261 : scan (hit3) (downCost.drop 9) 2 71992641 8878216 = false := by
  change scan (hit3) (16927988 :: downCost.drop 10) 2 71992641 8878216 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 10) 2 71992641 8878216
    (by decide) (by decide) down3Chunk259 down3Chunk260

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk262 : scan (hit3) (downCost.drop 9) 1 55300589 25570268 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk263 : scan (hit3) (downCost.drop 8) 2 71992641 8878216 = false := by
  change scan (hit3) (16692052 :: downCost.drop 9) 2 71992641 8878216 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 9) 2 71992641 8878216
    (by decide) (by decide) down3Chunk261 down3Chunk262

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk264 : scan (hit3) (downCost.drop 8) 1 55794966 25075891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk265 : scan (hit3) (downCost.drop 7) 2 71992641 8878216 = false := by
  change scan (hit3) (16197675 :: downCost.drop 8) 2 71992641 8878216 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 8) 2 71992641 8878216
    (by decide) (by decide) down3Chunk263 down3Chunk264

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk266 : scan (hit3) (downCost.drop 7) 1 56053719 24817138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk267 : scan (hit3) (downCost.drop 6) 2 71992641 8878216 = false := by
  change scan (hit3) (15938922 :: downCost.drop 7) 2 71992641 8878216 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 7) 2 71992641 8878216
    (by decide) (by decide) down3Chunk265 down3Chunk266

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk268 : scan (hit3) (downCost.drop 6) 1 57778220 23092637 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk269 : scan (hit3) (downCost.drop 5) 2 71992641 8878216 = false := by
  change scan (hit3) (14214421 :: downCost.drop 6) 2 71992641 8878216 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 6) 2 71992641 8878216
    (by decide) (by decide) down3Chunk267 down3Chunk268

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk270 : scan (hit3) (downCost.drop 5) 1 59823445 21047412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk271 : scan (hit3) (downCost.drop 4) 2 71992641 8878216 = false := by
  change scan (hit3) (12169196 :: downCost.drop 5) 2 71992641 8878216 = false
  exact scan_reassemble (hit3) 12169196 (downCost.drop 5) 2 71992641 8878216
    (by decide) (by decide) down3Chunk269 down3Chunk270

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk272 : scan (hit3) (downCost.drop 4) 1 60582880 20287977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk273 : scan (hit3) (downCost.drop 3) 2 71992641 8878216 = false := by
  change scan (hit3) (11409761 :: downCost.drop 4) 2 71992641 8878216 = false
  exact scan_reassemble (hit3) 11409761 (downCost.drop 4) 2 71992641 8878216
    (by decide) (by decide) down3Chunk271 down3Chunk272

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk274 : scan (hit3) (downCost.drop 3) 1 60977966 19892891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk275 : scan (hit3) (downCost.drop 2) 2 71992641 8878216 = false := by
  change scan (hit3) (11014675 :: downCost.drop 3) 2 71992641 8878216 = false
  exact scan_reassemble (hit3) 11014675 (downCost.drop 3) 2 71992641 8878216
    (by decide) (by decide) down3Chunk273 down3Chunk274

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk276 : scan (hit3) (downCost.drop 2) 1 61799787 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk277 : scan (hit3) (downCost.drop 1) 2 71992641 8878216 = false := by
  change scan (hit3) (10192854 :: downCost.drop 2) 2 71992641 8878216 = false
  exact scan_reassemble (hit3) 10192854 (downCost.drop 2) 2 71992641 8878216
    (by decide) (by decide) down3Chunk275 down3Chunk276

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3 : scan (hit3) (downCost.drop 0) 3 80870857 0 = false := by
  change scan (hit3) (8878216 :: downCost.drop 1) 3 80870857 0 = false
  exact scan_reassemble (hit3) 8878216 (downCost.drop 1) 3 80870857 0
    (by decide) (by decide) down3Chunk248 down3Chunk277

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=3) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239061468 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239061468 90686213 3 3 30085745 9815356 downCost upCost queries hit3 downOrder upOrder qBound
  · exact floor ([8878216,10192854,11014675] : List ℕ).toFinset downCost.toFinset 3 11014675 30085745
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=3 := by omega
  exact row3 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H4 := SparseExchangePoints.answer
