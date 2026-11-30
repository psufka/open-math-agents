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



private def downCost : List ℕ := [10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 248595793+98425690 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 39999968 then (if q < 35723895 then (if q < 34087435 then (if q < 33264489 then (if q < 33010304 then (if q < 32809616 then (if q < 32744516 then (q == 32639518) else (if q < 32763357 then (q == 32744516) else (q == 32763357))) else (if q < 32921259 then (if q < 32812226 then (q == 32809616) else (q == 32812226)) else (if q < 32923869 then (q == 32921259) else (q == 32923869)))) else (if q < 33075690 then (if q < 33059424 then (q == 33010304) else (if q < 33075047 then (q == 33059424) else (q == 33075047))) else (if q < 33177500 then (if q < 33155787 then (q == 33075690) else (q == 33155787)) else (if q < 33263590 then (q == 33177500) else (q == 33263590))))) else (if q < 33646196 then (if q < 33529342 then (if q < 33492051 then (q == 33264489) else (if q < 33510641 then (q == 33492051) else (q == 33510641))) else (if q < 33587930 then (if q < 33559761 then (q == 33529342) else (q == 33559761)) else (if q < 33638659 then (q == 33587930) else (q == 33638659)))) else (if q < 33822582 then (if q < 33757839 then (q == 33646196) else (if q < 33822004 then (q == 33757839) else (q == 33822004))) else (if q < 33927002 then (if q < 33825192 then (q == 33822582) else (q == 33825192)) else (if q < 34078823 then (q == 33927002) else (q == 34078823)))))) else (if q < 34834970 then (if q < 34446076 then (if q < 34258176 then (if q < 34168175 then (q == 34087435) else (if q < 34257533 then (q == 34168175) else (q == 34257533))) else (if q < 34276877 then (if q < 34275978 then (q == 34258176) else (q == 34275978)) else (if q < 34278880 then (q == 34276877) else (q == 34278880)))) else (if q < 34658584 then (if q < 34507341 then (q == 34446076) else (if q < 34606509 then (q == 34507341) else (q == 34606509))) else (if q < 34711507 then (if q < 34674537 then (q == 34658584) else (q == 34674537)) else (if q < 34730348 then (q == 34711507) else (q == 34730348))))) else (if q < 35269921 then (if q < 35026415 then (if q < 35005068 then (q == 34834970) else (if q < 35007678 then (q == 35005068) else (q == 35007678))) else (if q < 35094113 then (if q < 35091211 then (q == 35026415) else (q == 35091211)) else (if q < 35261309 then (q == 35094113) else (q == 35261309)))) else (if q < 35291268 then (if q < 35288441 then (q == 35269921) else (if q < 35288658 then (q == 35288441) else (q == 35288658))) else (if q < 35459042 then (if q < 35458464 then (q == 35291268) else (q == 35458464)) else (if q < 35721285 then (q == 35459042) else (q == 35721285))))))) else (if q < 37486720 then (if q < 36625575 then (if q < 36106501 then (if q < 35893993 then (if q < 35788995 then (q == 35723895) else (if q < 35841648 then (q == 35788995) else (q == 35841648))) else (if q < 36038803 then (if q < 36017456 then (q == 35893993) else (q == 36017456)) else (if q < 36054426 then (q == 36038803) else (q == 36054426)))) else (if q < 36359787 then (if q < 36135166 then (q == 36106501) else (if q < 36273697 then (q == 36135166) else (q == 36273697))) else (if q < 36471430 then (if q < 36470927 then (q == 36359787) else (q == 36470927)) else (if q < 36474332 then (q == 36471430) else (q == 36474332))))) else (if q < 36906381 then (if q < 36736575 then (if q < 36641528 then (q == 36625575) else (if q < 36693259 then (q == 36641528) else (q == 36693259))) else (if q < 36854036 then (if q < 36801961 then (q == 36736575) else (q == 36801961)) else (if q < 36903771 then (q == 36854036) else (q == 36903771)))) else (if q < 37236912 then (if q < 37041936 then (q == 36906381) else (if q < 37058202 then (q == 37041936) else (q == 37058202))) else (if q < 37375077 then (if q < 37372467 then (q == 37236912) else (q == 37372467)) else (if q < 37484110 then (q == 37375077) else (q == 37484110)))))) else (if q < 38555239 then (if q < 37984447 then (if q < 37740351 then (if q < 37542273 then (q == 37486720) else (if q < 37653916 then (q == 37542273) else (q == 37653916))) else (if q < 37807704 then (if q < 37805094 then (q == 37740351) else (q == 37805094)) else (if q < 37875745 then (q == 37807704) else (q == 37875745)))) else (if q < 38150781 then (if q < 38073492 then (q == 37984447) else (if q < 38122612 then (q == 38073492) else (q == 38122612))) else (if q < 38384855 then (if q < 38240688 then (q == 38150781) else (q == 38240688)) else (if q < 38489853 then (q == 38384855) else (q == 38489853))))) else (if q < 39237388 then (if q < 38821027 then (if q < 38817482 then (q == 38555239) else (if q < 38820384 then (q == 38817482) else (q == 38820384))) else (if q < 38990190 then (if q < 38987580 then (q == 38821027) else (q == 38987580)) else (if q < 39008927 then (q == 38990190) else (q == 39008927)))) else (if q < 39570529 then (if q < 39567020 then (q == 39237388) else (if q < 39567919 then (q == 39567020) else (q == 39567919))) else (if q < 39824160 then (if q < 39737725 then (q == 39570529) else (q == 39737725)) else (if q < 39832772 then (q == 39824160) else (q == 39832772)))))))) else (if q < 46760274 then (if q < 42944958 then (if q < 41761894 then (if q < 40784473 then (if q < 40456844 then (if q < 40021315 then (q == 39999968) else (if q < 40351846 then (q == 40021315) else (q == 40351846))) else (if q < 40580307 then (if q < 40579408 then (q == 40456844) else (q == 40579408)) else (if q < 40749506 then (q == 40580307) else (q == 40749506)))) else (if q < 41033778 then (if q < 40836548 then (q == 40784473) else (if q < 41014937 then (q == 40836548) else (q == 41014937))) else (if q < 41466622 then (if q < 41204379 then (q == 41033778) else (q == 41204379)) else (if q < 41469232 then (q == 41466622) else (q == 41469232))))) else (if q < 42216767 then (if q < 41966959 then (if q < 41762472 then (q == 41761894) else (if q < 41799763 then (q == 41762472) else (q == 41799763))) else (if q < 42105124 then (if q < 42027325 then (q == 41966959) else (q == 42027325)) else (if q < 42197423 then (q == 42105124) else (q == 42197423)))) else (if q < 42547298 then (if q < 42438596 then (q == 42216767) else (if q < 42546399 then (q == 42438596) else (q == 42546399))) else (if q < 42774860 then (if q < 42663217 then (q == 42547298) else (q == 42663217)) else (if q < 42803539 then (q == 42774860) else (q == 42803539)))))) else (if q < 44741851 then (if q < 43957346 then (if q < 43550431 then (if q < 43209811 then (q == 42944958) else (if q < 43361632 then (q == 43209811) else (q == 43361632))) else (if q < 43728885 then (if q < 43553041 then (q == 43550431) else (q == 43553041)) else (if q < 43845703 then (q == 43728885) else (q == 43845703)))) else (if q < 44300576 then (if q < 43994316 then (q == 43957346) else (if q < 44111134 then (q == 43994316) else (q == 44111134))) else (if q < 44562819 then (if q < 44544118 then (q == 44300576) else (q == 44544118)) else (if q < 44630208 then (q == 44562819) else (q == 44630208))))) else (if q < 45812694 then (if q < 45293620 then (if q < 44858669 then (q == 44741851) else (if q < 45176802 then (q == 44858669) else (q == 45176802))) else (if q < 45642596 then (if q < 45312357 then (q == 45293620) else (q == 45312357)) else (if q < 45744984 then (q == 45642596) else (q == 45744984)))) else (if q < 46078125 then (if q < 45924337 then (q == 45812694) else (if q < 46041155 then (q == 45924337) else (q == 46041155))) else (if q < 46529810 then (if q < 46324745 then (q == 46078125) else (q == 46324745)) else (if q < 46757372 then (q == 46529810) else (q == 46757372))))))) else (if q < 50808172 then (if q < 48291736 then (if q < 47507809 then (if q < 46927470 then (if q < 46825082 then (q == 46760274) else (if q < 46825660 then (q == 46825082) else (q == 46825660))) else (if q < 47090513 then (if q < 47087903 then (q == 46927470) else (q == 47087903)) else (if q < 47260611 then (q == 47090513) else (q == 47260611)))) else (if q < 47939858 then (if q < 47772662 then (q == 47507809) else (if q < 47838048 then (q == 47772662) else (q == 47838048))) else (if q < 48270389 then (if q < 48008146 then (q == 47939858) else (q == 48008146)) else (if q < 48272999 then (q == 48270389) else (q == 48272999))))) else (if q < 49739653 then (if q < 48724363 then (if q < 48408554 then (q == 48291736) else (if q < 48520197 then (q == 48408554) else (q == 48520197))) else (if q < 49020534 then (if q < 48841181 then (q == 48724363) else (q == 48841181)) else (if q < 49106969 then (q == 49020534) else (q == 49106969)))) else (if q < 50023667 then (if q < 49856471 then (q == 49739653) else (if q < 49906849 then (q == 49856471) else (q == 49906849))) else (if q < 50487188 then (if q < 50375545 then (q == 50023667) else (q == 50375545)) else (if q < 50604006 then (q == 50487188) else (q == 50604006)))))) else (if q < 55027793 then (if q < 52570997 then (if q < 51820560 then (if q < 51387933 then (q == 50808172) else (if q < 51490321 then (q == 51387933) else (q == 51490321))) else (if q < 51990658 then (if q < 51823462 then (q == 51820560) else (q == 51823462)) else (if q < 52502709 then (q == 51990658) else (q == 52502709)))) else (if q < 53003046 then (if q < 52833240 then (q == 52570997) else (if q < 52835850 then (q == 52833240) else (q == 52835850))) else (if q < 54469700 then (if q < 53583385 then (q == 53003046) else (q == 53583385)) else (if q < 54586518 then (q == 54469700) else (q == 54586518))))) else (if q < 59306476 then (if q < 57111602 then (if q < 56210279 then (q == 55027793) else (if q < 56553509 then (q == 56210279) else (q == 56553509))) else (if q < 58123990 then (if q < 57565897 then (q == 57111602) else (q == 57565897)) else (if q < 58294088 then (q == 58123990) else (q == 58294088)))) else (if q < 61273467 then (if q < 60090981 then (q == 59306476) else (if q < 60773130 then (q == 60090981) else (q == 60773130))) else (if q < 63869327 then (if q < 62856939 then (q == 61273467) else (q == 62856939)) else (if q < 65836318 then (q == 63869327) else (q == 65836318)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 248595793 32617290 hit5) (upCost.drop 0) 5 65808400 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 18) 3 65836318 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 18) 2 44918487 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 17) 3 65836318 0 = false := by
  change scan (hit5) (20917831 :: downCost.drop 18) 3 65836318 0 = false
  exact scan_reassemble (hit5) 20917831 (downCost.drop 18) 3 65836318 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 17) 2 45416751 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 16) 3 65836318 0 = false := by
  change scan (hit5) (20419567 :: downCost.drop 17) 3 65836318 0 = false
  exact scan_reassemble (hit5) 20419567 (downCost.drop 17) 3 65836318 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 16) 2 45529256 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 15) 3 65836318 0 = false := by
  change scan (hit5) (20307062 :: downCost.drop 16) 3 65836318 0 = false
  exact scan_reassemble (hit5) 20307062 (downCost.drop 16) 3 65836318 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 15) 2 45894621 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 14) 3 65836318 0 = false := by
  change scan (hit5) (19941697 :: downCost.drop 15) 3 65836318 0 = false
  exact scan_reassemble (hit5) 19941697 (downCost.drop 15) 3 65836318 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 14) 2 46304365 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 13) 3 65836318 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 3 65836318 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 3 65836318 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 14) 2 46603884 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 14) 1 27071931 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 13) 2 46603884 19232434 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 46603884 19232434 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 46603884 19232434
    (by decide) (by decide) down5Chunk11 down5Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 12) 3 65836318 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 3 65836318 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 3 65836318 0
    (by decide) (by decide) down5Chunk10 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 14) 2 47095337 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 14) 1 27563384 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 13) 2 47095337 18740981 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 47095337 18740981 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 47095337 18740981
    (by decide) (by decide) down5Chunk15 down5Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 13) 1 27862903 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 12) 2 47095337 18740981 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 47095337 18740981 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 47095337 18740981
    (by decide) (by decide) down5Chunk17 down5Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 11) 3 65836318 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 3 65836318 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 3 65836318 0
    (by decide) (by decide) down5Chunk14 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 14) 2 47640673 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 14) 1 28108720 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 13) 2 47640673 18195645 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 47640673 18195645 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 47640673 18195645
    (by decide) (by decide) down5Chunk21 down5Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 13) 1 28408239 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 12) 2 47640673 18195645 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 47640673 18195645 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 47640673 18195645
    (by decide) (by decide) down5Chunk23 down5Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 12) 1 28899692 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 11) 2 47640673 18195645 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 47640673 18195645 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 47640673 18195645
    (by decide) (by decide) down5Chunk25 down5Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 10) 3 65836318 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 3 65836318 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 3 65836318 0
    (by decide) (by decide) down5Chunk20 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 14) 2 47835079 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 14) 1 28303126 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 13) 2 47835079 18001239 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 47835079 18001239 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 47835079 18001239
    (by decide) (by decide) down5Chunk29 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 13) 1 28602645 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 12) 2 47835079 18001239 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 47835079 18001239 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 47835079 18001239
    (by decide) (by decide) down5Chunk31 down5Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 12) 1 29094098 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 11) 2 47835079 18001239 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 47835079 18001239 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 47835079 18001239
    (by decide) (by decide) down5Chunk33 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 11) 1 29639434 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 10) 2 47835079 18001239 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 47835079 18001239 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 47835079 18001239
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 9) 3 65836318 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 3 65836318 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 3 65836318 0
    (by decide) (by decide) down5Chunk28 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 14) 2 48908330 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 14) 1 29376377 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 13) 2 48908330 16927988 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 48908330 16927988 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 48908330 16927988
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 13) 1 29675896 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 12) 2 48908330 16927988 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 48908330 16927988 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 48908330 16927988
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 12) 1 30167349 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 11) 2 48908330 16927988 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 48908330 16927988 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 48908330 16927988
    (by decide) (by decide) down5Chunk43 down5Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 11) 1 30712685 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 10) 2 48908330 16927988 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 48908330 16927988 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 48908330 16927988
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 10) 1 30907091 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 9) 2 48908330 16927988 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 48908330 16927988 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 48908330 16927988
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 8) 3 65836318 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 3 65836318 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 3 65836318 0
    (by decide) (by decide) down5Chunk38 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 14) 2 49144266 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 14) 1 29612313 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 13) 2 49144266 16692052 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 49144266 16692052 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 49144266 16692052
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 13) 1 29911832 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 12) 2 49144266 16692052 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 49144266 16692052 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 49144266 16692052
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 12) 1 30403285 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 11) 2 49144266 16692052 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 49144266 16692052 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 49144266 16692052
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 11) 1 30948621 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 10) 2 49144266 16692052 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 49144266 16692052 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 49144266 16692052
    (by decide) (by decide) down5Chunk57 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 10) 1 31143027 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 9) 2 49144266 16692052 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 49144266 16692052 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 49144266 16692052
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 9) 1 32216278 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 8) 2 49144266 16692052 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 49144266 16692052 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 49144266 16692052
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 7) 3 65836318 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 3 65836318 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 3 65836318 0
    (by decide) (by decide) down5Chunk50 down5Chunk63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 14) 2 49638643 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 14) 1 30106690 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 13) 2 49638643 16197675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 49638643 16197675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 49638643 16197675
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 13) 1 30406209 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 12) 2 49638643 16197675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 49638643 16197675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 49638643 16197675
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 12) 1 30897662 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 11) 2 49638643 16197675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 49638643 16197675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 49638643 16197675
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 11) 1 31442998 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 10) 2 49638643 16197675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 49638643 16197675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 49638643 16197675
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 10) 1 31637404 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 9) 2 49638643 16197675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 49638643 16197675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 49638643 16197675
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 9) 1 32710655 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 8) 2 49638643 16197675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 49638643 16197675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 49638643 16197675
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 8) 1 32946591 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 7) 2 49638643 16197675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 49638643 16197675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 49638643 16197675
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 6) 3 65836318 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 3 65836318 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 3 65836318 0
    (by decide) (by decide) down5Chunk64 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 14) 2 49897396 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 14) 1 30365443 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 13) 2 49897396 15938922 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 49897396 15938922 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 49897396 15938922
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 13) 1 30664962 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 12) 2 49897396 15938922 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 49897396 15938922 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 49897396 15938922
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 12) 1 31156415 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 11) 2 49897396 15938922 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 49897396 15938922 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 49897396 15938922
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 11) 1 31701751 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 10) 2 49897396 15938922 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 49897396 15938922 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 49897396 15938922
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 10) 1 31896157 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 9) 2 49897396 15938922 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 49897396 15938922 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 49897396 15938922
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 9) 1 32969408 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 8) 2 49897396 15938922 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 49897396 15938922 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 49897396 15938922
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 8) 1 33205344 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 7) 2 49897396 15938922 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 49897396 15938922 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 49897396 15938922
    (by decide) (by decide) down5Chunk93 down5Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 7) 1 33699721 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 6) 2 49897396 15938922 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 49897396 15938922 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 49897396 15938922
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 5) 3 65836318 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 3 65836318 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 3 65836318 0
    (by decide) (by decide) down5Chunk80 down5Chunk97

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 14) 2 51621897 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 14) 1 32089944 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 13) 2 51621897 14214421 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 51621897 14214421 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 51621897 14214421
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 13) 1 32389463 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 12) 2 51621897 14214421 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 51621897 14214421 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 51621897 14214421
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 12) 1 32880916 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 11) 2 51621897 14214421 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 51621897 14214421 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 51621897 14214421
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 11) 1 33426252 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 10) 2 51621897 14214421 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 51621897 14214421 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 51621897 14214421
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 10) 1 33620658 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 9) 2 51621897 14214421 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 51621897 14214421 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 51621897 14214421
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 9) 1 34693909 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 8) 2 51621897 14214421 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 51621897 14214421 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 51621897 14214421
    (by decide) (by decide) down5Chunk109 down5Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 8) 1 34929845 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 7) 2 51621897 14214421 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 51621897 14214421 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 51621897 14214421
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 7) 1 35424222 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 6) 2 51621897 14214421 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 51621897 14214421 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 51621897 14214421
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 6) 1 35682975 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 5) 2 51621897 14214421 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 51621897 14214421 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 51621897 14214421
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 4) 3 65836318 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 3 65836318 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 3 65836318 0
    (by decide) (by decide) down5Chunk98 down5Chunk117

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 14) 2 53667122 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 14) 1 34135169 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 13) 2 53667122 12169196 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 53667122 12169196 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 53667122 12169196
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 13) 1 34434688 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 12) 2 53667122 12169196 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 53667122 12169196 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 53667122 12169196
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 12) 1 34926141 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 11) 2 53667122 12169196 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 53667122 12169196 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 53667122 12169196
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 11) 1 35471477 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 10) 2 53667122 12169196 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 53667122 12169196 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 53667122 12169196
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 10) 1 35665883 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 9) 2 53667122 12169196 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 53667122 12169196 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 53667122 12169196
    (by decide) (by decide) down5Chunk127 down5Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 9) 1 36739134 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 8) 2 53667122 12169196 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 53667122 12169196 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 53667122 12169196
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 8) 1 36975070 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 7) 2 53667122 12169196 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 53667122 12169196 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 53667122 12169196
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 7) 1 37469447 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 6) 2 53667122 12169196 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 53667122 12169196 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 53667122 12169196
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 6) 1 37728200 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 5) 2 53667122 12169196 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 53667122 12169196 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 53667122 12169196
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 5) 1 39452701 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 4) 2 53667122 12169196 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 53667122 12169196 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 53667122 12169196
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 3) 3 65836318 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 3 65836318 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 3 65836318 0
    (by decide) (by decide) down5Chunk118 down5Chunk139

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 14) 2 54426557 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 14) 1 34894604 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 13) 2 54426557 11409761 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 54426557 11409761 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 54426557 11409761
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 13) 1 35194123 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 12) 2 54426557 11409761 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 54426557 11409761 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 54426557 11409761
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 12) 1 35685576 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 11) 2 54426557 11409761 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 54426557 11409761 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 54426557 11409761
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 11) 1 36230912 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 10) 2 54426557 11409761 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 54426557 11409761 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 54426557 11409761
    (by decide) (by decide) down5Chunk147 down5Chunk148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 10) 1 36425318 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 9) 2 54426557 11409761 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 54426557 11409761 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 54426557 11409761
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 9) 1 37498569 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 8) 2 54426557 11409761 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 54426557 11409761 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 54426557 11409761
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 8) 1 37734505 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 7) 2 54426557 11409761 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 54426557 11409761 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 54426557 11409761
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 7) 1 38228882 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 6) 2 54426557 11409761 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 54426557 11409761 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 54426557 11409761
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 6) 1 38487635 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 5) 2 54426557 11409761 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 54426557 11409761 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 54426557 11409761
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 5) 1 40212136 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 4) 2 54426557 11409761 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 54426557 11409761 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 54426557 11409761
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 4) 1 42257361 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 3) 2 54426557 11409761 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 2 54426557 11409761 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 2 54426557 11409761
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 2) 3 65836318 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 3 65836318 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 3 65836318 0
    (by decide) (by decide) down5Chunk140 down5Chunk163

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 14) 2 54821643 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 14) 1 35289690 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 13) 2 54821643 11014675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 54821643 11014675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 54821643 11014675
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 13) 1 35589209 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 12) 2 54821643 11014675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 54821643 11014675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 54821643 11014675
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 12) 1 36080662 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 11) 2 54821643 11014675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 54821643 11014675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 54821643 11014675
    (by decide) (by decide) down5Chunk169 down5Chunk170

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 11) 1 36625998 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 10) 2 54821643 11014675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 54821643 11014675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 54821643 11014675
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 10) 1 36820404 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 9) 2 54821643 11014675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 54821643 11014675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 54821643 11014675
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 9) 1 37893655 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 8) 2 54821643 11014675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 54821643 11014675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 54821643 11014675
    (by decide) (by decide) down5Chunk175 down5Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 8) 1 38129591 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 7) 2 54821643 11014675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 54821643 11014675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 54821643 11014675
    (by decide) (by decide) down5Chunk177 down5Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 7) 1 38623968 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 6) 2 54821643 11014675 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 54821643 11014675 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 54821643 11014675
    (by decide) (by decide) down5Chunk179 down5Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan (hit5) (downCost.drop 6) 1 38882721 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan (hit5) (downCost.drop 5) 2 54821643 11014675 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 54821643 11014675 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 54821643 11014675
    (by decide) (by decide) down5Chunk181 down5Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan (hit5) (downCost.drop 5) 1 40607222 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan (hit5) (downCost.drop 4) 2 54821643 11014675 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 54821643 11014675 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 54821643 11014675
    (by decide) (by decide) down5Chunk183 down5Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan (hit5) (downCost.drop 4) 1 42652447 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan (hit5) (downCost.drop 3) 2 54821643 11014675 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 2 54821643 11014675 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 2 54821643 11014675
    (by decide) (by decide) down5Chunk185 down5Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk188 : scan (hit5) (downCost.drop 3) 1 43411882 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk189 : scan (hit5) (downCost.drop 2) 2 54821643 11014675 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 2 54821643 11014675 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 2 54821643 11014675
    (by decide) (by decide) down5Chunk187 down5Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk190 : scan (hit5) (downCost.drop 1) 3 65836318 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 2) 3 65836318 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 2) 3 65836318 0
    (by decide) (by decide) down5Chunk164 down5Chunk189

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk191 : scan (hit5) (downCost.drop 14) 2 55643464 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk192 : scan (hit5) (downCost.drop 14) 1 36111511 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk193 : scan (hit5) (downCost.drop 13) 2 55643464 10192854 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 55643464 10192854 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 55643464 10192854
    (by decide) (by decide) down5Chunk191 down5Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk194 : scan (hit5) (downCost.drop 13) 1 36411030 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk195 : scan (hit5) (downCost.drop 12) 2 55643464 10192854 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 55643464 10192854 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 55643464 10192854
    (by decide) (by decide) down5Chunk193 down5Chunk194

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk196 : scan (hit5) (downCost.drop 12) 1 36902483 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk197 : scan (hit5) (downCost.drop 11) 2 55643464 10192854 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 55643464 10192854 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 55643464 10192854
    (by decide) (by decide) down5Chunk195 down5Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk198 : scan (hit5) (downCost.drop 11) 1 37447819 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk199 : scan (hit5) (downCost.drop 10) 2 55643464 10192854 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 55643464 10192854 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 55643464 10192854
    (by decide) (by decide) down5Chunk197 down5Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk200 : scan (hit5) (downCost.drop 10) 1 37642225 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk201 : scan (hit5) (downCost.drop 9) 2 55643464 10192854 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 55643464 10192854 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 55643464 10192854
    (by decide) (by decide) down5Chunk199 down5Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk202 : scan (hit5) (downCost.drop 9) 1 38715476 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk203 : scan (hit5) (downCost.drop 8) 2 55643464 10192854 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 55643464 10192854 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 55643464 10192854
    (by decide) (by decide) down5Chunk201 down5Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk204 : scan (hit5) (downCost.drop 8) 1 38951412 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk205 : scan (hit5) (downCost.drop 7) 2 55643464 10192854 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 55643464 10192854 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 55643464 10192854
    (by decide) (by decide) down5Chunk203 down5Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk206 : scan (hit5) (downCost.drop 7) 1 39445789 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk207 : scan (hit5) (downCost.drop 6) 2 55643464 10192854 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 55643464 10192854 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 55643464 10192854
    (by decide) (by decide) down5Chunk205 down5Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk208 : scan (hit5) (downCost.drop 6) 1 39704542 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk209 : scan (hit5) (downCost.drop 5) 2 55643464 10192854 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 55643464 10192854 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 55643464 10192854
    (by decide) (by decide) down5Chunk207 down5Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk210 : scan (hit5) (downCost.drop 5) 1 41429043 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk211 : scan (hit5) (downCost.drop 4) 2 55643464 10192854 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 55643464 10192854 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 55643464 10192854
    (by decide) (by decide) down5Chunk209 down5Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk212 : scan (hit5) (downCost.drop 4) 1 43474268 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk213 : scan (hit5) (downCost.drop 3) 2 55643464 10192854 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 2 55643464 10192854 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 2 55643464 10192854
    (by decide) (by decide) down5Chunk211 down5Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk214 : scan (hit5) (downCost.drop 3) 1 44233703 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk215 : scan (hit5) (downCost.drop 2) 2 55643464 10192854 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 2 55643464 10192854 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 2 55643464 10192854
    (by decide) (by decide) down5Chunk213 down5Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk216 : scan (hit5) (downCost.drop 2) 1 44628789 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk217 : scan (hit5) (downCost.drop 1) 2 55643464 10192854 = false := by
  change scan (hit5) (11014675 :: downCost.drop 2) 2 55643464 10192854 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 2) 2 55643464 10192854
    (by decide) (by decide) down5Chunk215 down5Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 65836318 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 1) 3 65836318 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 1) 3 65836318 0
    (by decide) (by decide) down5Chunk190 down5Chunk217

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 248595793 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 248595793 98425690 3 5 32617290 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([10192854,11014675,11409761] : List ℕ).toFinset downCost.toFinset 3 11409761 32617290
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1.H2 := SparseExchangePoints.answer
