import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1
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



private def downCost : List ℕ := [9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
private def upCost : List ℕ := [2482181,4121116,5878950,7761299,8417408,10474737,11922654,12670189,16652701,22956131,24923122,25935510,28019319,35959209,39685480,46353853,47758671,50641668,55153790,61532184,66597817,71913893,75601084,81352677,89446643,93681496,102539710,114367759,116837373,129723944,132411344,140699922,146417781,155289836,167685426,174132387,177419440,184122539,205290708,220315550,228111025,244283731,252667298,265623175,292945058,297686297,342869855,358969263,387004331,404566435,422699094,428872213,447784652,480643305,501181736,522353146,529553166,551588596,574287245,589794634,597662289,646494914,689374140,698194471,716083718,743546803,771777435,781360657,840713652,861216957,892660769,935894595,992089751,1038811605,1099480304,1149872922,1188775279,1228644767,1255769566,1311348856,1354215641,1383365542]
private def queries : List ℕ := [216570283,220883324]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 148631874+72251450 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 36213810 then (if q < 32685080 then (if q < 31001923 then (if q < 30497125 then (if q < 30035846 then (if q < 29961573 then (if q < 29867535 then (q == 29705317) else (if q < 29911382 then (q == 29867535) else (q == 29911382))) else (if q < 29971642 then (q == 29961573) else (if q < 30021833 then (q == 29971642) else (q == 30021833)))) else (if q < 30254388 then (if q < 30193510 then (q == 30035846) else (if q < 30250294 then (q == 30193510) else (q == 30250294))) else (if q < 30390036 then (if q < 30388648 then (q == 30254388) else (q == 30388648)) else (if q < 30459451 then (q == 30390036) else (q == 30459451))))) else (if q < 30719177 then (if q < 30567491 then (if q < 30533040 then (q == 30497125) else (if q < 30549789 then (q == 30533040) else (q == 30549789))) else (if q < 30617682 then (q == 30567491) else (if q < 30634431 then (q == 30617682) else (q == 30634431)))) else (if q < 30810905 then (if q < 30769368 then (q == 30719177) else (if q < 30807042 then (q == 30769368) else (q == 30807042))) else (if q < 30877845 then (if q < 30827654 then (q == 30810905) else (q == 30827654)) else (if q < 30985885 then (q == 30877845) else (q == 30985885)))))) else (if q < 31793680 then (if q < 31295235 then (if q < 31153234 then (if q < 31046145 then (q == 31001923) else (if q < 31137571 then (q == 31046145) else (q == 31137571))) else (if q < 31205898 then (q == 31153234) else (if q < 31244660 then (q == 31205898) else (q == 31244660)))) else (if q < 31479900 then (if q < 31304920 then (q == 31295235) else (if q < 31463151 then (q == 31304920) else (q == 31463151))) else (if q < 31533954 then (if q < 31483763 then (q == 31479900) else (q == 31483763)) else (if q < 31749884 then (q == 31533954) else (q == 31749884))))) else (if q < 32307623 then (if q < 32012222 then (if q < 31900769 then (q == 31793680) else (if q < 31951344 then (q == 31900769) else (q == 31951344))) else (if q < 32217285 then (if q < 32028971 then (q == 32012222) else (q == 32028971)) else (if q < 32254959 then (q == 32217285) else (q == 32254959)))) else (if q < 32500031 then (if q < 32445977 then (q == 32307623) else (if q < 32449840 then (q == 32445977) else (q == 32449840))) else (if q < 32585488 then (if q < 32516780 then (q == 32500031) else (q == 32516780)) else (if q < 32624820 then (q == 32585488) else (q == 32624820))))))) else (if q < 34207674 then (if q < 33241597 then (if q < 32928494 then (if q < 32868234 then (if q < 32759757 then (q == 32685080) else (if q < 32776506 then (q == 32759757) else (q == 32776506))) else (if q < 32911068 then (q == 32868234) else (if q < 32927817 then (q == 32911068) else (q == 32927817)))) else (if q < 33062754 then (if q < 32963732 then (q == 32928494) else (if q < 33002494 then (q == 32963732) else (q == 33002494))) else (if q < 33172889 then (if q < 33102086 then (q == 33062754) else (q == 33102086)) else (if q < 33210563 then (q == 33172889) else (q == 33210563))))) else (if q < 33658603 then (if q < 33432615 then (if q < 33345500 then (q == 33241597) else (if q < 33362249 then (q == 33345500) else (q == 33362249))) else (if q < 33524343 then (q == 33432615) else (if q < 33541092 then (q == 33524343) else (q == 33541092)))) else (if q < 33833693 then (if q < 33675352 then (q == 33658603) else (if q < 33676029 then (q == 33675352) else (q == 33676029))) else (if q < 33958098 then (if q < 33893894 then (q == 33833693) else (q == 33893894)) else (if q < 34018358 then (q == 33958098) else (q == 34018358)))))) else (if q < 34968397 then (if q < 34641429 then (if q < 34507169 then (if q < 34224423 then (q == 34207674) else (if q < 34274614 then (q == 34224423) else (q == 34274614))) else (if q < 34550003 then (q == 34507169) else (if q < 34567429 then (q == 34550003) else (q == 34567429)))) else (if q < 34810166 then (if q < 34701689 then (q == 34641429) else (if q < 34793417 then (q == 34701689) else (q == 34793417))) else (if q < 34880532 then (if q < 34846081 then (q == 34810166) else (q == 34846081)) else (if q < 34930723 then (q == 34880532) else (q == 34930723))))) else (if q < 35314964 then (if q < 35123946 then (if q < 34984435 then (q == 34968397) else (if q < 35120083 then (q == 34984435) else (q == 35120083))) else (if q < 35297538 then (if q < 35163278 then (q == 35123946) else (q == 35163278)) else (if q < 35298926 then (q == 35297538) else (q == 35298926)))) else (if q < 35540952 then (if q < 35406015 then (q == 35314964) else (if q < 35466275 then (q == 35406015) else (q == 35466275))) else (if q < 35715932 then (if q < 35557701 then (q == 35540952) else (q == 35557701)) else (if q < 35776192 then (q == 35715932) else (q == 35776192)))))))) else (if q < 40578044 then (if q < 37971644 then (if q < 37072798 then (if q < 36742269 then (if q < 36432352 then (if q < 36265003 then (q == 36213810) else (if q < 36325263 then (q == 36265003) else (q == 36325263))) else (if q < 36568000 then (q == 36432352) else (if q < 36607332 then (q == 36568000) else (q == 36607332)))) else (if q < 36813072 then (if q < 36759018 then (q == 36742269) else (if q < 36762881 then (q == 36759018) else (q == 36762881))) else (if q < 36921112 then (if q < 36850746 then (q == 36813072) else (q == 36850746)) else (if q < 36937861 then (q == 36921112) else (q == 36937861))))) else (if q < 37354867 then (if q < 37181275 then (if q < 37163849 then (q == 37072798) else (if q < 37179887 then (q == 37163849) else (q == 37179887))) else (if q < 37224109 then (q == 37181275) else (if q < 37315535 then (q == 37224109) else (q == 37315535)))) else (if q < 37523604 then (if q < 37415127 then (q == 37354867) else (if q < 37506855 then (q == 37415127) else (q == 37506855))) else (if q < 37658541 then (if q < 37598281 then (q == 37523604) else (q == 37598281)) else (if q < 37837384 then (q == 37658541) else (q == 37837384)))))) else (if q < 39046198 then (if q < 38520715 then (if q < 38254390 then (if q < 38190186 then (q == 37971644) else (if q < 38206935 then (q == 38190186) else (q == 38206935))) else (if q < 38271139 then (q == 38254390) else (if q < 38489681 then (q == 38271139) else (q == 38489681)))) else (if q < 38820210 then (if q < 38802784 then (q == 38520715) else (if q < 38803461 then (q == 38802784) else (q == 38803461))) else (if q < 38937721 then (if q < 38863044 then (q == 38820210) else (q == 38863044)) else (if q < 38954470 then (q == 38937721) else (q == 38954470))))) else (if q < 39610579 then (if q < 39237216 then (if q < 39106458 then (q == 39046198) else (if q < 39145790 then (q == 39106458) else (q == 39145790))) else (if q < 39297476 then (if q < 39281438 then (q == 39237216) else (q == 39281438)) else (if q < 39476319 then (q == 39297476) else (q == 39476319)))) else (if q < 39853993 then (if q < 39702307 then (q == 39610579) else (if q < 39719056 then (q == 39702307) else (q == 39719056))) else (if q < 40028973 then (if q < 39893325 then (q == 39853993) else (q == 39893325)) else (if q < 40247515 then (q == 40028973) else (q == 40247515))))))) else (if q < 43359239 then (if q < 41667908 then (if q < 41055310 then (if q < 40903624 then (if q < 40685133 then (q == 40578044) else (if q < 40745393 then (q == 40685133) else (q == 40745393))) else (if q < 40920373 then (q == 40903624) else (if q < 40995050 then (q == 40920373) else (q == 40995050)))) else (if q < 41341242 then (if q < 41163787 then (q == 41055310) else (if q < 41234153 then (q == 41163787) else (q == 41234153))) else (if q < 41492928 then (if q < 41476890 then (q == 41341242) else (q == 41476890)) else (if q < 41651159 then (q == 41492928) else (q == 41651159))))) else (if q < 42567431 then (if q < 41911322 then (if q < 41759636 then (q == 41667908) else (if q < 41819896 then (q == 41759636) else (q == 41819896))) else (if q < 42442967 then (q == 41911322) else (if q < 42503227 then (q == 42442967) else (q == 42503227)))) else (if q < 43099076 then (if q < 42785973 then (q == 42567431) else (if q < 42802722 then (q == 42785973) else (q == 42802722))) else (if q < 43116502 then (if q < 43115825 then (q == 43099076) else (q == 43115825)) else (if q < 43250762 then (q == 43116502) else (q == 43250762)))))) else (if q < 45654283 then (if q < 44206366 then (if q < 43533508 then (if q < 43398571 then (q == 43359239) else (if q < 43458831 then (q == 43398571) else (q == 43458831))) else (if q < 43550257 then (q == 43533508) else (if q < 44015348 then (q == 43550257) else (q == 44015348)))) else (if q < 44998174 then (if q < 44560556 then (q == 44206366) else (if q < 44981425 then (q == 44560556) else (q == 44981425))) else (if q < 45216665 then (if q < 45156405 then (q == 44998174) else (q == 45156405)) else (if q < 45308091 then (q == 45216665) else (q == 45308091))))) else (if q < 47694863 then (if q < 46756008 then (if q < 45964200 then (q == 45654283) else (if q < 46072677 then (q == 45964200) else (q == 46072677))) else (if q < 47099014 then (if q < 47038754 then (q == 46756008) else (q == 47038754)) else (if q < 47412117 then (q == 47099014) else (q == 47412117)))) else (if q < 49294466 then (if q < 47711612 then (q == 47694863) else (if q < 47846549 then (q == 47711612) else (q == 47846549))) else (if q < 51351795 then (if q < 49469446 then (q == 49294466) else (q == 49469446)) else (if q < 52007904 then (q == 51351795) else (q == 52007904)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 148631874 29685641 hit4) (upCost.drop 0) 4 42565809 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 24) 3 52007904 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 24) 2 38036023 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 23) 3 52007904 0 = false := by
  change scan (hit4) (13971881 :: downCost.drop 24) 3 52007904 0 = false
  exact scan_reassemble (hit4) 13971881 (downCost.drop 24) 3 52007904 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 23) 2 38057942 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 22) 3 52007904 0 = false := by
  change scan (hit4) (13949962 :: downCost.drop 23) 3 52007904 0 = false
  exact scan_reassemble (hit4) 13949962 (downCost.drop 23) 3 52007904 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 22) 2 38070386 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 21) 3 52007904 0 = false := by
  change scan (hit4) (13937518 :: downCost.drop 22) 3 52007904 0 = false
  exact scan_reassemble (hit4) 13937518 (downCost.drop 22) 3 52007904 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 21) 2 38114352 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 20) 3 52007904 0 = false := by
  change scan (hit4) (13893552 :: downCost.drop 21) 3 52007904 0 = false
  exact scan_reassemble (hit4) 13893552 (downCost.drop 21) 3 52007904 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 20) 2 38149803 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 19) 3 52007904 0 = false := by
  change scan (hit4) (13858101 :: downCost.drop 20) 3 52007904 0 = false
  exact scan_reassemble (hit4) 13858101 (downCost.drop 20) 3 52007904 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 19) 2 38213486 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 18) 3 52007904 0 = false := by
  change scan (hit4) (13794418 :: downCost.drop 19) 3 52007904 0 = false
  exact scan_reassemble (hit4) 13794418 (downCost.drop 19) 3 52007904 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 18) 2 38320932 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 17) 3 52007904 0 = false := by
  change scan (hit4) (13686972 :: downCost.drop 18) 3 52007904 0 = false
  exact scan_reassemble (hit4) 13686972 (downCost.drop 18) 3 52007904 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 17) 2 38385645 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 16) 3 52007904 0 = false := by
  change scan (hit4) (13622259 :: downCost.drop 17) 3 52007904 0 = false
  exact scan_reassemble (hit4) 13622259 (downCost.drop 17) 3 52007904 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 16) 2 38421022 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 15) 3 52007904 0 = false := by
  change scan (hit4) (13586882 :: downCost.drop 16) 3 52007904 0 = false
  exact scan_reassemble (hit4) 13586882 (downCost.drop 16) 3 52007904 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 15) 2 38498225 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 14) 3 52007904 0 = false := by
  change scan (hit4) (13509679 :: downCost.drop 15) 3 52007904 0 = false
  exact scan_reassemble (hit4) 13509679 (downCost.drop 15) 3 52007904 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 14) 2 38540219 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 13) 3 52007904 0 = false := by
  change scan (hit4) (13467685 :: downCost.drop 14) 3 52007904 0 = false
  exact scan_reassemble (hit4) 13467685 (downCost.drop 14) 3 52007904 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 13) 2 38631424 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 12) 3 52007904 0 = false := by
  change scan (hit4) (13376480 :: downCost.drop 13) 3 52007904 0 = false
  exact scan_reassemble (hit4) 13376480 (downCost.drop 13) 3 52007904 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 12) 2 39035996 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 11) 3 52007904 0 = false := by
  change scan (hit4) (12971908 :: downCost.drop 12) 3 52007904 0 = false
  exact scan_reassemble (hit4) 12971908 (downCost.drop 12) 3 52007904 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 11) 2 39179143 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 10) 3 52007904 0 = false := by
  change scan (hit4) (12828761 :: downCost.drop 11) 3 52007904 0 = false
  exact scan_reassemble (hit4) 12828761 (downCost.drop 11) 3 52007904 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 10) 2 39419874 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 9) 3 52007904 0 = false := by
  change scan (hit4) (12588030 :: downCost.drop 10) 3 52007904 0 = false
  exact scan_reassemble (hit4) 12588030 (downCost.drop 10) 3 52007904 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 9) 2 39507481 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 8) 3 52007904 0 = false := by
  change scan (hit4) (12500423 :: downCost.drop 9) 3 52007904 0 = false
  exact scan_reassemble (hit4) 12500423 (downCost.drop 9) 3 52007904 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 8) 2 40005745 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 7) 3 52007904 0 = false := by
  change scan (hit4) (12002159 :: downCost.drop 8) 3 52007904 0 = false
  exact scan_reassemble (hit4) 12002159 (downCost.drop 8) 3 52007904 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 7) 2 40118250 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 6) 3 52007904 0 = false := by
  change scan (hit4) (11889654 :: downCost.drop 7) 3 52007904 0 = false
  exact scan_reassemble (hit4) 11889654 (downCost.drop 7) 3 52007904 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 6) 2 40483615 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 5) 3 52007904 0 = false := by
  change scan (hit4) (11524289 :: downCost.drop 6) 3 52007904 0 = false
  exact scan_reassemble (hit4) 11524289 (downCost.drop 6) 3 52007904 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 5) 2 40893359 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 4) 3 52007904 0 = false := by
  change scan (hit4) (11114545 :: downCost.drop 5) 3 52007904 0 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 5) 3 52007904 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 5) 2 41192878 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 5) 1 30078333 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 4) 2 41192878 10815026 = false := by
  change scan (hit4) (11114545 :: downCost.drop 5) 2 41192878 10815026 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 5) 2 41192878 10815026
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 3) 3 52007904 0 = false := by
  change scan (hit4) (10815026 :: downCost.drop 4) 3 52007904 0 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 4) 3 52007904 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 5) 2 41684331 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 5) 1 30569786 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 4) 2 41684331 10323573 = false := by
  change scan (hit4) (11114545 :: downCost.drop 5) 2 41684331 10323573 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 5) 2 41684331 10323573
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 4) 1 30869305 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 3) 2 41684331 10323573 = false := by
  change scan (hit4) (10815026 :: downCost.drop 4) 2 41684331 10323573 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 4) 2 41684331 10323573
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 2) 3 52007904 0 = false := by
  change scan (hit4) (10323573 :: downCost.drop 3) 3 52007904 0 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 3) 3 52007904 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 5) 2 42229667 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 5) 1 31115122 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 4) 2 42229667 9778237 = false := by
  change scan (hit4) (11114545 :: downCost.drop 5) 2 42229667 9778237 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 5) 2 42229667 9778237
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 4) 1 31414641 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 3) 2 42229667 9778237 = false := by
  change scan (hit4) (10815026 :: downCost.drop 4) 2 42229667 9778237 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 4) 2 42229667 9778237
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 3) 1 31906094 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 2) 2 42229667 9778237 = false := by
  change scan (hit4) (10323573 :: downCost.drop 3) 2 42229667 9778237 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 3) 2 42229667 9778237
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 1) 3 52007904 0 = false := by
  change scan (hit4) (9778237 :: downCost.drop 2) 3 52007904 0 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 2) 3 52007904 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 5) 2 42424073 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 5) 1 31309528 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 4) 2 42424073 9583831 = false := by
  change scan (hit4) (11114545 :: downCost.drop 5) 2 42424073 9583831 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 5) 2 42424073 9583831
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 4) 1 31609047 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 3) 2 42424073 9583831 = false := by
  change scan (hit4) (10815026 :: downCost.drop 4) 2 42424073 9583831 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 4) 2 42424073 9583831
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 3) 1 32100500 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 2) 2 42424073 9583831 = false := by
  change scan (hit4) (10323573 :: downCost.drop 3) 2 42424073 9583831 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 3) 2 42424073 9583831
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 2) 1 32645836 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 1) 2 42424073 9583831 = false := by
  change scan (hit4) (9778237 :: downCost.drop 2) 2 42424073 9583831 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 2) 2 42424073 9583831
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 52007904 0 = false := by
  change scan (hit4) (9583831 :: downCost.drop 1) 3 52007904 0 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 1) 3 52007904 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 148631874 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 148631874 72251450 3 4 29685641 20243546 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([9583831,9778237,10323573] : List ℕ).toFinset downCost.toFinset 3 10323573 29685641
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950,7761299] : List ℕ).toFinset upCost.toFinset 4 7761299 20243546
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H2 := SparseExchangePoints.answer
