import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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


private def downCost : List ℕ := [5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
private def upCost : List ℕ := [2482181,4121116,5878950,7761299,8417408,10474737,11922654,12670189,16652701,22956131,24923122,25935510,28019319,35959209,39685480,46353853,47758671,50641668,55153790,61532184,66597817,71913893]
private def queries : List ℕ := [203558415,203755684,204189487,204214524,204726258,204770821,205531130,206271853,206357657,206365193,208123027,208281705,208467305,208477302,209077266,209337036,210005376,210661485,211546880,212989424,214166731,214914266]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 141896740+73017526 := by decide +kernel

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
private def hit5Block0 (q : ℕ) : Bool := (if q < 29674318 then (if q < 29497389 then (if q < 29453878 then (if q < 29421807 then (if q < 29404049 then (q == 29379012) else (if q < 29421466 then (q == 29404049) else (q == 29421466))) else (if q < 29438517 then (q == 29421807) else (if q < 29446342 then (q == 29438517) else (q == 29446342)))) else (if q < 29488718 then (if q < 29464300 then (q == 29453878) else (if q < 29470438 then (q == 29464300) else (q == 29470438))) else (if q < 29491384 then (q == 29488718) else (if q < 29495475 then (q == 29491384) else (q == 29495475))))) else (if q < 29600650 then (if q < 29572777 then (if q < 29505472 then (q == 29497389) else (if q < 29530284 then (q == 29505472) else (q == 29530284))) else (if q < 29581279 then (q == 29572777) else (if q < 29588815 then (q == 29581279) else (q == 29588815)))) else (if q < 29628170 then (if q < 29617340 then (q == 29600650) else (if q < 29622978 then (q == 29617340) else (q == 29622978))) else (if q < 29670455 then (q == 29628170) else (if q < 29671004 then (q == 29670455) else (q == 29671004)))))) else (if q < 29817849 then (if q < 29756259 then (if q < 29721302 then (if q < 29684315 then (q == 29674318) else (if q < 29692744 then (q == 29684315) else (q == 29692744))) else (if q < 29726675 then (q == 29721302) else (if q < 29731455 then (q == 29726675) else (q == 29731455)))) else (if q < 29767658 then (if q < 29762430 then (q == 29756259) else (if q < 29763795 then (q == 29762430) else (q == 29763795))) else (if q < 29807306 then (q == 29767658) else (if q < 29808578 then (q == 29807306) else (q == 29808578))))) else (if q < 29922473 then (if q < 29900145 then (if q < 29818575 then (q == 29817849) else (if q < 29887940 then (q == 29818575) else (q == 29887940))) else (if q < 29915783 then (q == 29900145) else (if q < 29917055 then (q == 29915783) else (q == 29917055)))) else (if q < 29943005 then (if q < 29927052 then (q == 29922473) else (if q < 29930774 then (q == 29927052) else (q == 29930774))) else (if q < 29960346 then (q == 29943005) else (if q < 29970499 then (q == 29960346) else (q == 29970499)))))))
private def hit5Block1 (q : ℕ) : Bool := (if q < 30365206 then (if q < 30121848 then (if q < 30051772 then (if q < 30035082 then (if q < 30022200 then (q == 30007209) else (if q < 30034405 then (q == 30022200) else (q == 30034405))) else (if q < 30036592 then (q == 30035082) else (if q < 30040455 then (q == 30036592) else (q == 30040455)))) else (if q < 30105436 then (if q < 30064546 then (q == 30051772) else (if q < 30077575 then (q == 30064546) else (q == 30077575))) else (if q < 30108073 then (q == 30105436) else (if q < 30118070 then (q == 30108073) else (q == 30118070))))) else (if q < 30230269 then (if q < 30186052 then (if q < 30126547 then (q == 30121848) else (if q < 30151584 then (q == 30126547) else (q == 30151584))) else (if q < 30186393 then (q == 30186052) else (if q < 30215435 then (q == 30186393) else (q == 30215435)))) else (if q < 30284279 then (if q < 30244924 then (q == 30230269) else (if q < 30277819 then (q == 30244924) else (q == 30277819))) else (if q < 30287283 then (q == 30284279) else (if q < 30320312 then (q == 30287283) else (q == 30320312)))))) else (if q < 30599114 then (if q < 30464854 then (if q < 30382784 then (if q < 30377411 then (q == 30365206) else (if q < 30377649 then (q == 30377411) else (q == 30377649))) else (if q < 30418539 then (q == 30382784) else (if q < 30464177 then (q == 30418539) else (q == 30464177)))) else (if q < 30527016 then (if q < 30474210 then (q == 30464854) else (if q < 30484552 then (q == 30474210) else (q == 30484552))) else (if q < 30544049 then (q == 30527016) else (if q < 30556280 then (q == 30544049) else (q == 30556280))))) else (if q < 30707881 then (if q < 30690540 then (if q < 30663318 then (q == 30599114) else (if q < 30678309 then (q == 30663318) else (q == 30678309))) else (if q < 30692701 then (q == 30690540) else (if q < 30707591 then (q == 30692701) else (q == 30707591)))) else (if q < 30757792 then (if q < 30718034 then (q == 30707881) else (if q < 30720655 then (q == 30718034) else (q == 30720655))) else (if q < 30774094 then (q == 30757792) else (if q < 30777957 then (q == 30774094) else (q == 30777957)))))))
private def hit5Block2 (q : ℕ) : Bool := (if q < 31346649 then (if q < 30977804 then (if q < 30898609 then (if q < 30812081 then (if q < 30801178 then (q == 30786786) else (if q < 30805269 then (q == 30801178) else (q == 30805269))) else (if q < 30869383 then (q == 30812081) else (if q < 30891073 then (q == 30869383) else (q == 30891073)))) else (if q < 30933928 then (if q < 30918355 then (q == 30898609) else (if q < 30932772 then (q == 30918355) else (q == 30932772))) else (if q < 30943392 then (q == 30933928) else (if q < 30953389 then (q == 30943392) else (q == 30953389))))) else (if q < 31140661 then (if q < 31118372 then (if q < 31033546 then (q == 30977804) else (if q < 31077452 then (q == 31033546) else (q == 31077452))) else (if q < 31128369 then (q == 31118372) else (if q < 31130319 then (q == 31128369) else (q == 31130319)))) else (if q < 31211712 then (if q < 31169219 then (q == 31140661) else (if q < 31204176 then (q == 31169219) else (q == 31204176))) else (if q < 31212389 then (q == 31211712) else (if q < 31255223 then (q == 31212389) else (q == 31255223)))))) else (if q < 31525492 then (if q < 31479136 then (if q < 31455126 then (if q < 31363700 then (q == 31346649) else (if q < 31370390 then (q == 31363700) else (q == 31370390))) else (if q < 31461378 then (q == 31455126) else (if q < 31468190 then (q == 31461378) else (q == 31468190)))) else (if q < 31499689 then (if q < 31482999 then (q == 31479136) else (if q < 31484509 then (q == 31482999) else (q == 31484509))) else (if q < 31505327 then (q == 31499689) else (if q < 31521629 then (q == 31505327) else (q == 31521629))))) else (if q < 31555990 then (if q < 31552804 then (if q < 31547182 then (q == 31525492) else (if q < 31548713 then (q == 31547182) else (q == 31548713))) else (if q < 31553353 then (q == 31552804) else (if q < 31554718 then (q == 31553353) else (q == 31554718)))) else (if q < 31599501 then (if q < 31565987 then (q == 31555990) else (if q < 31574464 then (q == 31565987) else (q == 31574464))) else (if q < 31638608 then (q == 31599501) else (if q < 31646144 then (q == 31638608) else (q == 31646144)))))))
private def hit5Block3 (q : ℕ) : Bool := (if q < 32208913 then (if q < 31916754 then (if q < 31813123 then (if q < 31690927 then (if q < 31680307 then (q == 31657979) else (if q < 31689655 then (q == 31680307) else (q == 31689655))) else (if q < 31700924 then (q == 31690927) else (if q < 31728333 then (q == 31700924) else (q == 31728333)))) else (if q < 31865907 then (if q < 31824987 then (q == 31813123) else (if q < 31825328 then (q == 31824987) else (q == 31825328))) else (if q < 31868498 then (q == 31865907) else (if q < 31875904 then (q == 31868498) else (q == 31875904))))) else (if q < 32111235 then (if q < 31988103 then (if q < 31959247 then (q == 31916754) else (if q < 31959924 then (q == 31959247) else (q == 31959924))) else (if q < 32002758 then (q == 31988103) else (if q < 32097784 then (q == 32002758) else (q == 32097784)))) else (if q < 32155798 then (if q < 32135245 then (q == 32111235) else (if q < 32140618 then (q == 32135245) else (q == 32140618))) else (if q < 32165951 then (q == 32155798) else (if q < 32202661 then (q == 32165951) else (q == 32202661)))))) else (if q < 32560658 then (if q < 32302253 then (if q < 32259998 then (if q < 32232044 then (q == 32208913) else (if q < 32243722 then (q == 32232044) else (q == 32243722))) else (if q < 32294717 then (q == 32259998) else (if q < 32300888 then (q == 32294717) else (q == 32300888)))) else (if q < 32440113 then (if q < 32346526 then (q == 32302253) else (if q < 32425721 then (q == 32346526) else (q == 32425721))) else (if q < 32475868 then (q == 32440113) else (if q < 32481463 then (q == 32475868) else (q == 32481463))))) else (if q < 32753893 then (if q < 32656443 then (if q < 32572863 then (q == 32560658) else (if q < 32575050 then (q == 32572863) else (q == 32575050))) else (if q < 32660306 then (q == 32656443) else (if q < 32735638 then (q == 32660306) else (q == 32735638)))) else (if q < 32858770 then (if q < 32815121 then (q == 32753893) else (if q < 32835286 then (q == 32815121) else (q == 32835286))) else (if q < 32888153 then (q == 32858770) else (if q < 32916107 then (q == 32888153) else (q == 32916107)))))))
private def hit5Block4 (q : ℕ) : Bool := (if q < 33583162 then (if q < 33197990 then (if q < 33010718 then (if q < 32996630 then (if q < 32969546 then (q == 32927053) else (if q < 32991257 then (q == 32969546) else (q == 32991257))) else (if q < 33000721 then (q == 32996630) else (if q < 33002635 then (q == 33000721) else (q == 33002635)))) else (if q < 33128224 then (if q < 33086525 then (q == 33010718) else (if q < 33094061 then (q == 33086525) else (q == 33094061))) else (if q < 33137572 then (q == 33128224) else (if q < 33187648 then (q == 33137572) else (q == 33187648))))) else (if q < 33407841 then (if q < 33313824 then (if q < 33228998 then (q == 33197990) else (if q < 33312552 then (q == 33228998) else (q == 33312552))) else (if q < 33323821 then (q == 33313824) else (if q < 33403978 then (q == 33323821) else (q == 33403978)))) else (if q < 33540328 then (if q < 33421029 then (q == 33407841) else (if q < 33471230 then (q == 33421029) else (q == 33471230))) else (if q < 33562656 then (q == 33540328) else (if q < 33582821 then (q == 33562656) else (q == 33582821)))))) else (if q < 33882657 then (if q < 33742634 then (if q < 33656830 then (if q < 33610682 then (q == 33583162) else (if q < 33631793 then (q == 33610682) else (q == 33631793))) else (if q < 33666827 then (q == 33656830) else (if q < 33674588 then (q == 33666827) else (q == 33674588)))) else (if q < 33758253 then (if q < 33748256 then (q == 33742634) else (if q < 33750170 then (q == 33748256) else (q == 33750170))) else (if q < 33841596 then (q == 33758253) else (if q < 33870452 then (q == 33841596) else (q == 33870452))))) else (if q < 34104360 then (if q < 34017594 then (if q < 33885107 then (q == 33882657) else (if q < 33923785 then (q == 33885107) else (q == 33923785))) else (if q < 34022967 then (q == 34017594) else (if q < 34060087 then (q == 34022967) else (q == 34060087)))) else (if q < 34196437 then (if q < 34168564 then (q == 34104360) else (if q < 34183555 then (q == 34168564) else (q == 34183555))) else (if q < 34197947 then (q == 34196437) else (if q < 34213127 then (q == 34197947) else (q == 34213127)))))))
private def hit5Block5 (q : ℕ) : Bool := (if q < 35196173 then (if q < 34635565 then (if q < 34439174 then (if q < 34358217 then (if q < 34266791 then (q == 34218765) else (if q < 34330697 then (q == 34266791) else (q == 34330697))) else (if q < 34404365 then (q == 34358217) else (if q < 34414362 then (q == 34404365) else (q == 34414362)))) else (if q < 34538792 then (if q < 34497705 then (q == 34439174) else (if q < 34526561 then (q == 34497705) else (q == 34526561))) else (if q < 34617987 then (q == 34538792) else (if q < 34630192 then (q == 34617987) else (q == 34630192))))) else (if q < 34945482 then (if q < 34770502 then (if q < 34717635 then (q == 34635565) else (if q < 34760469 then (q == 34717635) else (q == 34760469))) else (if q < 34851895 then (q == 34770502) else (if q < 34916099 then (q == 34851895) else (q == 34916099)))) else (if q < 35014326 then (if q < 34973436 then (q == 34945482) else (if q < 35010573 then (q == 34973436) else (q == 35010573))) else (if q < 35059964 then (q == 35014326) else (if q < 35194901 then (q == 35059964) else (q == 35194901)))))) else (if q < 35714159 then (if q < 35465511 then (if q < 35286327 then (if q < 35206170 then (q == 35196173) else (if q < 35274096 then (q == 35206170) else (q == 35274096))) else (if q < 35373744 then (q == 35286327) else (if q < 35465170 then (q == 35373744) else (q == 35465170)))) else (if q < 35616481 then (if q < 35508004 then (q == 35465511) else (if q < 35599430 then (q == 35508004) else (q == 35599430))) else (if q < 35640491 then (q == 35616481) else (if q < 35666682 then (q == 35640491) else (q == 35666682))))) else (if q < 35862279 then (if q < 35807499 then (if q < 35799963 then (q == 35714159) else (if q < 35806134 then (q == 35799963) else (q == 35806134))) else (if q < 35851010 then (q == 35807499) else (if q < 35852282 then (q == 35851010) else (q == 35852282)))) else (if q < 36078109 then (if q < 35942436 then (q == 35862279) else (if q < 36065904 then (q == 35942436) else (q == 36065904))) else (if q < 36080296 then (q == 36078109) else (if q < 36121279 then (q == 36080296) else (q == 36121279)))))))
private def hit5Block6 (q : ℕ) : Bool := (if q < 38046462 then (if q < 36817798 then (if q < 36555034 then (if q < 36388026 then (if q < 36255539 then (q == 36213046) else (if q < 36364016 then (q == 36255539) else (q == 36364016))) else (if q < 36393399 then (q == 36388026) else (if q < 36462243 then (q == 36393399) else (q == 36462243)))) else (if q < 36722013 then (if q < 36598545 then (q == 36555034) else (if q < 36642818 then (q == 36598545) else (q == 36642818))) else (if q < 36734244 then (q == 36722013) else (if q < 36736405 then (q == 36734244) else (q == 36736405))))) else (if q < 37565333 then (if q < 37390353 then (if q < 36827831 then (q == 36817798) else (if q < 37255416 then (q == 36827831) else (q == 37255416))) else (if q < 37483940 then (q == 37390353) else (if q < 37522840 then (q == 37483940) else (q == 37522840)))) else (if q < 37909611 then (if q < 37724011 then (q == 37565333) else (if q < 37835943 then (q == 37724011) else (q == 37835943))) else (if q < 37919608 then (q == 37909611) else (if q < 38002951 then (q == 37919608) else (q == 38002951)))))) else (if q < 39356256 then (if q < 38519572 then (if q < 38270375 then (if q < 38137888 then (q == 38046462) else (if q < 38178949 then (q == 38137888) else (q == 38178949))) else (if q < 38275748 then (q == 38270375) else (if q < 38312868 then (q == 38275748) else (q == 38312868)))) else (if q < 38926484 then (if q < 38700147 then (q == 38519572) else (if q < 38779342 then (q == 38700147) else (q == 38779342))) else (if q < 38931857 then (q == 38926484) else (if q < 39013250 then (q == 38931857) else (q == 39013250))))) else (if q < 40374401 then (if q < 39760785 then (if q < 39447682 then (q == 39356256) else (if q < 39718292 then (q == 39447682) else (q == 39718292))) else (if q < 40103791 then (q == 39760785) else (if q < 40195217 then (q == 40103791) else (q == 40195217)))) else (if q < 40989186 then (if q < 40851326 then (q == 40374401) else (if q < 40895599 then (q == 40851326) else (q == 40895599))) else (if q < 41551708 then (q == 40989186) else (if q < 41643134 then (q == 41551708) else (q == 41643134)))))))
private def hit5Block7 (q : ℕ) : Bool := (if q < 43609037 then (if q < 42431730 then (q == 42299243) else (q == 42431730)) else (if q < 44356572 then (q == 43609037) else (q == 44356572)))
private def hit5 (q : ℕ) : Bool := (if q < 32927053 then (if q < 30786786 then (if q < 30007209 then hit5Block0 q else hit5Block1 q) else (if q < 31657979 then hit5Block2 q else hit5Block3 q)) else (if q < 36213046 then (if q < 34218765 then hit5Block4 q else hit5Block5 q) else (if q < 42299243 then hit5Block6 q else hit5Block7 q)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 141896740 29373438 hit5) (upCost.drop 0) 5 43644088 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan hit5 (downCost.drop 5) 4 44356572 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan hit5 (downCost.drop 6) 3 35845992 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan hit5 (downCost.drop 6) 2 26262161 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan hit5 (downCost.drop 5) 3 35845992 8510580 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 3 35845992 8510580 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 3 35845992 8510580
    (by decide) (by decide) down5Chunk1 down5Chunk2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan hit5 (downCost.drop 4) 4 44356572 0 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 4 44356572 0 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 4 44356572 0
    (by decide) (by decide) down5Chunk0 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan hit5 (downCost.drop 6) 3 36081928 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan hit5 (downCost.drop 6) 2 26498097 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan hit5 (downCost.drop 5) 3 36081928 8274644 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 3 36081928 8274644 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 3 36081928 8274644
    (by decide) (by decide) down5Chunk5 down5Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan hit5 (downCost.drop 5) 2 27571348 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan hit5 (downCost.drop 4) 3 36081928 8274644 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 3 36081928 8274644 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 3 36081928 8274644
    (by decide) (by decide) down5Chunk7 down5Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan hit5 (downCost.drop 3) 4 44356572 0 = false := by
  change scan hit5 (8274644 :: downCost.drop 4) 4 44356572 0 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 4) 4 44356572 0
    (by decide) (by decide) down5Chunk4 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan hit5 (downCost.drop 7) 3 36576305 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan hit5 (downCost.drop 7) 2 26798068 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan hit5 (downCost.drop 6) 3 36576305 7780267 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 3 36576305 7780267 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 3 36576305 7780267
    (by decide) (by decide) down5Chunk11 down5Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan hit5 (downCost.drop 6) 2 26992474 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan hit5 (downCost.drop 5) 3 36576305 7780267 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 3 36576305 7780267 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 3 36576305 7780267
    (by decide) (by decide) down5Chunk13 down5Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan hit5 (downCost.drop 7) 2 28065725 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan hit5 (downCost.drop 7) 1 18287488 26069084 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan hit5 (downCost.drop 6) 2 28065725 16290847 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 28065725 16290847 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 28065725 16290847
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan hit5 (downCost.drop 6) 1 18481894 25874678 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan hit5 (downCost.drop 5) 2 28065725 16290847 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 28065725 16290847 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 28065725 16290847
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan hit5 (downCost.drop 4) 3 36576305 7780267 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 3 36576305 7780267 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 3 36576305 7780267
    (by decide) (by decide) down5Chunk15 down5Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan hit5 (downCost.drop 10) 2 28301661 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan hit5 (downCost.drop 10) 1 17187116 27169456 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan hit5 (downCost.drop 9) 2 28301661 16054911 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 28301661 16054911 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 28301661 16054911
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan hit5 (downCost.drop 9) 1 17486635 26869937 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan hit5 (downCost.drop 8) 2 28301661 16054911 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 28301661 16054911 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 28301661 16054911
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan hit5 (downCost.drop 8) 1 17978088 26378484 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan hit5 (downCost.drop 7) 2 28301661 16054911 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 28301661 16054911 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 28301661 16054911
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan hit5 (downCost.drop 7) 1 18523424 25833148 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan hit5 (downCost.drop 6) 2 28301661 16054911 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 28301661 16054911 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 28301661 16054911
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan hit5 (downCost.drop 6) 1 18717830 25638742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan hit5 (downCost.drop 5) 2 28301661 16054911 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 28301661 16054911 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 28301661 16054911
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan hit5 (downCost.drop 5) 1 19791081 24565491 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan hit5 (downCost.drop 4) 2 28301661 16054911 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 2 28301661 16054911 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 2 28301661 16054911
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan hit5 (downCost.drop 3) 3 36576305 7780267 = false := by
  change scan hit5 (8274644 :: downCost.drop 4) 3 36576305 7780267 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 4) 3 36576305 7780267
    (by decide) (by decide) down5Chunk21 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan hit5 (downCost.drop 2) 4 44356572 0 = false := by
  change scan hit5 (7780267 :: downCost.drop 3) 4 44356572 0 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 3) 4 44356572 0
    (by decide) (by decide) down5Chunk10 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan hit5 (downCost.drop 7) 3 36835058 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan hit5 (downCost.drop 7) 2 27056821 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan hit5 (downCost.drop 6) 3 36835058 7521514 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 3 36835058 7521514 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 3 36835058 7521514
    (by decide) (by decide) down5Chunk37 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan hit5 (downCost.drop 6) 2 27251227 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan hit5 (downCost.drop 5) 3 36835058 7521514 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 3 36835058 7521514 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 3 36835058 7521514
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan hit5 (downCost.drop 10) 2 28324478 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan hit5 (downCost.drop 10) 1 17209933 27146639 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan hit5 (downCost.drop 9) 2 28324478 16032094 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 28324478 16032094 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 28324478 16032094
    (by decide) (by decide) down5Chunk42 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan hit5 (downCost.drop 9) 1 17509452 26847120 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan hit5 (downCost.drop 8) 2 28324478 16032094 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 28324478 16032094 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 28324478 16032094
    (by decide) (by decide) down5Chunk44 down5Chunk45

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan hit5 (downCost.drop 8) 1 18000905 26355667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan hit5 (downCost.drop 7) 2 28324478 16032094 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 28324478 16032094 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 28324478 16032094
    (by decide) (by decide) down5Chunk46 down5Chunk47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan hit5 (downCost.drop 7) 1 18546241 25810331 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan hit5 (downCost.drop 6) 2 28324478 16032094 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 28324478 16032094 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 28324478 16032094
    (by decide) (by decide) down5Chunk48 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan hit5 (downCost.drop 6) 1 18740647 25615925 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan hit5 (downCost.drop 5) 2 28324478 16032094 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 28324478 16032094 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 28324478 16032094
    (by decide) (by decide) down5Chunk50 down5Chunk51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan hit5 (downCost.drop 4) 3 36835058 7521514 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 3 36835058 7521514 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 3 36835058 7521514
    (by decide) (by decide) down5Chunk41 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan hit5 (downCost.drop 10) 2 28560414 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan hit5 (downCost.drop 10) 1 17445869 26910703 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan hit5 (downCost.drop 9) 2 28560414 15796158 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 28560414 15796158 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 28560414 15796158
    (by decide) (by decide) down5Chunk54 down5Chunk55

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan hit5 (downCost.drop 9) 1 17745388 26611184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan hit5 (downCost.drop 8) 2 28560414 15796158 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 28560414 15796158 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 28560414 15796158
    (by decide) (by decide) down5Chunk56 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan hit5 (downCost.drop 8) 1 18236841 26119731 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan hit5 (downCost.drop 7) 2 28560414 15796158 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 28560414 15796158 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 28560414 15796158
    (by decide) (by decide) down5Chunk58 down5Chunk59

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan hit5 (downCost.drop 7) 1 18782177 25574395 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan hit5 (downCost.drop 6) 2 28560414 15796158 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 28560414 15796158 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 28560414 15796158
    (by decide) (by decide) down5Chunk60 down5Chunk61

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan hit5 (downCost.drop 6) 1 18976583 25379989 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan hit5 (downCost.drop 5) 2 28560414 15796158 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 28560414 15796158 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 28560414 15796158
    (by decide) (by decide) down5Chunk62 down5Chunk63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan hit5 (downCost.drop 5) 1 20049834 24306738 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan hit5 (downCost.drop 4) 2 28560414 15796158 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 2 28560414 15796158 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 2 28560414 15796158
    (by decide) (by decide) down5Chunk64 down5Chunk65

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan hit5 (downCost.drop 3) 3 36835058 7521514 = false := by
  change scan hit5 (8274644 :: downCost.drop 4) 3 36835058 7521514 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 4) 3 36835058 7521514
    (by decide) (by decide) down5Chunk53 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan hit5 (downCost.drop 10) 2 29054791 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan hit5 (downCost.drop 10) 1 17940246 26416326 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan hit5 (downCost.drop 9) 2 29054791 15301781 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 29054791 15301781 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 29054791 15301781
    (by decide) (by decide) down5Chunk68 down5Chunk69

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan hit5 (downCost.drop 9) 1 18239765 26116807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan hit5 (downCost.drop 8) 2 29054791 15301781 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 29054791 15301781 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 29054791 15301781
    (by decide) (by decide) down5Chunk70 down5Chunk71

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan hit5 (downCost.drop 8) 1 18731218 25625354 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan hit5 (downCost.drop 7) 2 29054791 15301781 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 29054791 15301781 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 29054791 15301781
    (by decide) (by decide) down5Chunk72 down5Chunk73

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan hit5 (downCost.drop 7) 1 19276554 25080018 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan hit5 (downCost.drop 6) 2 29054791 15301781 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 29054791 15301781 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 29054791 15301781
    (by decide) (by decide) down5Chunk74 down5Chunk75

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan hit5 (downCost.drop 6) 1 19470960 24885612 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan hit5 (downCost.drop 5) 2 29054791 15301781 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 29054791 15301781 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 29054791 15301781
    (by decide) (by decide) down5Chunk76 down5Chunk77

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan hit5 (downCost.drop 5) 1 20544211 23812361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan hit5 (downCost.drop 4) 2 29054791 15301781 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 2 29054791 15301781 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 2 29054791 15301781
    (by decide) (by decide) down5Chunk78 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan hit5 (downCost.drop 4) 1 20780147 23576425 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan hit5 (downCost.drop 3) 2 29054791 15301781 = false := by
  change scan hit5 (8274644 :: downCost.drop 4) 2 29054791 15301781 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 4) 2 29054791 15301781
    (by decide) (by decide) down5Chunk80 down5Chunk81

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan hit5 (downCost.drop 2) 3 36835058 7521514 = false := by
  change scan hit5 (7780267 :: downCost.drop 3) 3 36835058 7521514 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 3) 3 36835058 7521514
    (by decide) (by decide) down5Chunk67 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan hit5 (downCost.drop 1) 4 44356572 0 = false := by
  change scan hit5 (7521514 :: downCost.drop 2) 4 44356572 0 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 2) 4 44356572 0
    (by decide) (by decide) down5Chunk36 down5Chunk83

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan hit5 (downCost.drop 10) 3 38559559 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan hit5 (downCost.drop 10) 2 27445014 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan hit5 (downCost.drop 9) 3 38559559 5797013 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 3 38559559 5797013 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 3 38559559 5797013
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan hit5 (downCost.drop 9) 2 27744533 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan hit5 (downCost.drop 8) 3 38559559 5797013 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 3 38559559 5797013 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 3 38559559 5797013
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan hit5 (downCost.drop 10) 2 28235986 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan hit5 (downCost.drop 10) 1 17121441 27235131 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan hit5 (downCost.drop 9) 2 28235986 16120586 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 28235986 16120586 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 28235986 16120586
    (by decide) (by decide) down5Chunk90 down5Chunk91

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan hit5 (downCost.drop 9) 1 17420960 26935612 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan hit5 (downCost.drop 8) 2 28235986 16120586 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 28235986 16120586 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 28235986 16120586
    (by decide) (by decide) down5Chunk92 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan hit5 (downCost.drop 7) 3 38559559 5797013 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 3 38559559 5797013 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 3 38559559 5797013
    (by decide) (by decide) down5Chunk89 down5Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan hit5 (downCost.drop 10) 2 28781322 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan hit5 (downCost.drop 10) 1 17666777 26689795 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan hit5 (downCost.drop 9) 2 28781322 15575250 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 28781322 15575250 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 28781322 15575250
    (by decide) (by decide) down5Chunk96 down5Chunk97

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan hit5 (downCost.drop 9) 1 17966296 26390276 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan hit5 (downCost.drop 8) 2 28781322 15575250 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 28781322 15575250 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 28781322 15575250
    (by decide) (by decide) down5Chunk98 down5Chunk99

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan hit5 (downCost.drop 8) 1 18457749 25898823 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan hit5 (downCost.drop 7) 2 28781322 15575250 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 28781322 15575250 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 28781322 15575250
    (by decide) (by decide) down5Chunk100 down5Chunk101

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan hit5 (downCost.drop 6) 3 38559559 5797013 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 3 38559559 5797013 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 3 38559559 5797013
    (by decide) (by decide) down5Chunk95 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan hit5 (downCost.drop 10) 2 28975728 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan hit5 (downCost.drop 10) 1 17861183 26495389 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan hit5 (downCost.drop 9) 2 28975728 15380844 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 28975728 15380844 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 28975728 15380844
    (by decide) (by decide) down5Chunk104 down5Chunk105

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan hit5 (downCost.drop 9) 1 18160702 26195870 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan hit5 (downCost.drop 8) 2 28975728 15380844 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 28975728 15380844 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 28975728 15380844
    (by decide) (by decide) down5Chunk106 down5Chunk107

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan hit5 (downCost.drop 8) 1 18652155 25704417 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan hit5 (downCost.drop 7) 2 28975728 15380844 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 28975728 15380844 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 28975728 15380844
    (by decide) (by decide) down5Chunk108 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan hit5 (downCost.drop 7) 1 19197491 25159081 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan hit5 (downCost.drop 6) 2 28975728 15380844 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 28975728 15380844 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 28975728 15380844
    (by decide) (by decide) down5Chunk110 down5Chunk111

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan hit5 (downCost.drop 5) 3 38559559 5797013 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 3 38559559 5797013 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 3 38559559 5797013
    (by decide) (by decide) down5Chunk103 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan hit5 (downCost.drop 10) 2 30048979 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan hit5 (downCost.drop 10) 1 18934434 25422138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan hit5 (downCost.drop 9) 2 30048979 14307593 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 30048979 14307593 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 30048979 14307593
    (by decide) (by decide) down5Chunk114 down5Chunk115

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan hit5 (downCost.drop 9) 1 19233953 25122619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan hit5 (downCost.drop 8) 2 30048979 14307593 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 30048979 14307593 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 30048979 14307593
    (by decide) (by decide) down5Chunk116 down5Chunk117

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan hit5 (downCost.drop 8) 1 19725406 24631166 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan hit5 (downCost.drop 7) 2 30048979 14307593 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 30048979 14307593 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 30048979 14307593
    (by decide) (by decide) down5Chunk118 down5Chunk119

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan hit5 (downCost.drop 7) 1 20270742 24085830 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan hit5 (downCost.drop 6) 2 30048979 14307593 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 30048979 14307593 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 30048979 14307593
    (by decide) (by decide) down5Chunk120 down5Chunk121

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan hit5 (downCost.drop 6) 1 20465148 23891424 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan hit5 (downCost.drop 5) 2 30048979 14307593 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 30048979 14307593 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 30048979 14307593
    (by decide) (by decide) down5Chunk122 down5Chunk123

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan hit5 (downCost.drop 4) 3 38559559 5797013 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 3 38559559 5797013 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 3 38559559 5797013
    (by decide) (by decide) down5Chunk113 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan hit5 (downCost.drop 10) 2 30284915 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan hit5 (downCost.drop 10) 1 19170370 25186202 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan hit5 (downCost.drop 9) 2 30284915 14071657 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 30284915 14071657 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 30284915 14071657
    (by decide) (by decide) down5Chunk126 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan hit5 (downCost.drop 9) 1 19469889 24886683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan hit5 (downCost.drop 8) 2 30284915 14071657 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 30284915 14071657 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 30284915 14071657
    (by decide) (by decide) down5Chunk128 down5Chunk129

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan hit5 (downCost.drop 8) 1 19961342 24395230 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan hit5 (downCost.drop 7) 2 30284915 14071657 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 30284915 14071657 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 30284915 14071657
    (by decide) (by decide) down5Chunk130 down5Chunk131

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan hit5 (downCost.drop 7) 1 20506678 23849894 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan hit5 (downCost.drop 6) 2 30284915 14071657 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 30284915 14071657 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 30284915 14071657
    (by decide) (by decide) down5Chunk132 down5Chunk133

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan hit5 (downCost.drop 6) 1 20701084 23655488 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan hit5 (downCost.drop 5) 2 30284915 14071657 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 30284915 14071657 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 30284915 14071657
    (by decide) (by decide) down5Chunk134 down5Chunk135

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan hit5 (downCost.drop 5) 1 21774335 22582237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan hit5 (downCost.drop 4) 2 30284915 14071657 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 2 30284915 14071657 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 2 30284915 14071657
    (by decide) (by decide) down5Chunk136 down5Chunk137

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan hit5 (downCost.drop 3) 3 38559559 5797013 = false := by
  change scan hit5 (8274644 :: downCost.drop 4) 3 38559559 5797013 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 4) 3 38559559 5797013
    (by decide) (by decide) down5Chunk125 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan hit5 (downCost.drop 10) 2 30779292 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan hit5 (downCost.drop 10) 1 19664747 24691825 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan hit5 (downCost.drop 9) 2 30779292 13577280 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 30779292 13577280 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 30779292 13577280
    (by decide) (by decide) down5Chunk140 down5Chunk141

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan hit5 (downCost.drop 9) 1 19964266 24392306 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan hit5 (downCost.drop 8) 2 30779292 13577280 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 30779292 13577280 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 30779292 13577280
    (by decide) (by decide) down5Chunk142 down5Chunk143

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan hit5 (downCost.drop 8) 1 20455719 23900853 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan hit5 (downCost.drop 7) 2 30779292 13577280 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 30779292 13577280 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 30779292 13577280
    (by decide) (by decide) down5Chunk144 down5Chunk145

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan hit5 (downCost.drop 7) 1 21001055 23355517 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan hit5 (downCost.drop 6) 2 30779292 13577280 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 30779292 13577280 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 30779292 13577280
    (by decide) (by decide) down5Chunk146 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan hit5 (downCost.drop 6) 1 21195461 23161111 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan hit5 (downCost.drop 5) 2 30779292 13577280 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 30779292 13577280 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 30779292 13577280
    (by decide) (by decide) down5Chunk148 down5Chunk149

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan hit5 (downCost.drop 5) 1 22268712 22087860 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan hit5 (downCost.drop 4) 2 30779292 13577280 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 2 30779292 13577280 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 2 30779292 13577280
    (by decide) (by decide) down5Chunk150 down5Chunk151

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan hit5 (downCost.drop 4) 1 22504648 21851924 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan hit5 (downCost.drop 3) 2 30779292 13577280 = false := by
  change scan hit5 (8274644 :: downCost.drop 4) 2 30779292 13577280 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 4) 2 30779292 13577280
    (by decide) (by decide) down5Chunk152 down5Chunk153

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan hit5 (downCost.drop 2) 3 38559559 5797013 = false := by
  change scan hit5 (7780267 :: downCost.drop 3) 3 38559559 5797013 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 3) 3 38559559 5797013
    (by decide) (by decide) down5Chunk139 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan hit5 (downCost.drop 10) 2 31038045 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan hit5 (downCost.drop 10) 1 19923500 24433072 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan hit5 (downCost.drop 9) 2 31038045 13318527 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 31038045 13318527 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 31038045 13318527
    (by decide) (by decide) down5Chunk156 down5Chunk157

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan hit5 (downCost.drop 9) 1 20223019 24133553 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan hit5 (downCost.drop 8) 2 31038045 13318527 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 31038045 13318527 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 31038045 13318527
    (by decide) (by decide) down5Chunk158 down5Chunk159

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan hit5 (downCost.drop 8) 1 20714472 23642100 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan hit5 (downCost.drop 7) 2 31038045 13318527 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 31038045 13318527 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 31038045 13318527
    (by decide) (by decide) down5Chunk160 down5Chunk161

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan hit5 (downCost.drop 7) 1 21259808 23096764 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan hit5 (downCost.drop 6) 2 31038045 13318527 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 31038045 13318527 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 31038045 13318527
    (by decide) (by decide) down5Chunk162 down5Chunk163

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan hit5 (downCost.drop 6) 1 21454214 22902358 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan hit5 (downCost.drop 5) 2 31038045 13318527 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 31038045 13318527 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 31038045 13318527
    (by decide) (by decide) down5Chunk164 down5Chunk165

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan hit5 (downCost.drop 5) 1 22527465 21829107 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan hit5 (downCost.drop 4) 2 31038045 13318527 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 2 31038045 13318527 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 2 31038045 13318527
    (by decide) (by decide) down5Chunk166 down5Chunk167

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan hit5 (downCost.drop 4) 1 22763401 21593171 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan hit5 (downCost.drop 3) 2 31038045 13318527 = false := by
  change scan hit5 (8274644 :: downCost.drop 4) 2 31038045 13318527 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 4) 2 31038045 13318527
    (by decide) (by decide) down5Chunk168 down5Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan hit5 (downCost.drop 3) 1 23257778 21098794 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan hit5 (downCost.drop 2) 2 31038045 13318527 = false := by
  change scan hit5 (7780267 :: downCost.drop 3) 2 31038045 13318527 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 3) 2 31038045 13318527
    (by decide) (by decide) down5Chunk170 down5Chunk171

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan hit5 (downCost.drop 1) 3 38559559 5797013 = false := by
  change scan hit5 (7521514 :: downCost.drop 2) 3 38559559 5797013 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 2) 3 38559559 5797013
    (by decide) (by decide) down5Chunk155 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan hit5 (downCost.drop 0) 4 44356572 0 = false := by
  change scan hit5 (5797013 :: downCost.drop 1) 4 44356572 0 = false
  exact scan_reassemble hit5 5797013 (downCost.drop 1) 4 44356572 0
    (by decide) (by decide) down5Chunk84 down5Chunk173

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 141896740 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 141896740 73017526 4 5 29373438 28660954 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([5797013,7521514,7780267,8274644] : List ℕ).toFinset downCost.toFinset 4 8274644 29373438
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950,7761299,8417408] : List ℕ).toFinset upCost.toFinset 5 8417408 28660954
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := SparseExchangePoints.answer
