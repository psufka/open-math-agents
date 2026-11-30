import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 148631874+66282392 := by decide +kernel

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
private def hit4Block0 (q : ℕ) : Bool := (if q < 29965812 then (if q < 29864471 then (if q < 29770014 then (if q < 29700096 then (if q < 29687865 then (q == 29686870) else (if q < 29688235 then (q == 29687865) else (q == 29688235))) else (if q < 29742930 then (q == 29700096) else (if q < 29764641 then (q == 29742930) else (q == 29764641)))) else (if q < 29851407 then (if q < 29774105 then (q == 29770014) else (if q < 29807134 then (q == 29774105) else (q == 29807134))) else (if q < 29851697 then (q == 29851407) else (if q < 29861850 then (q == 29851697) else (q == 29861850))))) else (if q < 29944994 then (if q < 29915611 then (if q < 29867445 then (q == 29864471) else (if q < 29901608 then (q == 29867445) else (q == 29901608))) else (if q < 29930602 then (q == 29915611) else (if q < 29943484 then (q == 29930602) else (q == 29943484)))) else (if q < 29955897 then (if q < 29946640 then (q == 29944994) else (if q < 29949085 then (q == 29946640) else (q == 29949085))) else (if q < 29960174 then (q == 29955897) else (if q < 29961032 then (q == 29960174) else (q == 29961032)))))) else (if q < 30121620 then (if q < 30062171 then (if q < 30034889 then (if q < 29971374 then (q == 29965812) else (if q < 30013838 then (q == 29971374) else (q == 30013838))) else (if q < 30042425 then (q == 30034889) else (if q < 30046288 then (q == 30042425) else (q == 30046288)))) else (if q < 30096479 then (if q < 30077744 then (q == 30062171) else (if q < 30087208 then (q == 30077744) else (q == 30087208))) else (if q < 30097205 then (q == 30096479) else (if q < 30105264 then (q == 30097205) else (q == 30105264))))) else (if q < 30221268 then (if q < 30161409 then (if q < 30139875 then (q == 30121620) else (if q < 30151412 then (q == 30139875) else (q == 30151412))) else (if q < 30177362 then (q == 30161409) else (if q < 30201103 then (q == 30177362) else (q == 30201103)))) else (if q < 30274135 then (if q < 30244752 then (q == 30221268) else (if q < 30273608 then (q == 30244752) else (q == 30273608))) else (if q < 30284477 then (q == 30274135) else (if q < 30285839 then (q == 30284477) else (q == 30285839)))))))
private def hit4Block1 (q : ℕ) : Bool := (if q < 30612006 then (if q < 30472507 then (if q < 30382612 then (if q < 30356205 then (if q < 30313035 then (q == 30302089) else (if q < 30355528 then (q == 30313035) else (q == 30355528))) else (if q < 30365034 then (q == 30356205) else (if q < 30377239 then (q == 30365034) else (q == 30377239)))) else (if q < 30405177 then (if q < 30386703 then (q == 30382612) else (if q < 30396700 then (q == 30386703) else (q == 30396700))) else (if q < 30430214 then (q == 30405177) else (if q < 30464682 then (q == 30430214) else (q == 30464682))))) else (if q < 30517549 then (if q < 30507516 then (if q < 30480043 then (q == 30472507) else (if q < 30490465 then (q == 30480043) else (q == 30490465))) else (if q < 30514206 then (q == 30507516) else (if q < 30514883 then (q == 30514206) else (q == 30514883)))) else (if q < 30583972 then (if q < 30521640 then (q == 30517549) else (if q < 30523554 then (q == 30521640) else (q == 30523554))) else (if q < 30598942 then (q == 30583972) else (if q < 30605194 then (q == 30598942) else (q == 30605194)))))) else (if q < 30709803 then (if q < 30692529 then (if q < 30643505 then (if q < 30614980 then (q == 30612006) else (if q < 30626815 then (q == 30614980) else (q == 30626815))) else (if q < 30649143 then (q == 30643505) else (if q < 30690998 then (q == 30649143) else (q == 30690998)))) else (if q < 30698534 then (if q < 30696620 then (q == 30692529) else (if q < 30697169 then (q == 30696620) else (q == 30697169))) else (if q < 30699806 then (q == 30698534) else (if q < 30700483 then (q == 30699806) else (q == 30700483))))) else (if q < 30757620 then (if q < 30718909 then (if q < 30710480 then (q == 30709803) else (if q < 30718280 then (q == 30710480) else (q == 30718280))) else (if q < 30720483 then (q == 30718909) else (if q < 30743317 then (q == 30720483) else (q == 30743317)))) else (if q < 30789960 then (if q < 30761373 then (q == 30757620) else (if q < 30782424 then (q == 30761373) else (q == 30782424))) else (if q < 30793823 then (q == 30789960) else (if q < 30807011 then (q == 30793823) else (q == 30807011)))))))
private def hit4Block2 (q : ℕ) : Bool := (if q < 31128616 then (if q < 30969144 then (if q < 30941948 then (if q < 30844740 then (if q < 30834743 then (q == 30833471) else (if q < 30844014 then (q == 30834743) else (q == 30844014))) else (if q < 30857212 then (q == 30844740) else (if q < 30926310 then (q == 30857212) else (q == 30926310)))) else (if q < 30953217 then (if q < 30943220 then (q == 30941948) else (if q < 30948638 then (q == 30943220) else (q == 30948638))) else (if q < 30956939 then (q == 30953217) else (if q < 30968803 then (q == 30956939) else (q == 30968803))))) else (if q < 31033374 then (if q < 31012314 then (if q < 30986511 then (q == 30969144) else (if q < 30996664 then (q == 30986511) else (q == 30996664))) else (if q < 31017775 then (q == 31012314) else (if q < 31021143 then (q == 31017775) else (q == 31021143)))) else (if q < 31060570 then (if q < 31042812 then (q == 31033374) else (if q < 31052809 then (q == 31042812) else (q == 31052809))) else (if q < 31103740 then (q == 31060570) else (if q < 31120791 then (q == 31103740) else (q == 31120791)))))) else (if q < 31299614 then (if q < 31212217 then (if q < 31144235 then (if q < 31134238 then (q == 31128616) else (if q < 31136152 then (q == 31134238) else (q == 31136152))) else (if q < 31152712 then (q == 31144235) else (if q < 31177749 then (q == 31152712) else (q == 31177749)))) else (if q < 31255051 then (if q < 31212558 then (q == 31212217) else (if q < 31241600 then (q == 31212558) else (q == 31241600))) else (if q < 31256434 then (q == 31255051) else (if q < 31271089 then (q == 31256434) else (q == 31271089))))) else (if q < 31403576 then (if q < 31346477 then (if q < 31309767 then (q == 31299614) else (if q < 31310444 then (q == 31309767) else (q == 31310444))) else (if q < 31352729 then (q == 31346477) else (if q < 31387538 then (q == 31352729) else (q == 31387538)))) else (if q < 31413729 then (if q < 31403814 then (q == 31403576) else (if q < 31408949 then (q == 31403814) else (q == 31408949))) else (if q < 31438533 then (q == 31413729) else (if q < 31444704 then (q == 31438533) else (q == 31444704)))))))
private def hit4Block3 (q : ℕ) : Bool := (if q < 31790347 then (if q < 31599329 then (if q < 31569537 then (if q < 31547010 then (if q < 31461206 then (q == 31446069) else (if q < 31490342 then (q == 31461206) else (q == 31490342))) else (if q < 31553181 then (q == 31547010) else (if q < 31554546 then (q == 31553181) else (q == 31554546)))) else (if q < 31583929 then (if q < 31570214 then (q == 31569537) else (if q < 31582419 then (q == 31570214) else (q == 31582419))) else (if q < 31598057 then (q == 31583929) else (if q < 31599109 then (q == 31598057) else (q == 31599109))))) else (if q < 31704474 then (if q < 31625279 then (if q < 31604747 then (q == 31599329) else (if q < 31609326 then (q == 31604747) else (q == 31609326))) else (if q < 31652773 then (q == 31625279) else (if q < 31689483 then (q == 31652773) else (q == 31689483)))) else (if q < 31734046 then (if q < 31716679 then (q == 31704474) else (if q < 31718866 then (q == 31716679) else (q == 31718866))) else (if q < 31744199 then (q == 31734046) else (if q < 31746820 then (q == 31744199) else (q == 31746820)))))) else (if q < 31960093 then (if q < 31827343 then (if q < 31804122 then (if q < 31800259 then (q == 31790347) else (if q < 31800344 then (q == 31800259) else (q == 31800344))) else (if q < 31812951 then (q == 31804122) else (if q < 31825156 then (q == 31812951) else (q == 31825156)))) else (if q < 31912543 then (if q < 31868326 then (q == 31827343) else (if q < 31897709 then (q == 31868326) else (q == 31897709))) else (if q < 31924774 then (q == 31912543) else (if q < 31958937 then (q == 31924774) else (q == 31958937))))) else (if q < 32135073 then (if q < 32003969 then (if q < 31969557 then (q == 31960093) else (if q < 32002586 then (q == 31969557) else (q == 32002586))) else (if q < 32059923 then (q == 32003969) else (if q < 32103617 then (q == 32059923) else (q == 32103617)))) else (if q < 32146451 then (if q < 32140446 then (q == 32135073) else (if q < 32144537 then (q == 32140446) else (q == 32144537))) else (if q < 32154534 then (q == 32146451) else (if q < 32156484 then (q == 32154534) else (q == 32156484)))))))
private def hit4Block4 (q : ℕ) : Bool := (if q < 32573347 then (if q < 32389865 then (if q < 32302081 then (if q < 32237877 then (if q < 32209290 then (q == 32166826) else (if q < 32230341 then (q == 32209290) else (q == 32230341))) else (if q < 32238554 then (q == 32237877) else (if q < 32281388 then (q == 32238554) else (q == 32281388)))) else (if q < 32345592 then (if q < 32331464 then (q == 32302081) else (if q < 32341806 then (q == 32331464) else (q == 32341806))) else (if q < 32359418 then (q == 32345592) else (if q < 32372814 then (q == 32359418) else (q == 32372814))))) else (if q < 32483452 then (if q < 32456368 then (if q < 32396555 then (q == 32389865) else (if q < 32400308 then (q == 32396555) else (q == 32400308))) else (if q < 32469060 then (q == 32456368) else (if q < 32481291 then (q == 32469060) else (q == 32481291)))) else (if q < 32547794 then (if q < 32487543 then (q == 32483452) else (if q < 32494355 then (q == 32487543) else (q == 32494355))) else (if q < 32551657 then (q == 32547794) else (if q < 32564845 then (q == 32551657) else (q == 32564845)))))) else (if q < 32754498 then (if q < 32615046 then (if q < 32582155 then (if q < 32574878 then (q == 32573347) else (if q < 32580883 then (q == 32574878) else (q == 32580883))) else (if q < 32592152 then (q == 32582155) else (if q < 32600629 then (q == 32592152) else (q == 32600629)))) else (if q < 32672309 then (if q < 32625666 then (q == 32615046) else (if q < 32660078 then (q == 32625666) else (q == 32660078))) else (if q < 32684144 then (q == 32672309) else (if q < 32706472 then (q == 32684144) else (q == 32706472))))) else (if q < 32851493 then (if q < 32800646 then (if q < 32759726 then (q == 32754498) else (if q < 32775609 then (q == 32759726) else (q == 32775609))) else (if q < 32810643 then (q == 32800646) else (if q < 32851152 then (q == 32810643) else (q == 32851152)))) else (if q < 32893986 then (if q < 32886450 then (q == 32851493) else (if q < 32892072 then (q == 32886450) else (q == 32892072))) else (if q < 32894663 then (q == 32893986) else (if q < 32902069 then (q == 32894663) else (q == 32902069)))))))
private def hit4Block5 (q : ℕ) : Bool := (if q < 33340253 then (if q < 33192116 then (if q < 33100141 then (if q < 33026473 then (if q < 33002463 then (q == 32985412) else (if q < 33014268 then (q == 33002463) else (q == 33014268))) else (if q < 33028923 then (q == 33026473) else (if q < 33052664 then (q == 33028923) else (q == 33052664)))) else (if q < 33166783 then (if q < 33137400 then (q == 33100141) else (if q < 33161410 then (q == 33137400) else (q == 33161410))) else (if q < 33181963 then (q == 33166783) else (if q < 33185945 then (q == 33181963) else (q == 33185945))))) else (if q < 33238264 then (if q < 33230987 then (if q < 33193481 then (q == 33192116) else (if q < 33203903 then (q == 33193481) else (q == 33203903))) else (if q < 33235078 then (q == 33230987) else (if q < 33236992 then (q == 33235078) else (q == 33236992)))) else (if q < 33312380 then (if q < 33248261 then (q == 33238264) else (if q < 33269887 then (q == 33248261) else (q == 33269887))) else (if q < 33320882 then (q == 33312380) else (if q < 33328418 then (q == 33320882) else (q == 33328418)))))) else (if q < 33599028 then (if q < 33471058 then (if q < 33410607 then (if q < 33356943 then (q == 33340253) else (if q < 33362581 then (q == 33356943) else (q == 33362581))) else (if q < 33451886 then (q == 33410607) else (if q < 33466278 then (q == 33451886) else (q == 33466278)))) else (if q < 33548181 then (if q < 33502033 then (q == 33471058) else (if q < 33507261 then (q == 33502033) else (q == 33507261))) else (if q < 33558178 then (q == 33548181) else (if q < 33582990 then (q == 33558178) else (q == 33582990))))) else (if q < 33749998 then (if q < 33666655 then (if q < 33641521 then (q == 33599028) else (if q < 33656658 then (q == 33641521) else (q == 33656658))) else (if q < 33670377 then (q == 33666655) else (if q < 33682608 then (q == 33670377) else (q == 33682608)))) else (if q < 33779381 then (if q < 33761803 then (q == 33749998) else (if q < 33774008 then (q == 33761803) else (q == 33774008))) else (if q < 33780058 then (q == 33779381) else (if q < 33793509 then (q == 33780058) else (q == 33793509)))))))
private def hit4Block6 (q : ℕ) : Bool := (if q < 34339989 then (if q < 34059915 then (if q < 33984527 then (if q < 33914318 then (if q < 33861451 then (q == 33848225) else (if q < 33884935 then (q == 33861451) else (q == 33884935))) else (if q < 33925996 then (q == 33914318) else (if q < 33942272 then (q == 33925996) else (q == 33942272)))) else (if q < 34022795 then (if q < 33995711 then (q == 33984527) else (if q < 34017422 then (q == 33995711) else (q == 34017422))) else (if q < 34026886 then (q == 34022795) else (if q < 34028800 then (q == 34026886) else (q == 34028800))))) else (if q < 34158142 then (if q < 34120226 then (if q < 34107995 then (q == 34059915) else (if q < 34117252 then (q == 34107995) else (q == 34117252))) else (if q < 34122387 then (q == 34120226) else (if q < 34154389 then (q == 34122387) else (q == 34154389)))) else (if q < 34224155 then (if q < 34203780 then (q == 34158142) else (if q < 34213813 then (q == 34203780) else (q == 34213813))) else (if q < 34266619 then (q == 34224155) else (if q < 34338717 then (q == 34266619) else (q == 34338717)))))) else (if q < 34673531 then (if q < 34517560 then (if q < 34430143 then (if q < 34349986 then (q == 34339989) else (if q < 34417912 then (q == 34349986) else (q == 34417912))) else (if q < 34447194 then (q == 34430143) else (if q < 34497395 then (q == 34447194) else (q == 34497395)))) else (if q < 34609327 then (if q < 34526389 then (q == 34517560) else (if q < 34608986 then (q == 34526389) else (q == 34608986))) else (if q < 34651820 then (q == 34609327) else (if q < 34657958 then (q == 34651820) else (q == 34657958))))) else (if q < 34776335 then (if q < 34692992 then (if q < 34678904 then (q == 34673531) else (if q < 34682995 then (q == 34678904) else (q == 34682995))) else (if q < 34760297 then (q == 34692992) else (if q < 34768799 then (q == 34760297) else (q == 34768799)))) else (if q < 34869922 then (if q < 34810498 then (q == 34776335) else (if q < 34857975 then (q == 34810498) else (q == 34857975))) else (if q < 34880264 then (q == 34869922) else (if q < 34908822 then (q == 34880264) else (q == 34908822)))))))
private def hit4Block7 (q : ℕ) : Bool := (if q < 35432444 then (if q < 35222602 then (if q < 35086252 then (if q < 34994826 then (if q < 34949950 then (q == 34943779) else (if q < 34951315 then (q == 34949950) else (q == 34951315))) else (if q < 34996098 then (q == 34994826) else (if q < 35006095 then (q == 34996098) else (q == 35006095)))) else (if q < 35194729 then (if q < 35103303 then (q == 35086252) else (if q < 35109993 then (q == 35103303) else (q == 35109993))) else (if q < 35209720 then (q == 35194729) else (if q < 35221925 then (q == 35209720) else (q == 35221925))))) else (if q < 35295593 then (if q < 35244930 then (if q < 35224112 then (q == 35222602) else (if q < 35239292 then (q == 35224112) else (q == 35239292))) else (if q < 35265095 then (q == 35244930) else (if q < 35292956 then (q == 35265095) else (q == 35292956)))) else (if q < 35339104 then (if q < 35305590 then (q == 35295593) else (if q < 35314067 then (q == 35305590) else (q == 35314067))) else (if q < 35356862 then (q == 35339104) else (if q < 35430530 then (q == 35356862) else (q == 35430530)))))) else (if q < 35786634 then (if q < 35564931 then (if q < 35507832 then (if q < 35440527 then (q == 35432444) else (if q < 35465339 then (q == 35440527) else (q == 35465339))) else (if q < 35523870 then (q == 35507832) else (if q < 35552726 then (q == 35523870) else (q == 35552726)))) else (if q < 35661730 then (if q < 35606059 then (q == 35564931) else (if q < 35656357 then (q == 35606059) else (q == 35656357))) else (if q < 35698850 then (q == 35661730) else (if q < 35742361 then (q == 35698850) else (q == 35742361))))) else (if q < 35905554 then (if q < 35878060 then (if q < 35850838 then (q == 35786634) else (if q < 35865829 then (q == 35850838) else (q == 35865829))) else (if q < 35880221 then (q == 35878060) else (if q < 35895401 then (q == 35880221) else (q == 35895401)))) else (if q < 35999601 then (if q < 35942264 then (q == 35905554) else (if q < 35971647 then (q == 35942264) else (q == 35971647))) else (if q < 36040491 then (q == 35999601) else (if q < 36086129 then (q == 36040491) else (q == 36086129)))))))
private def hit4Block8 (q : ℕ) : Bool := (if q < 36888444 then (if q < 36655710 then (if q < 36399232 then (if q < 36300261 then (if q < 36165324 then (q == 36121448) else (if q < 36221066 then (q == 36165324) else (q == 36221066))) else (if q < 36312466 then (q == 36300261) else (if q < 36317839 then (q == 36312466) else (q == 36317839)))) else (if q < 36598373 then (if q < 36399909 then (q == 36399232) else (if q < 36534169 then (q == 36399909) else (q == 36534169))) else (if q < 36627756 then (q == 36598373) else (if q < 36642646 then (q == 36627756) else (q == 36642646))))) else (if q < 36742238 then (if q < 36709149 then (if q < 36666656 then (q == 36655710) else (if q < 36692847 then (q == 36666656) else (q == 36692847))) else (if q < 36736233 then (q == 36709149) else (if q < 36740324 then (q == 36736233) else (q == 36740324)))) else (if q < 36867827 then (if q < 36826128 then (q == 36742238) else (if q < 36833664 then (q == 36826128) else (q == 36833664))) else (if q < 36877175 then (q == 36867827) else (if q < 36878447 then (q == 36877175) else (q == 36878447)))))) else (if q < 37396433 then (if q < 37147444 then (if q < 37063424 then (if q < 36968601 then (q == 36888444) else (if q < 37053427 then (q == 36968601) else (q == 37053427))) else (if q < 37104274 then (q == 37063424) else (if q < 37146767 then (q == 37104274) else (q == 37146767)))) else (if q < 37298755 then (if q < 37190278 then (q == 37147444) else (if q < 37281704 then (q == 37190278) else (q == 37281704))) else (if q < 37322765 then (q == 37298755) else (if q < 37390181 then (q == 37322765) else (q == 37390181))))) else (if q < 37581199 then (if q < 37482237 then (if q < 37414191 then (q == 37396433) else (if q < 37419564 then (q == 37414191) else (q == 37419564))) else (if q < 37488408 then (q == 37482237) else (if q < 37489773 then (q == 37488408) else (q == 37489773)))) else (if q < 37748178 then (if q < 37624710 then (q == 37581199) else (if q < 37663388 then (q == 37624710) else (q == 37663388))) else (if q < 37760383 then (q == 37748178) else (if q < 37762570 then (q == 37760383) else (q == 37762570)))))))
private def hit4Block9 (q : ℕ) : Bool := (if q < 39406285 then (if q < 38591498 then (if q < 38237308 then (if q < 38070300 then (if q < 37923158 then (q == 37843963) else (if q < 38046290 then (q == 37923158) else (q == 38046290))) else (if q < 38075673 then (q == 38070300) else (if q < 38178777 then (q == 38075673) else (q == 38178777)))) else (if q < 38416518 then (if q < 38281581 then (q == 38237308) else (if q < 38375168 then (q == 38281581) else (q == 38375168))) else (if q < 38500072 then (q == 38416518) else (if q < 38510105 then (q == 38500072) else (q == 38510105))))) else (if q < 39029116 then (if q < 38935776 then (if q < 38750176 then (q == 38591498) else (if q < 38862108 then (q == 38750176) else (q == 38862108))) else (if q < 38937690 then (q == 38935776) else (if q < 38945773 then (q == 38937690) else (q == 38945773)))) else (if q < 39247607 then (if q < 39072627 then (q == 39029116) else (if q < 39205114 then (q == 39072627) else (q == 39205114))) else (if q < 39339033 then (q == 39247607) else (if q < 39356084 then (q == 39339033) else (q == 39356084)))))) else (if q < 40103619 then (if q < 39805507 then (if q < 39591885 then (if q < 39518217 then (q == 39406285) else (if q < 39545737 then (q == 39518217) else (q == 39545737))) else (if q < 39601882 then (q == 39591885) else (if q < 39685225 then (q == 39601882) else (q == 39685225)))) else (if q < 39958022 then (if q < 39817712 then (q == 39805507) else (if q < 39952649 then (q == 39817712) else (q == 39952649))) else (if q < 39995142 then (q == 39958022) else (if q < 40039415 then (q == 39995142) else (q == 40039415))))) else (if q < 40695524 then (if q < 40382421 then (if q < 40133002 then (q == 40103619) else (if q < 40201846 then (q == 40133002) else (q == 40201846))) else (if q < 40461616 then (q == 40382421) else (if q < 40473847 then (q == 40461616) else (q == 40473847)))) else (if q < 41129956 then (if q < 40786950 then (q == 40695524) else (if q < 40995019 then (q == 40786950) else (q == 40995019))) else (if q < 41400566 then (q == 41129956) else (if q < 41443059 then (q == 41400566) else (q == 41443059)))))))
private def hit4Block10 (q : ℕ) : Bool := (if q < 43325408 then (if q < 42015351 then (if q < 41786065 then (if q < 41742554 then (q == 41575546) else (q == 41742554)) else (if q < 41877491 then (q == 41786065) else (q == 41877491))) else (if q < 42671460 then (if q < 42577873 then (q == 42015351) else (q == 42577873)) else (if q < 42752853 then (q == 42671460) else (q == 42752853)))) else (if q < 44635202 then (if q < 43500388 then (if q < 43457895 then (q == 43325408) else (q == 43457895)) else (if q < 44114004 then (q == 43500388) else (q == 44114004))) else (if q < 45382737 then (if q < 45291311 then (q == 44635202) else (q == 45291311)) else (if q < 46038846 then (q == 45382737) else (q == 46038846)))))
private def hit4 (q : ℕ) : Bool := (if q < 32985412 then (if q < 30833471 then (if q < 30302089 then hit4Block0 q else hit4Block1 q) else (if q < 31446069 then hit4Block2 q else (if q < 32166826 then hit4Block3 q else hit4Block4 q))) else (if q < 36121448 then (if q < 33848225 then hit4Block5 q else (if q < 34943779 then hit4Block6 q else hit4Block7 q)) else (if q < 37843963 then hit4Block8 q else (if q < 41575546 then hit4Block9 q else hit4Block10 q))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 148631874 29685641 hit4) (upCost.drop 0) 4 36596751 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan hit4 (downCost.drop 24) 3 46038846 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan hit4 (downCost.drop 24) 2 32066965 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan hit4 (downCost.drop 23) 3 46038846 0 = false := by
  change scan hit4 (13971881 :: downCost.drop 24) 3 46038846 0 = false
  exact scan_reassemble hit4 13971881 (downCost.drop 24) 3 46038846 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan hit4 (downCost.drop 23) 2 32088884 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan hit4 (downCost.drop 22) 3 46038846 0 = false := by
  change scan hit4 (13949962 :: downCost.drop 23) 3 46038846 0 = false
  exact scan_reassemble hit4 13949962 (downCost.drop 23) 3 46038846 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan hit4 (downCost.drop 22) 2 32101328 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan hit4 (downCost.drop 21) 3 46038846 0 = false := by
  change scan hit4 (13937518 :: downCost.drop 22) 3 46038846 0 = false
  exact scan_reassemble hit4 13937518 (downCost.drop 22) 3 46038846 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan hit4 (downCost.drop 21) 2 32145294 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan hit4 (downCost.drop 20) 3 46038846 0 = false := by
  change scan hit4 (13893552 :: downCost.drop 21) 3 46038846 0 = false
  exact scan_reassemble hit4 13893552 (downCost.drop 21) 3 46038846 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan hit4 (downCost.drop 20) 2 32180745 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan hit4 (downCost.drop 19) 3 46038846 0 = false := by
  change scan hit4 (13858101 :: downCost.drop 20) 3 46038846 0 = false
  exact scan_reassemble hit4 13858101 (downCost.drop 20) 3 46038846 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan hit4 (downCost.drop 19) 2 32244428 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan hit4 (downCost.drop 18) 3 46038846 0 = false := by
  change scan hit4 (13794418 :: downCost.drop 19) 3 46038846 0 = false
  exact scan_reassemble hit4 13794418 (downCost.drop 19) 3 46038846 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan hit4 (downCost.drop 18) 2 32351874 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan hit4 (downCost.drop 17) 3 46038846 0 = false := by
  change scan hit4 (13686972 :: downCost.drop 18) 3 46038846 0 = false
  exact scan_reassemble hit4 13686972 (downCost.drop 18) 3 46038846 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan hit4 (downCost.drop 17) 2 32416587 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan hit4 (downCost.drop 16) 3 46038846 0 = false := by
  change scan hit4 (13622259 :: downCost.drop 17) 3 46038846 0 = false
  exact scan_reassemble hit4 13622259 (downCost.drop 17) 3 46038846 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan hit4 (downCost.drop 16) 2 32451964 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan hit4 (downCost.drop 15) 3 46038846 0 = false := by
  change scan hit4 (13586882 :: downCost.drop 16) 3 46038846 0 = false
  exact scan_reassemble hit4 13586882 (downCost.drop 16) 3 46038846 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan hit4 (downCost.drop 15) 2 32529167 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan hit4 (downCost.drop 14) 3 46038846 0 = false := by
  change scan hit4 (13509679 :: downCost.drop 15) 3 46038846 0 = false
  exact scan_reassemble hit4 13509679 (downCost.drop 15) 3 46038846 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan hit4 (downCost.drop 14) 2 32571161 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan hit4 (downCost.drop 13) 3 46038846 0 = false := by
  change scan hit4 (13467685 :: downCost.drop 14) 3 46038846 0 = false
  exact scan_reassemble hit4 13467685 (downCost.drop 14) 3 46038846 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan hit4 (downCost.drop 13) 2 32662366 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan hit4 (downCost.drop 12) 3 46038846 0 = false := by
  change scan hit4 (13376480 :: downCost.drop 13) 3 46038846 0 = false
  exact scan_reassemble hit4 13376480 (downCost.drop 13) 3 46038846 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan hit4 (downCost.drop 12) 2 33066938 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan hit4 (downCost.drop 11) 3 46038846 0 = false := by
  change scan hit4 (12971908 :: downCost.drop 12) 3 46038846 0 = false
  exact scan_reassemble hit4 12971908 (downCost.drop 12) 3 46038846 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan hit4 (downCost.drop 11) 2 33210085 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan hit4 (downCost.drop 10) 3 46038846 0 = false := by
  change scan hit4 (12828761 :: downCost.drop 11) 3 46038846 0 = false
  exact scan_reassemble hit4 12828761 (downCost.drop 11) 3 46038846 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan hit4 (downCost.drop 10) 2 33450816 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan hit4 (downCost.drop 9) 3 46038846 0 = false := by
  change scan hit4 (12588030 :: downCost.drop 10) 3 46038846 0 = false
  exact scan_reassemble hit4 12588030 (downCost.drop 10) 3 46038846 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan hit4 (downCost.drop 9) 2 33538423 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan hit4 (downCost.drop 8) 3 46038846 0 = false := by
  change scan hit4 (12500423 :: downCost.drop 9) 3 46038846 0 = false
  exact scan_reassemble hit4 12500423 (downCost.drop 9) 3 46038846 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan hit4 (downCost.drop 8) 2 34036687 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan hit4 (downCost.drop 7) 3 46038846 0 = false := by
  change scan hit4 (12002159 :: downCost.drop 8) 3 46038846 0 = false
  exact scan_reassemble hit4 12002159 (downCost.drop 8) 3 46038846 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan hit4 (downCost.drop 7) 2 34149192 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan hit4 (downCost.drop 6) 3 46038846 0 = false := by
  change scan hit4 (11889654 :: downCost.drop 7) 3 46038846 0 = false
  exact scan_reassemble hit4 11889654 (downCost.drop 7) 3 46038846 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan hit4 (downCost.drop 6) 2 34514557 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan hit4 (downCost.drop 5) 3 46038846 0 = false := by
  change scan hit4 (11524289 :: downCost.drop 6) 3 46038846 0 = false
  exact scan_reassemble hit4 11524289 (downCost.drop 6) 3 46038846 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan hit4 (downCost.drop 5) 2 34924301 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan hit4 (downCost.drop 4) 3 46038846 0 = false := by
  change scan hit4 (11114545 :: downCost.drop 5) 3 46038846 0 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 5) 3 46038846 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan hit4 (downCost.drop 5) 2 35223820 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan hit4 (downCost.drop 5) 1 24109275 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan hit4 (downCost.drop 4) 2 35223820 10815026 = false := by
  change scan hit4 (11114545 :: downCost.drop 5) 2 35223820 10815026 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 5) 2 35223820 10815026
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan hit4 (downCost.drop 3) 3 46038846 0 = false := by
  change scan hit4 (10815026 :: downCost.drop 4) 3 46038846 0 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 4) 3 46038846 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan hit4 (downCost.drop 5) 2 35715273 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan hit4 (downCost.drop 5) 1 24600728 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan hit4 (downCost.drop 4) 2 35715273 10323573 = false := by
  change scan hit4 (11114545 :: downCost.drop 5) 2 35715273 10323573 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 5) 2 35715273 10323573
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan hit4 (downCost.drop 4) 1 24900247 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan hit4 (downCost.drop 3) 2 35715273 10323573 = false := by
  change scan hit4 (10815026 :: downCost.drop 4) 2 35715273 10323573 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 4) 2 35715273 10323573
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan hit4 (downCost.drop 2) 3 46038846 0 = false := by
  change scan hit4 (10323573 :: downCost.drop 3) 3 46038846 0 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 3) 3 46038846 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan hit4 (downCost.drop 5) 2 36260609 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan hit4 (downCost.drop 5) 1 25146064 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan hit4 (downCost.drop 4) 2 36260609 9778237 = false := by
  change scan hit4 (11114545 :: downCost.drop 5) 2 36260609 9778237 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 5) 2 36260609 9778237
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan hit4 (downCost.drop 4) 1 25445583 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan hit4 (downCost.drop 3) 2 36260609 9778237 = false := by
  change scan hit4 (10815026 :: downCost.drop 4) 2 36260609 9778237 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 4) 2 36260609 9778237
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan hit4 (downCost.drop 3) 1 25937036 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan hit4 (downCost.drop 2) 2 36260609 9778237 = false := by
  change scan hit4 (10323573 :: downCost.drop 3) 2 36260609 9778237 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 3) 2 36260609 9778237
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan hit4 (downCost.drop 1) 3 46038846 0 = false := by
  change scan hit4 (9778237 :: downCost.drop 2) 3 46038846 0 = false
  exact scan_reassemble hit4 9778237 (downCost.drop 2) 3 46038846 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan hit4 (downCost.drop 5) 2 36455015 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan hit4 (downCost.drop 5) 1 25340470 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan hit4 (downCost.drop 4) 2 36455015 9583831 = false := by
  change scan hit4 (11114545 :: downCost.drop 5) 2 36455015 9583831 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 5) 2 36455015 9583831
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan hit4 (downCost.drop 4) 1 25639989 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan hit4 (downCost.drop 3) 2 36455015 9583831 = false := by
  change scan hit4 (10815026 :: downCost.drop 4) 2 36455015 9583831 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 4) 2 36455015 9583831
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan hit4 (downCost.drop 3) 1 26131442 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan hit4 (downCost.drop 2) 2 36455015 9583831 = false := by
  change scan hit4 (10323573 :: downCost.drop 3) 2 36455015 9583831 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 3) 2 36455015 9583831
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan hit4 (downCost.drop 2) 1 26676778 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan hit4 (downCost.drop 1) 2 36455015 9583831 = false := by
  change scan hit4 (9778237 :: downCost.drop 2) 2 36455015 9583831 = false
  exact scan_reassemble hit4 9778237 (downCost.drop 2) 2 36455015 9583831
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan hit4 (downCost.drop 0) 3 46038846 0 = false := by
  change scan hit4 (9583831 :: downCost.drop 1) 3 46038846 0 = false
  exact scan_reassemble hit4 9583831 (downCost.drop 1) 3 46038846 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 148631874 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 148631874 66282392 3 4 29685641 20243546 downCost upCost queries hit4 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := SparseExchangePoints.answer
