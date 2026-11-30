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
private theorem qBound : ∀ q ∈ queries, q ≤ 145648528+69265738 := by decide +kernel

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
private def hit5Block0 (q : ℕ) : Bool := (if q < 21345169 then (if q < 21239467 then (if q < 21157171 then (if q < 21122863 then (if q < 21103117 then (q == 21099444) else (if q < 21106980 then (q == 21103117) else (q == 21106980))) else (if q < 21141143 then (q == 21122863) else (if q < 21147900 then (q == 21141143) else (q == 21147900)))) else (if q < 21188620 then (if q < 21157897 then (q == 21157171) else (if q < 21161840 then (q == 21157897) else (q == 21161840))) else (if q < 21200567 then (q == 21188620) else (if q < 21210909 then (q == 21200567) else (q == 21210909))))) else (if q < 21281960 then (if q < 21266374 then (if q < 21256377 then (q == 21239467) else (if q < 21261795 then (q == 21256377) else (q == 21261795))) else (if q < 21274424 then (q == 21266374) else (if q < 21280595 then (q == 21274424) else (q == 21280595)))) else (if q < 21330932 then (if q < 21325471 then (q == 21281960) else (if q < 21326743 then (q == 21325471) else (q == 21326743))) else (if q < 21334300 then (q == 21330932) else (if q < 21336740 then (q == 21334300) else (q == 21336740)))))) else (if q < 21443304 then (if q < 21416220 then (if q < 21362781 then (if q < 21346531 then (q == 21345169) else (if q < 21355969 then (q == 21346531) else (q == 21355969))) else (if q < 21373727 then (q == 21362781) else (if q < 21385632 then (q == 21373727) else (q == 21385632)))) else (if q < 21433948 then (if q < 21416897 then (q == 21416220) else (if q < 21427781 then (q == 21416897) else (q == 21427781))) else (if q < 21440638 then (q == 21433948) else (if q < 21441773 then (q == 21440638) else (q == 21441773))))) else (if q < 21470274 then (if q < 21453646 then (if q < 21447395 then (q == 21443304) else (if q < 21449309 then (q == 21447395) else (q == 21449309))) else (if q < 21457392 then (q == 21453646) else (if q < 21465869 then (q == 21457392) else (q == 21465869)))) else (if q < 21525374 then (if q < 21490906 then (q == 21470274) else (if q < 21518119 then (q == 21490906) else (q == 21518119))) else (if q < 21533199 then (q == 21525374) else (if q < 21540365 then (q == 21533199) else (q == 21540365)))))))
private def hit5Block1 (q : ℕ) : Bool := (if q < 21726886 then (if q < 21623601 then (if q < 21574898 then (if q < 21560612 then (if q < 21552570 then (q == 21540735) else (if q < 21554757 then (q == 21552570) else (q == 21554757))) else (if q < 21568208 then (q == 21560612) else (if q < 21569937 then (q == 21568208) else (q == 21569937)))) else (if q < 21602761 then (if q < 21575575 then (q == 21574898) else (if q < 21584246 then (q == 21575575) else (q == 21584246))) else (if q < 21612771 then (q == 21602761) else (if q < 21622924 then (q == 21612771) else (q == 21622924))))) else (if q < 21665886 then (if q < 21644664 then (if q < 21626238 then (q == 21623601) else (if q < 21636235 then (q == 21626238) else (q == 21636235))) else (if q < 21644712 then (q == 21644664) else (if q < 21659634 then (q == 21644712) else (q == 21659634)))) else (if q < 21687507 then (if q < 21669749 then (q == 21665886) else (if q < 21683038 then (q == 21669749) else (q == 21683038))) else (if q < 21704197 then (q == 21687507) else (if q < 21716971 then (q == 21704197) else (q == 21716971)))))) else (if q < 21781175 then (if q < 21763089 then (if q < 21759226 then (if q < 21751690 then (q == 21726886) else (if q < 21757861 then (q == 21751690) else (q == 21757861))) else (if q < 21760498 then (q == 21759226) else (if q < 21761175 then (q == 21760498) else (q == 21761175)))) else (if q < 21771172 then (if q < 21769769 then (q == 21763089) else (if q < 21770495 then (q == 21769769) else (q == 21770495))) else (if q < 21774363 then (q == 21771172) else (if q < 21778972 then (q == 21774363) else (q == 21778972))))) else (if q < 21854515 then (if q < 21813280 then (if q < 21795984 then (q == 21781175) else (if q < 21804009 then (q == 21795984) else (q == 21804009))) else (if q < 21818312 then (q == 21813280) else (if q < 21838477 then (q == 21818312) else (q == 21838477)))) else (if q < 21867703 then (if q < 21860167 then (q == 21854515) else (if q < 21866338 then (q == 21860167) else (q == 21866338))) else (if q < 21882694 then (q == 21867703) else (if q < 21883371 then (q == 21882694) else (q == 21883371)))))))
private def hit5Block2 (q : ℕ) : Bool := (if q < 22126108 then (if q < 22013909 then (if q < 21922483 then (if q < 21912266 then (if q < 21895576 then (q == 21887449) else (if q < 21904706 then (q == 21895576) else (q == 21904706))) else (if q < 21912486 then (q == 21912266) else (if q < 21917904 then (q == 21912486) else (q == 21917904)))) else (if q < 21992375 then (if q < 21936704 then (q == 21922483) else (if q < 21987002 then (q == 21936704) else (q == 21987002))) else (if q < 22002640 then (q == 21992375) else (if q < 22003912 then (q == 22002640) else (q == 22003912))))) else (if q < 22057356 then (if q < 22029836 then (if q < 22017631 then (q == 22013909) else (if q < 22029495 then (q == 22017631) else (q == 22029495))) else (if q < 22042566 then (q == 22029836) else (if q < 22047203 then (q == 22042566) else (q == 22047203)))) else (if q < 22103504 then (if q < 22073006 then (q == 22057356) else (if q < 22078467 then (q == 22073006) else (q == 22078467))) else (if q < 22113501 then (q == 22103504) else (if q < 22117279 then (q == 22113501) else (q == 22117279)))))) else (if q < 22273250 then (if q < 22196844 then (if q < 22181483 then (if q < 22138313 then (q == 22126108) else (if q < 22174228 then (q == 22138313) else (q == 22174228))) else (if q < 22189308 then (q == 22181483) else (if q < 22196474 then (q == 22189308) else (q == 22196474)))) else (if q < 22226046 then (if q < 22208705 then (q == 22196844) else (if q < 22210866 then (q == 22208705) else (q == 22210866))) else (if q < 22236199 then (q == 22226046) else (if q < 22272909 then (q == 22236199) else (q == 22272909))))) else (if q < 22339147 then (if q < 22315743 then (if q < 22282714 then (q == 22273250) else (if q < 22302292 then (q == 22282714) else (q == 22302292))) else (if q < 22317126 then (q == 22315743) else (if q < 22330246 then (q == 22317126) else (q == 22330246)))) else (if q < 22371136 then (if q < 22360306 then (q == 22339147) else (if q < 22370459 then (q == 22360306) else (q == 22370459))) else (if q < 22373080 then (q == 22371136) else (if q < 22416774 then (q == 22373080) else (q == 22416774)))))))
private def hit5Block3 (q : ℕ) : Bool := (if q < 22644621 then (if q < 22521898 then (if q < 22464506 then (if q < 22452093 then (if q < 22430573 then (q == 22424220) else (if q < 22448230 then (q == 22430573) else (q == 22448230))) else (if q < 22453603 then (q == 22452093) else (if q < 22457694 then (q == 22453603) else (q == 22457694)))) else (if q < 22474421 then (if q < 22468783 then (q == 22464506) else (if q < 22469641 then (q == 22468783) else (q == 22469641))) else (if q < 22479983 then (q == 22474421) else (if q < 22495969 then (q == 22479983) else (q == 22495969))))) else (if q < 22607702 then (if q < 22551034 then (if q < 22522447 then (q == 22521898) else (if q < 22543498 then (q == 22522447) else (q == 22543498))) else (if q < 22551711 then (q == 22551034) else (if q < 22605088 then (q == 22551711) else (q == 22605088)))) else (if q < 22630229 then (if q < 22613873 then (q == 22607702) else (if q < 22615238 then (q == 22613873) else (q == 22615238))) else (if q < 22630906 then (q == 22630229) else (if q < 22643111 then (q == 22630906) else (q == 22643111)))))) else (if q < 22713465 then (if q < 22670018 then (if q < 22658749 then (if q < 22648484 then (q == 22644621) else (if q < 22654963 then (q == 22648484) else (q == 22654963))) else (if q < 22659801 then (q == 22658749) else (if q < 22660021 then (q == 22659801) else (q == 22660021)))) else (if q < 22695426 then (if q < 22672575 then (q == 22670018) else (if q < 22685971 then (q == 22672575) else (q == 22685971))) else (if q < 22698675 then (q == 22695426) else (if q < 22709712 then (q == 22698675) else (q == 22709712))))) else (if q < 22860951 then (if q < 22782217 then (if q < 22729877 then (q == 22713465) else (if q < 22780068 then (q == 22729877) else (q == 22780068))) else (if q < 22794448 then (q == 22782217) else (if q < 22807512 then (q == 22794448) else (q == 22807512)))) else (if q < 22885848 then (if q < 22864814 then (q == 22860951) else (if q < 22873643 then (q == 22864814) else (q == 22873643))) else (if q < 22888035 then (q == 22885848) else (if q < 22895312 then (q == 22888035) else (q == 22895312)))))))
private def hit5Block4 (q : ℕ) : Bool := (if q < 23198472 then (if q < 23030249 then (if q < 22973291 then (if q < 22938823 then (if q < 22913786 then (q == 22905309) else (if q < 22929018 then (q == 22913786) else (q == 22929018))) else (if q < 22958401 then (q == 22938823) else (if q < 22973235 then (q == 22958401) else (q == 22973235)))) else (if q < 22997301 then (if q < 22985466 then (q == 22973291) else (if q < 22986355 then (q == 22985466) else (q == 22986355))) else (if q < 23019629 then (q == 22997301) else (if q < 23023492 then (q == 23019629) else (q == 23023492))))) else (if q < 23088766 then (if q < 23070969 then (if q < 23039794 then (q == 23030249) else (if q < 23066878 then (q == 23039794) else (q == 23066878))) else (if q < 23072883 then (q == 23070969) else (if q < 23086682 then (q == 23072883) else (q == 23086682)))) else (if q < 23120615 then (if q < 23092581 then (q == 23088766) else (if q < 23113803 then (q == 23092581) else (q == 23113803))) else (if q < 23156773 then (q == 23120615) else (if q < 23164309 then (q == 23156773) else (q == 23164309)))))) else (if q < 23291033 then (if q < 23209092 then (if q < 23205229 then (if q < 23199607 then (q == 23198472) else (if q < 23201138 then (q == 23199607) else (q == 23201138))) else (if q < 23207143 then (q == 23205229) else (if q < 23207820 then (q == 23207143) else (q == 23207820)))) else (if q < 23227518 then (if q < 23215226 then (q == 23209092) else (if q < 23219089 then (q == 23215226) else (q == 23219089))) else (if q < 23229092 then (q == 23227518) else (if q < 23269982 then (q == 23229092) else (q == 23269982))))) else (if q < 23352623 then (if q < 23315620 then (if q < 23298569 then (q == 23291033) else (if q < 23299246 then (q == 23298569) else (q == 23299246))) else (if q < 23342080 then (q == 23315620) else (if q < 23351535 then (q == 23342080) else (q == 23351535)))) else (if q < 23394069 then (if q < 23365821 then (q == 23352623) else (if q < 23384072 then (q == 23365821) else (q == 23384072))) else (if q < 23402498 then (q == 23394069) else (if q < 23413298 then (q == 23402498) else (q == 23413298)))))))
private def hit5Block5 (q : ℕ) : Bool := (if q < 23634039 then (if q < 23520923 then (if q < 23485110 then (if q < 23450557 then (if q < 23434919 then (q == 23420110) else (if q < 23442961 then (q == 23434919) else (q == 23442961))) else (if q < 23457247 then (q == 23450557) else (if q < 23477412 then (q == 23457247) else (q == 23477412)))) else (if q < 23505273 then (if q < 23495120 then (q == 23485110) else (if q < 23499102 then (q == 23495120) else (q == 23499102))) else (if q < 23506638 then (q == 23505273) else (if q < 23517060 then (q == 23506638) else (q == 23517060))))) else (if q < 23548235 then (if q < 23529752 then (if q < 23526384 then (q == 23520923) else (if q < 23527603 then (q == 23526384) else (q == 23527603))) else (if q < 23541983 then (q == 23529752) else (if q < 23544144 then (q == 23541983) else (q == 23544144)))) else (if q < 23612349 then (if q < 23551421 then (q == 23548235) else (if q < 23561418 then (q == 23551421) else (q == 23561418))) else (if q < 23625537 then (q == 23612349) else (if q < 23629400 then (q == 23625537) else (q == 23629400)))))) else (if q < 23750209 then (if q < 23670100 then (if q < 23652844 then (if q < 23641575 then (q == 23634039) else (if q < 23642847 then (q == 23641575) else (q == 23642847))) else (if q < 23653410 then (q == 23652844) else (if q < 23661321 then (q == 23653410) else (q == 23661321)))) else (if q < 23720826 then (if q < 23675738 then (q == 23670100) else (if q < 23686358 then (q == 23675738) else (q == 23686358))) else (if q < 23727078 then (q == 23720826) else (if q < 23744836 then (q == 23727078) else (q == 23744836))))) else (if q < 23820418 then (if q < 23812882 then (if q < 23765043 then (q == 23750209) else (if q < 23784215 then (q == 23765043) else (q == 23784215))) else (if q < 23815190 then (q == 23812882) else (if q < 23819053 then (q == 23815190) else (q == 23819053)))) else (if q < 23871335 then (if q < 23836301 then (q == 23820418) else (if q < 23861338 then (q == 23836301) else (q == 23861338))) else (if q < 23896147 then (q == 23871335) else (if q < 23911844 then (q == 23896147) else (q == 23911844)))))))
private def hit5Block6 (q : ℕ) : Bool := (if q < 24227475 then (if q < 24091028 then (if q < 23994033 then (if q < 23955355 then (if q < 23947142 then (q == 23912185) else (if q < 23954678 then (q == 23947142) else (q == 23954678))) else (if q < 23969815 then (q == 23955355) else (if q < 23979812 then (q == 23969815) else (q == 23979812)))) else (if q < 24074960 then (if q < 24055619 then (q == 23994033) else (if q < 24063155 then (q == 24055619) else (q == 24063155))) else (if q < 24078823 then (q == 24074960) else (if q < 24087165 then (q == 24078823) else (q == 24087165))))) else (if q < 24113356 then (if q < 24099070 then (if q < 24092538 then (q == 24091028) else (if q < 24093215 then (q == 24092538) else (q == 24093215))) else (if q < 24106666 then (q == 24099070) else (if q < 24107718 then (q == 24106666) else (q == 24107718)))) else (if q < 24161382 then (if q < 24141219 then (q == 24113356) else (if q < 24160833 then (q == 24141219) else (q == 24160833))) else (if q < 24174608 then (q == 24161382) else (if q < 24198092 then (q == 24174608) else (q == 24198092)))))) else (if q < 24335952 then (if q < 24255429 then (if q < 24252808 then (if q < 24242655 then (q == 24227475) else (if q < 24246637 then (q == 24242655) else (q == 24246637))) else (if q < 24253803 then (q == 24252808) else (if q < 24254173 then (q == 24253803) else (q == 24254173)))) else (if q < 24308868 then (if q < 24297684 then (q == 24255429) else (if q < 24298956 then (q == 24297684) else (q == 24298956))) else (if q < 24308953 then (q == 24308868) else (if q < 24330579 then (q == 24308953) else (q == 24330579))))) else (if q < 24417635 then (if q < 24376935 then (if q < 24340043 then (q == 24335952) else (if q < 24373072 then (q == 24340043) else (q == 24373072))) else (if q < 24400945 then (q == 24376935) else (if q < 24406318 then (q == 24400945) else (q == 24406318)))) else (if q < 24433383 then (if q < 24421152 then (q == 24417635) else (if q < 24430409 then (q == 24421152) else (q == 24430409))) else (if q < 24467546 then (q == 24433383) else (if q < 24471299 then (q == 24467546) else (q == 24471299)))))))
private def hit5Block7 (q : ℕ) : Bool := (if q < 24854201 then (if q < 24705813 then (if q < 24579776 then (if q < 24531750 then (if q < 24512578 then (q == 24509422) else (if q < 24526970 then (q == 24512578) else (q == 24526970))) else (if q < 24537312 then (q == 24531750) else (if q < 24567953 then (q == 24537312) else (q == 24567953)))) else (if q < 24653146 then (if q < 24612226 then (q == 24579776) else (if q < 24643682 then (q == 24612226) else (q == 24643682))) else (if q < 24662417 then (q == 24653146) else (if q < 24663143 then (q == 24662417) else (q == 24663143))))) else (if q < 24810690 then (if q < 24731069 then (if q < 24717350 then (q == 24705813) else (if q < 24727347 then (q == 24717350) else (q == 24727347))) else (if q < 24743300 then (q == 24731069) else (if q < 24747163 then (q == 24743300) else (q == 24747163)))) else (if q < 24840073 then (if q < 24830717 then (q == 24810690) else (if q < 24839546 then (q == 24830717) else (q == 24839546))) else (if q < 24840750 then (q == 24840073) else (if q < 24850415 then (q == 24840750) else (q == 24850415)))))) else (if q < 25080821 then (if q < 24986688 then (if q < 24922143 then (if q < 24868027 then (q == 24854201) else (if q < 24908917 then (q == 24868027) else (q == 24908917))) else (if q < 24964977 then (q == 24922143) else (if q < 24971115 then (q == 24964977) else (q == 24971115)))) else (if q < 25002964 then (if q < 24992061 then (q == 24986688) else (if q < 24996152 then (q == 24992061) else (q == 24996152))) else (if q < 25056403 then (q == 25002964) else (if q < 25073454 then (q == 25056403) else (q == 25073454))))) else (if q < 25168687 then (if q < 25087578 then (if q < 25081956 then (q == 25080821) else (if q < 25083487 then (q == 25081956) else (q == 25083487))) else (if q < 25089492 then (q == 25087578) else (if q < 25123655 then (q == 25089492) else (q == 25123655)))) else (if q < 25180918 then (if q < 25171132 then (q == 25168687) else (if q < 25177944 then (q == 25171132) else (q == 25177944))) else (if q < 25183079 then (q == 25180918) else (if q < 25192753 then (q == 25183079) else (q == 25192753)))))))
private def hit5Block8 (q : ℕ) : Bool := (if q < 25535759 then (if q < 25319252 then (if q < 25268335 then (if q < 25263107 then (if q < 25215081 then (q == 25193421) else (if q < 25256936 then (q == 25215081) else (q == 25256936))) else (if q < 25264472 then (q == 25263107) else (if q < 25266421 then (q == 25264472) else (q == 25266421)))) else (if q < 25284847 then (if q < 25276418 then (q == 25268335) else (if q < 25284218 then (q == 25276418) else (q == 25284218))) else (if q < 25309255 then (q == 25284847) else (if q < 25318526 then (q == 25309255) else (q == 25318526))))) else (if q < 25409952 then (if q < 25399409 then (if q < 25327311 then (q == 25319252) else (if q < 25359761 then (q == 25327311) else (q == 25359761))) else (if q < 25400681 then (q == 25399409) else (if q < 25403272 then (q == 25400681) else (q == 25403272)))) else (if q < 25507886 then (if q < 25410678 then (q == 25409952) else (if q < 25423150 then (q == 25410678) else (q == 25423150))) else (if q < 25522877 then (q == 25507886) else (if q < 25535082 then (q == 25522877) else (q == 25535082)))))) else (if q < 25694554 then (if q < 25618747 then (if q < 25578252 then (if q < 25552449 then (q == 25535759) else (if q < 25558087 then (q == 25552449) else (q == 25558087))) else (if q < 25587081 then (q == 25578252) else (if q < 25608750 then (q == 25587081) else (q == 25608750)))) else (if q < 25669678 then (if q < 25627224 then (q == 25618747) else (if q < 25652261 then (q == 25627224) else (q == 25652261))) else (if q < 25670019 then (q == 25669678) else (if q < 25686729 then (q == 25670019) else (q == 25686729))))) else (if q < 25743687 then (if q < 25718650 then (if q < 25702090 then (q == 25694554) else (if q < 25712512 then (q == 25702090) else (q == 25712512))) else (if q < 25736930 then (q == 25718650) else (if q < 25739596 then (q == 25736930) else (q == 25739596)))) else (if q < 25778496 then (if q < 25745601 then (q == 25743687) else (if q < 25753684 then (q == 25745601) else (q == 25753684))) else (if q < 25820989 then (q == 25778496) else (if q < 25829491 then (q == 25820989) else (q == 25829491)))))))
private def hit5Block9 (q : ℕ) : Bool := (if q < 26165267 then (if q < 25979667 then (if q < 25919216 then (if q < 25871190 then (if q < 25848862 then (q == 25837027) else (if q < 25865552 then (q == 25848862) else (q == 25865552))) else (if q < 25876382 then (q == 25871190) else (if q < 25918667 then (q == 25876382) else (q == 25918667)))) else (if q < 25940956 then (if q < 25922530 then (q == 25919216) else (if q < 25932527 then (q == 25922530) else (q == 25932527))) else (if q < 25969514 then (q == 25940956) else (if q < 25974887 then (q == 25969514) else (q == 25974887))))) else (if q < 26056790 then (if q < 26012007 then (if q < 26004471 then (q == 25979667) else (if q < 26010642 then (q == 26004471) else (q == 26010642))) else (if q < 26015870 then (q == 26012007) else (if q < 26055518 then (q == 26015870) else (q == 26055518)))) else (if q < 26136152 then (if q < 26066061 then (q == 26056790) else (if q < 26066787 then (q == 26066061) else (q == 26066787))) else (if q < 26148357 then (q == 26136152) else (if q < 26163995 then (q == 26148357) else (q == 26163995)))))) else (if q < 26288667 then (if q < 26218711 then (if q < 26178986 then (if q < 26170685 then (q == 26165267) else (if q < 26175264 then (q == 26170685) else (q == 26175264))) else (if q < 26191217 then (q == 26178986) else (if q < 26208558 then (q == 26191217) else (q == 26208558)))) else (if q < 26282617 then (if q < 26255421 then (q == 26218711) else (if q < 26270412 then (q == 26255421) else (q == 26270412))) else (if q < 26283294 then (q == 26282617) else (if q < 26284804 then (q == 26283294) else (q == 26284804))))) else (if q < 26366282 then (if q < 26325787 then (if q < 26299984 then (q == 26288667) else (if q < 26312758 then (q == 26299984) else (q == 26312758))) else (if q < 26353648 then (q == 26325787) else (if q < 26356285 then (q == 26353648) else (q == 26356285)))) else (if q < 26399796 then (if q < 26370060 then (q == 26366282) else (if q < 26374759 then (q == 26370060) else (q == 26374759))) else (if q < 26434264 then (q == 26399796) else (if q < 26434605 then (q == 26434264) else (q == 26434605)))))))
private def hit5Block10 (q : ℕ) : Bool := (if q < 26955803 then (if q < 26712389 then (if q < 26568524 then (if q < 26526031 then (if q < 26478481 then (q == 26463647) else (if q < 26493136 then (q == 26478481) else (q == 26493136))) else (if q < 26532491 then (q == 26526031) else (if q < 26535495 then (q == 26532491) else (q == 26535495)))) else (if q < 26625861 then (if q < 26613418 then (q == 26568524) else (if q < 26625623 then (q == 26613418) else (q == 26625623))) else (if q < 26630996 then (q == 26625861) else (if q < 26666751 then (q == 26630996) else (q == 26666751))))) else (if q < 26804492 then (if q < 26732764 then (if q < 26713066 then (q == 26712389) else (if q < 26722422 then (q == 26713066) else (q == 26722422))) else (if q < 26775228 then (q == 26732764) else (if q < 26792261 then (q == 26775228) else (q == 26792261)))) else (if q < 26926521 then (if q < 26847326 then (q == 26804492) else (if q < 26911530 then (q == 26847326) else (q == 26911530))) else (if q < 26938752 then (q == 26926521) else (if q < 26940913 then (q == 26938752) else (q == 26940913)))))) else (if q < 27139285 then (if q < 27026169 then (if q < 26968867 then (if q < 26956093 then (q == 26955803) else (if q < 26966246 then (q == 26956093) else (q == 26966246))) else (if q < 27006004 then (q == 26968867) else (if q < 27022306 then (q == 27006004) else (q == 27022306)))) else (if q < 27053481 then (if q < 27034998 then (q == 27026169) else (if q < 27049390 then (q == 27034998) else (q == 27049390))) else (if q < 27060293 then (q == 27053481) else (if q < 27117595 then (q == 27060293) else (q == 27117595))))) else (if q < 27201601 then (if q < 27180984 then (if q < 27146821 then (q == 27139285) else (if q < 27166567 then (q == 27146821) else (q == 27166567))) else (if q < 27182140 then (q == 27180984) else (if q < 27191604 then (q == 27182140) else (q == 27191604)))) else (if q < 27325664 then (if q < 27226016 then (q == 27201601) else (if q < 27281758 then (q == 27226016) else (q == 27281758))) else (if q < 27366584 then (q == 27325664) else (if q < 27376581 then (q == 27366584) else (q == 27376581)))))))
private def hit5Block11 (q : ℕ) : Bool := (if q < 27802930 then (if q < 27716402 then (if q < 27503435 then (if q < 27452388 then (if q < 27388873 then (q == 27378531) else (if q < 27417431 then (q == 27388873) else (q == 27417431))) else (if q < 27459924 then (q == 27452388) else (if q < 27460601 then (q == 27459924) else (q == 27460601)))) else (if q < 27618602 then (if q < 27594861 then (q == 27503435) else (if q < 27611912 then (q == 27594861) else (q == 27611912))) else (if q < 27703338 then (q == 27618602) else (if q < 27709590 then (q == 27703338) else (q == 27709590))))) else (if q < 27769841 then (if q < 27732721 then (if q < 27727348 then (q == 27716402) else (if q < 27731211 then (q == 27727348) else (q == 27731211))) else (if q < 27747901 then (q == 27732721) else (if q < 27753539 then (q == 27747901) else (q == 27753539)))) else (if q < 27796925 then (if q < 27773704 then (q == 27769841) else (if q < 27795394 then (q == 27773704) else (q == 27795394))) else (if q < 27801016 then (q == 27796925) else (if q < 27801565 then (q == 27801016) else (q == 27801565)))))) else (if q < 27976545 then (if q < 27894356 then (if q < 27822676 then (if q < 27804202 then (q == 27802930) else (if q < 27814199 then (q == 27804202) else (q == 27814199))) else (if q < 27847713 then (q == 27822676) else (if q < 27886820 then (q == 27847713) else (q == 27886820)))) else (if q < 27937867 then (if q < 27906191 then (q == 27894356) else (if q < 27928519 then (q == 27906191) else (q == 27928519))) else (if q < 27939139 then (q == 27937867) else (if q < 27949136 then (q == 27939139) else (q == 27949136))))) else (if q < 28124116 then (if q < 28073540 then (if q < 28061335 then (q == 27976545) else (if q < 28073199 then (q == 28061335) else (q == 28073199))) else (if q < 28114119 then (q == 28073540) else (if q < 28116710 then (q == 28114119) else (q == 28116710)))) else (if q < 28208136 then (if q < 28164966 then (q == 28124116) else (if q < 28207459 then (q == 28164966) else (q == 28207459))) else (if q < 28236315 then (q == 28208136) else (if q < 28250970 then (q == 28236315) else (q == 28250970)))))))
private def hit5Block12 (q : ℕ) : Bool := (if q < 28983850 then (if q < 28549100 then (if q < 28450873 then (if q < 28388830 then (if q < 28359447 then (q == 28345996) else (if q < 28383457 then (q == 28359447) else (q == 28383457))) else (if q < 28404010 then (q == 28388830) else (if q < 28414163 then (q == 28404010) else (q == 28414163)))) else (if q < 28491934 then (if q < 28457125 then (q == 28450873) else (if q < 28480256 then (q == 28457125) else (q == 28480256))) else (if q < 28508210 then (q == 28491934) else (if q < 28542929 then (q == 28508210) else (q == 28542929))))) else (if q < 28729675 then (if q < 28673933 then (if q < 28550465 then (q == 28549100) else (if q < 28594738 then (q == 28550465) else (q == 28594738))) else (if q < 28688325 then (q == 28673933) else (if q < 28724080 then (q == 28688325) else (q == 28724080)))) else (if q < 28823262 then (if q < 28808870 then (q == 28729675) else (if q < 28821075 then (q == 28808870) else (q == 28821075))) else (if q < 28904655 then (q == 28823262) else (if q < 28908518 then (q == 28904655) else (q == 28908518)))))) else (if q < 29250847 then (if q < 29164319 then (if q < 29083498 then (if q < 29002105 then (q == 28983850) else (if q < 29063333 then (q == 29002105) else (q == 29063333))) else (if q < 29106982 then (q == 29083498) else (if q < 29136365 then (q == 29106982) else (q == 29136365)))) else (if q < 29239469 then (if q < 29175265 then (q == 29164319) else (if q < 29217758 then (q == 29175265) else (q == 29217758))) else (if q < 29244842 then (q == 29239469) else (if q < 29248933 then (q == 29244842) else (q == 29248933))))) else (if q < 29435860 then (if q < 29342273 then (if q < 29258930 then (q == 29250847) else (if q < 29334737 then (q == 29258930) else (q == 29334737))) else (if q < 29376436 then (q == 29342273) else (if q < 29385784 then (q == 29376436) else (q == 29385784)))) else (if q < 29560764 then (if q < 29446202 then (q == 29435860) else (if q < 29477210 then (q == 29446202) else (q == 29477210))) else (if q < 29562036 then (q == 29560764) else (if q < 29572033 then (q == 29562036) else (q == 29572033)))))))
private def hit5Block13 (q : ℕ) : Bool := (if q < 30308299 then (if q < 29922800 then (if q < 29831033 then (if q < 29719442 then (if q < 29656053 then (q == 29652190) else (if q < 29669241 then (q == 29656053) else (q == 29669241))) else (if q < 29788540 then (q == 29719442) else (if q < 29810868 then (q == 29788540) else (q == 29810868)))) else (if q < 29880005 then (if q < 29831374 then (q == 29831033) else (if q < 29858894 then (q == 29831374) else (q == 29858894))) else (if q < 29905042 then (q == 29880005) else (if q < 29915039 then (q == 29905042) else (q == 29915039))))) else (if q < 30118664 then (if q < 29998382 then (if q < 29990846 then (q == 29922800) else (if q < 29996468 then (q == 29990846) else (q == 29996468))) else (if q < 30006465 then (q == 29998382) else (if q < 30089808 then (q == 30006465) else (q == 30089808)))) else (if q < 30171997 then (if q < 30130869 then (q == 30118664) else (if q < 30133319 then (q == 30130869) else (q == 30133319))) else (if q < 30265806 then (q == 30171997) else (if q < 30271179 then (q == 30265806) else (q == 30271179)))))) else (if q < 30662574 then (if q < 30461339 then (if q < 30431767 then (if q < 30352572 then (q == 30308299) else (if q < 30416776 then (q == 30352572) else (q == 30416776))) else (if q < 30444649 then (q == 30431767) else (if q < 30446159 then (q == 30444649) else (q == 30446159)))) else (if q < 30578909 then (if q < 30466977 then (q == 30461339) else (if q < 30515003 then (q == 30466977) else (q == 30515003))) else (if q < 30606429 then (q == 30578909) else (if q < 30652577 then (q == 30606429) else (q == 30652577))))) else (if q < 30878404 then (if q < 30774773 then (if q < 30687386 then (q == 30662574) else (if q < 30745917 then (q == 30687386) else (q == 30745917))) else (if q < 30787004 then (q == 30774773) else (if q < 30866199 then (q == 30787004) else (q == 30866199)))) else (if q < 31008681 then (if q < 30883777 then (q == 30878404) else (if q < 30965847 then (q == 30883777) else (q == 30965847))) else (if q < 31018714 then (q == 31008681) else (if q < 31100107 then (q == 31018714) else (q == 31100107)))))))
private def hit5Block14 (q : ℕ) : Bool := (if q < 32100494 then (if q < 31713382 then (if q < 31443113 then (if q < 31258785 then (if q < 31193694 then (q == 31164311) else (if q < 31221648 then (q == 31193694) else (q == 31221648))) else (if q < 31262538 then (q == 31258785) else (if q < 31308176 then (q == 31262538) else (q == 31308176)))) else (if q < 31522308 then (if q < 31444385 then (q == 31443113) else (if q < 31454382 then (q == 31444385) else (q == 31454382))) else (if q < 31534539 then (q == 31522308) else (if q < 31621956 then (q == 31534539) else (q == 31621956))))) else (if q < 31914894 then (if q < 31847642 then (if q < 31713723 then (q == 31713382) else (if q < 31756216 then (q == 31713723) else (q == 31756216))) else (if q < 31864693 then (q == 31847642) else (if q < 31888703 then (q == 31864693) else (q == 31888703)))) else (if q < 32054346 then (if q < 31962371 then (q == 31914894) else (if q < 32048175 then (q == 31962371) else (q == 32048175))) else (if q < 32055711 then (q == 32054346) else (if q < 32099222 then (q == 32055711) else (q == 32099222)))))) else (if q < 32710455 then (if q < 32369491 then (if q < 32314116 then (if q < 32110491 then (q == 32100494) else (if q < 32190648 then (q == 32110491) else (q == 32190648))) else (if q < 32326321 then (q == 32314116) else (if q < 32328508 then (q == 32326321) else (q == 32328508)))) else (if q < 32612228 then (if q < 32461258 then (q == 32369491) else (if q < 32503751 then (q == 32461258) else (q == 32503751))) else (if q < 32636238 then (q == 32612228) else (if q < 32641611 then (q == 32636238) else (q == 32641611))))) else (if q < 32984617 then (if q < 32891030 then (if q < 32803246 then (q == 32710455) else (if q < 32846757 then (q == 32803246) else (q == 32846757))) else (if q < 32970225 then (q == 32891030) else (if q < 32982456 then (q == 32970225) else (q == 32982456)))) else (if q < 33503628 then (if q < 33066010 then (q == 32984617) else (if q < 33076043 then (q == 33066010) else (q == 33076043))) else (if q < 33638565 then (q == 33503628) else (if q < 33732152 then (q == 33638565) else (q == 33732152)))))))
private def hit5Block15 (q : ℕ) : Bool := (if q < 35180069 then (if q < 34386100 then (if q < 34157823 then (if q < 33972223 then (if q < 33813545 then (q == 33771052) else (q == 33813545)) else (if q < 34084155 then (q == 33972223) else (q == 34084155))) else (if q < 34251163 then (if q < 34167820 then (q == 34157823) else (q == 34167820)) else (if q < 34294674 then (q == 34251163) else (q == 34294674)))) else (if q < 34561080 then (if q < 34518587 then (if q < 34427161 then (q == 34386100) else (q == 34427161)) else (if q < 34523960 then (q == 34518587) else (q == 34523960))) else (if q < 34948359 then (if q < 34767784 then (q == 34561080) else (q == 34767784)) else (if q < 35027554 then (q == 34948359) else (if q < 35174696 then (q == 35027554) else (q == 35174696)))))) else (if q < 37099538 then (if q < 35966504 then (if q < 35604468 then (if q < 35261462 then (q == 35180069) else (q == 35261462)) else (if q < 35695894 then (q == 35604468) else (q == 35695894))) else (if q < 36352003 then (if q < 36008997 then (q == 35966504) else (q == 36008997)) else (if q < 36443429 then (q == 36352003) else (if q < 36622613 then (q == 36443429) else (q == 36622613))))) else (if q < 37891346 then (if q < 37237398 then (if q < 37143811 then (q == 37099538) else (q == 37143811)) else (if q < 37799920 then (q == 37237398) else (q == 37799920))) else (if q < 38679942 then (if q < 38547455 then (q == 37891346) else (q == 38547455)) else (if q < 39857249 then (q == 38679942) else (if q < 40604784 then (q == 39857249) else (q == 40604784)))))))
private def hit5 (q : ℕ) : Bool := (if q < 25193421 then (if q < 22905309 then (if q < 21887449 then (if q < 21540735 then hit5Block0 q else hit5Block1 q) else (if q < 22424220 then hit5Block2 q else hit5Block3 q)) else (if q < 23912185 then (if q < 23420110 then hit5Block4 q else hit5Block5 q) else (if q < 24509422 then hit5Block6 q else hit5Block7 q))) else (if q < 28345996 then (if q < 26463647 then (if q < 25837027 then hit5Block8 q else hit5Block9 q) else (if q < 27378531 then hit5Block10 q else hit5Block11 q)) else (if q < 31164311 then (if q < 29652190 then hit5Block12 q else hit5Block13 q) else (if q < 33771052 then hit5Block14 q else hit5Block15 q))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 145648528 21098794 hit5) (upCost.drop 0) 5 48166944 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan hit5 (downCost.drop 14) 3 40604784 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan hit5 (downCost.drop 14) 2 28104361 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan hit5 (downCost.drop 13) 3 40604784 0 = false := by
  change scan hit5 (12500423 :: downCost.drop 14) 3 40604784 0 = false
  exact scan_reassemble hit5 12500423 (downCost.drop 14) 3 40604784 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan hit5 (downCost.drop 13) 2 28602625 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan hit5 (downCost.drop 12) 3 40604784 0 = false := by
  change scan hit5 (12002159 :: downCost.drop 13) 3 40604784 0 = false
  exact scan_reassemble hit5 12002159 (downCost.drop 13) 3 40604784 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan hit5 (downCost.drop 12) 2 28715130 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan hit5 (downCost.drop 11) 3 40604784 0 = false := by
  change scan hit5 (11889654 :: downCost.drop 12) 3 40604784 0 = false
  exact scan_reassemble hit5 11889654 (downCost.drop 12) 3 40604784 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan hit5 (downCost.drop 11) 2 29080495 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan hit5 (downCost.drop 10) 3 40604784 0 = false := by
  change scan hit5 (11524289 :: downCost.drop 11) 3 40604784 0 = false
  exact scan_reassemble hit5 11524289 (downCost.drop 11) 3 40604784 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan hit5 (downCost.drop 10) 2 29490239 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan hit5 (downCost.drop 9) 3 40604784 0 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 3 40604784 0 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 3 40604784 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan hit5 (downCost.drop 10) 2 29789758 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan hit5 (downCost.drop 10) 1 18675213 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan hit5 (downCost.drop 9) 2 29789758 10815026 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 29789758 10815026 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 29789758 10815026
    (by decide) (by decide) down5Chunk11 down5Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan hit5 (downCost.drop 8) 3 40604784 0 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 3 40604784 0 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 3 40604784 0
    (by decide) (by decide) down5Chunk10 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan hit5 (downCost.drop 10) 2 30281211 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan hit5 (downCost.drop 10) 1 19166666 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan hit5 (downCost.drop 9) 2 30281211 10323573 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 30281211 10323573 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 30281211 10323573
    (by decide) (by decide) down5Chunk15 down5Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan hit5 (downCost.drop 9) 1 19466185 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan hit5 (downCost.drop 8) 2 30281211 10323573 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 30281211 10323573 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 30281211 10323573
    (by decide) (by decide) down5Chunk17 down5Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan hit5 (downCost.drop 7) 3 40604784 0 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 3 40604784 0 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 3 40604784 0
    (by decide) (by decide) down5Chunk14 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan hit5 (downCost.drop 10) 2 30826547 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan hit5 (downCost.drop 10) 1 19712002 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan hit5 (downCost.drop 9) 2 30826547 9778237 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 30826547 9778237 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 30826547 9778237
    (by decide) (by decide) down5Chunk21 down5Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan hit5 (downCost.drop 9) 1 20011521 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan hit5 (downCost.drop 8) 2 30826547 9778237 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 30826547 9778237 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 30826547 9778237
    (by decide) (by decide) down5Chunk23 down5Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan hit5 (downCost.drop 8) 1 20502974 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan hit5 (downCost.drop 7) 2 30826547 9778237 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 30826547 9778237 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 30826547 9778237
    (by decide) (by decide) down5Chunk25 down5Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan hit5 (downCost.drop 6) 3 40604784 0 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 3 40604784 0 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 3 40604784 0
    (by decide) (by decide) down5Chunk20 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan hit5 (downCost.drop 10) 2 31020953 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan hit5 (downCost.drop 10) 1 19906408 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan hit5 (downCost.drop 9) 2 31020953 9583831 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 31020953 9583831 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 31020953 9583831
    (by decide) (by decide) down5Chunk29 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan hit5 (downCost.drop 9) 1 20205927 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan hit5 (downCost.drop 8) 2 31020953 9583831 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 31020953 9583831 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 31020953 9583831
    (by decide) (by decide) down5Chunk31 down5Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan hit5 (downCost.drop 8) 1 20697380 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan hit5 (downCost.drop 7) 2 31020953 9583831 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 31020953 9583831 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 31020953 9583831
    (by decide) (by decide) down5Chunk33 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan hit5 (downCost.drop 7) 1 21242716 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan hit5 (downCost.drop 6) 2 31020953 9583831 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 31020953 9583831 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 31020953 9583831
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan hit5 (downCost.drop 5) 3 40604784 0 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 3 40604784 0 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 3 40604784 0
    (by decide) (by decide) down5Chunk28 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan hit5 (downCost.drop 10) 2 32094204 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan hit5 (downCost.drop 10) 1 20979659 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan hit5 (downCost.drop 9) 2 32094204 8510580 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 32094204 8510580 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 32094204 8510580
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan hit5 (downCost.drop 9) 1 21279178 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan hit5 (downCost.drop 8) 2 32094204 8510580 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 32094204 8510580 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 32094204 8510580
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan hit5 (downCost.drop 8) 1 21770631 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan hit5 (downCost.drop 7) 2 32094204 8510580 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 32094204 8510580 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 32094204 8510580
    (by decide) (by decide) down5Chunk43 down5Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan hit5 (downCost.drop 7) 1 22315967 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan hit5 (downCost.drop 6) 2 32094204 8510580 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 32094204 8510580 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 32094204 8510580
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan hit5 (downCost.drop 6) 1 22510373 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan hit5 (downCost.drop 5) 2 32094204 8510580 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 32094204 8510580 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 32094204 8510580
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan hit5 (downCost.drop 4) 3 40604784 0 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 3 40604784 0 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 3 40604784 0
    (by decide) (by decide) down5Chunk38 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan hit5 (downCost.drop 10) 2 32330140 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan hit5 (downCost.drop 10) 1 21215595 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan hit5 (downCost.drop 9) 2 32330140 8274644 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 32330140 8274644 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 32330140 8274644
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan hit5 (downCost.drop 9) 1 21515114 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan hit5 (downCost.drop 8) 2 32330140 8274644 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 32330140 8274644 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 32330140 8274644
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan hit5 (downCost.drop 8) 1 22006567 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan hit5 (downCost.drop 7) 2 32330140 8274644 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 32330140 8274644 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 32330140 8274644
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan hit5 (downCost.drop 7) 1 22551903 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan hit5 (downCost.drop 6) 2 32330140 8274644 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 32330140 8274644 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 32330140 8274644
    (by decide) (by decide) down5Chunk57 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan hit5 (downCost.drop 6) 1 22746309 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan hit5 (downCost.drop 5) 2 32330140 8274644 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 32330140 8274644 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 32330140 8274644
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan hit5 (downCost.drop 5) 1 23819560 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan hit5 (downCost.drop 4) 2 32330140 8274644 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 2 32330140 8274644 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 2 32330140 8274644
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan hit5 (downCost.drop 3) 3 40604784 0 = false := by
  change scan hit5 (8274644 :: downCost.drop 4) 3 40604784 0 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 4) 3 40604784 0
    (by decide) (by decide) down5Chunk50 down5Chunk63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan hit5 (downCost.drop 10) 2 32824517 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan hit5 (downCost.drop 10) 1 21709972 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan hit5 (downCost.drop 9) 2 32824517 7780267 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 32824517 7780267 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 32824517 7780267
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan hit5 (downCost.drop 9) 1 22009491 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan hit5 (downCost.drop 8) 2 32824517 7780267 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 32824517 7780267 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 32824517 7780267
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan hit5 (downCost.drop 8) 1 22500944 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan hit5 (downCost.drop 7) 2 32824517 7780267 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 32824517 7780267 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 32824517 7780267
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan hit5 (downCost.drop 7) 1 23046280 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan hit5 (downCost.drop 6) 2 32824517 7780267 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 32824517 7780267 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 32824517 7780267
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan hit5 (downCost.drop 6) 1 23240686 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan hit5 (downCost.drop 5) 2 32824517 7780267 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 32824517 7780267 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 32824517 7780267
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan hit5 (downCost.drop 5) 1 24313937 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan hit5 (downCost.drop 4) 2 32824517 7780267 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 2 32824517 7780267 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 2 32824517 7780267
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan hit5 (downCost.drop 4) 1 24549873 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan hit5 (downCost.drop 3) 2 32824517 7780267 = false := by
  change scan hit5 (8274644 :: downCost.drop 4) 2 32824517 7780267 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 4) 2 32824517 7780267
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan hit5 (downCost.drop 2) 3 40604784 0 = false := by
  change scan hit5 (7780267 :: downCost.drop 3) 3 40604784 0 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 3) 3 40604784 0
    (by decide) (by decide) down5Chunk64 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan hit5 (downCost.drop 10) 2 33083270 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan hit5 (downCost.drop 10) 1 21968725 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan hit5 (downCost.drop 9) 2 33083270 7521514 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 33083270 7521514 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 33083270 7521514
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan hit5 (downCost.drop 9) 1 22268244 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan hit5 (downCost.drop 8) 2 33083270 7521514 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 33083270 7521514 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 33083270 7521514
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan hit5 (downCost.drop 8) 1 22759697 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan hit5 (downCost.drop 7) 2 33083270 7521514 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 33083270 7521514 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 33083270 7521514
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan hit5 (downCost.drop 7) 1 23305033 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan hit5 (downCost.drop 6) 2 33083270 7521514 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 33083270 7521514 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 33083270 7521514
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan hit5 (downCost.drop 6) 1 23499439 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan hit5 (downCost.drop 5) 2 33083270 7521514 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 33083270 7521514 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 33083270 7521514
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan hit5 (downCost.drop 5) 1 24572690 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan hit5 (downCost.drop 4) 2 33083270 7521514 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 2 33083270 7521514 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 2 33083270 7521514
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan hit5 (downCost.drop 4) 1 24808626 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan hit5 (downCost.drop 3) 2 33083270 7521514 = false := by
  change scan hit5 (8274644 :: downCost.drop 4) 2 33083270 7521514 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 4) 2 33083270 7521514
    (by decide) (by decide) down5Chunk93 down5Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan hit5 (downCost.drop 3) 1 25303003 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan hit5 (downCost.drop 2) 2 33083270 7521514 = false := by
  change scan hit5 (7780267 :: downCost.drop 3) 2 33083270 7521514 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 3) 2 33083270 7521514
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan hit5 (downCost.drop 1) 3 40604784 0 = false := by
  change scan hit5 (7521514 :: downCost.drop 2) 3 40604784 0 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 2) 3 40604784 0
    (by decide) (by decide) down5Chunk80 down5Chunk97

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan hit5 (downCost.drop 10) 2 34807771 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan hit5 (downCost.drop 10) 1 23693226 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan hit5 (downCost.drop 9) 2 34807771 5797013 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 34807771 5797013 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 34807771 5797013
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan hit5 (downCost.drop 9) 1 23992745 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan hit5 (downCost.drop 8) 2 34807771 5797013 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 34807771 5797013 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 34807771 5797013
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan hit5 (downCost.drop 8) 1 24484198 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan hit5 (downCost.drop 7) 2 34807771 5797013 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 34807771 5797013 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 34807771 5797013
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan hit5 (downCost.drop 7) 1 25029534 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan hit5 (downCost.drop 6) 2 34807771 5797013 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 34807771 5797013 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 34807771 5797013
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan hit5 (downCost.drop 6) 1 25223940 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan hit5 (downCost.drop 5) 2 34807771 5797013 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 34807771 5797013 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 34807771 5797013
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan hit5 (downCost.drop 5) 1 26297191 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan hit5 (downCost.drop 4) 2 34807771 5797013 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 2 34807771 5797013 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 2 34807771 5797013
    (by decide) (by decide) down5Chunk109 down5Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan hit5 (downCost.drop 4) 1 26533127 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan hit5 (downCost.drop 3) 2 34807771 5797013 = false := by
  change scan hit5 (8274644 :: downCost.drop 4) 2 34807771 5797013 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 4) 2 34807771 5797013
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan hit5 (downCost.drop 3) 1 27027504 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan hit5 (downCost.drop 2) 2 34807771 5797013 = false := by
  change scan hit5 (7780267 :: downCost.drop 3) 2 34807771 5797013 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 3) 2 34807771 5797013
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan hit5 (downCost.drop 2) 1 27286257 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan hit5 (downCost.drop 1) 2 34807771 5797013 = false := by
  change scan hit5 (7521514 :: downCost.drop 2) 2 34807771 5797013 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 2) 2 34807771 5797013
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan hit5 (downCost.drop 0) 3 40604784 0 = false := by
  change scan hit5 (5797013 :: downCost.drop 1) 3 40604784 0 = false
  exact scan_reassemble hit5 5797013 (downCost.drop 1) 3 40604784 0
    (by decide) (by decide) down5Chunk98 down5Chunk117

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 145648528 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 145648528 69265738 3 5 21098794 28660954 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([5797013,7521514,7780267] : List ℕ).toFinset downCost.toFinset 3 7780267 21098794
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := SparseExchangePoints.answer
