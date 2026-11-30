import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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


private def downCost : List ℕ := [8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 148395938+66518328 := by decide +kernel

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
private def hit4Block0 (q : ℕ) : Bool := (if q < 28138781 then (if q < 28040457 then (if q < 27971086 then (if q < 27909201 then (if q < 27899737 then (q == 27878703) else (if q < 27906197 then (q == 27899737) else (q == 27906197))) else (if q < 27942230 then (q == 27909201) else (if q < 27942907 then (q == 27942230) else (q == 27942907)))) else (if q < 27987124 then (if q < 27972290 then (q == 27971086) else (if q < 27985741 then (q == 27972290) else (q == 27985741))) else (if q < 27999567 then (q == 27987124) else (if q < 28000244 then (q == 27999567) else (q == 28000244))))) else (if q < 28102655 then (if q < 28086772 then (if q < 28053683 then (q == 28040457) else (if q < 28080767 then (q == 28053683) else (q == 28080767))) else (if q < 28094218 then (q == 28086772) else (if q < 28100571 then (q == 28094218) else (q == 28100571)))) else (if q < 28123601 then (if q < 28106470 then (q == 28102655) else (if q < 28118228 then (q == 28106470) else (q == 28118228))) else (if q < 28127692 then (q == 28123601) else (if q < 28134504 then (q == 28127692) else (q == 28134504)))))) else (if q < 28283871 then (if q < 28213496 then (if q < 28178198 then (if q < 28148934 then (q == 28138781) else (if q < 28165967 then (q == 28148934) else (q == 28165967))) else (if q < 28191896 then (q == 28178198) else (if q < 28212361 then (q == 28191896) else (q == 28212361)))) else (if q < 28221032 then (if q < 28215027 then (q == 28213496) else (if q < 28219118 then (q == 28215027) else (q == 28219118))) else (if q < 28242981 then (q == 28221032) else (if q < 28277700 then (q == 28242981) else (q == 28277700))))) else (if q < 28329509 then (if q < 28312458 then (if q < 28285236 then (q == 28283871) else (if q < 28300227 then (q == 28285236) else (q == 28300227))) else (if q < 28314619 then (q == 28312458) else (if q < 28324961 then (q == 28314619) else (q == 28324961)))) else (if q < 28365424 then (if q < 28329799 then (q == 28329509) else (if q < 28342573 then (q == 28329799) else (q == 28342573))) else (if q < 28379710 then (q == 28365424) else (if q < 28396012 then (q == 28379710) else (q == 28396012)))))))
private def hit4Block1 (q : ℕ) : Bool := (if q < 28639426 then (if q < 28512991 then (if q < 28427187 then (if q < 28408704 then (if q < 28399875 then (q == 28397961) else (if q < 28407958 then (q == 28399875) else (q == 28407958))) else (if q < 28416387 then (q == 28408704) else (if q < 28423096 then (q == 28416387) else (q == 28423096)))) else (if q < 28458851 then (if q < 28433999 then (q == 28427187) else (if q < 28450066 then (q == 28433999) else (q == 28450066))) else (if q < 28464446 then (q == 28458851) else (if q < 28491301 then (q == 28464446) else (q == 28491301))))) else (if q < 28543641 then (if q < 28534812 then (if q < 28520527 then (q == 28512991) else (if q < 28530949 then (q == 28520527) else (q == 28530949))) else (if q < 28540273 then (q == 28534812) else (if q < 28541492 then (q == 28540273) else (q == 28541492)))) else (if q < 28558033 then (if q < 28554690 then (q == 28543641) else (if q < 28555846 then (q == 28554690) else (q == 28555846))) else (if q < 28565310 then (q == 28558033) else (if q < 28575307 then (q == 28565310) else (q == 28575307)))))) else (if q < 28758764 then (if q < 28709792 then (if q < 28667299 then (if q < 28643289 then (q == 28639426) else (if q < 28655464 then (q == 28643289) else (q == 28655464))) else (if q < 28683989 then (q == 28667299) else (if q < 28689627 then (q == 28683989) else (q == 28689627)))) else (if q < 28740290 then (if q < 28718621 then (q == 28709792) else (if q < 28736876 then (q == 28718621) else (q == 28736876))) else (if q < 28740967 then (q == 28740290) else (if q < 28750287 then (q == 28740967) else (q == 28750287))))) else (if q < 28826771 then (if q < 28798104 then (if q < 28762579 then (q == 28758764) else (if q < 28783801 then (q == 28762579) else (q == 28783801))) else (if q < 28818269 then (q == 28798104) else (if q < 28826094 then (q == 28818269) else (q == 28826094)))) else (if q < 28850190 then (if q < 28833630 then (q == 28826771) else (if q < 28834307 then (q == 28833630) else (q == 28834307))) else (if q < 28868470 then (q == 28850190) else (if q < 28871136 then (q == 28868470) else (q == 28871136)))))))
private def hit4Block2 (q : ℕ) : Bool := (if q < 29120555 then (if q < 29054070 then (if q < 28961031 then (if q < 28899090 then (if q < 28877141 then (q == 28875227) else (if q < 28885224 then (q == 28877141) else (q == 28885224))) else (if q < 28910036 then (q == 28899090) else (if q < 28952529 then (q == 28910036) else (q == 28952529)))) else (if q < 28985618 then (if q < 28968567 then (q == 28961031) else (if q < 28983704 then (q == 28968567) else (q == 28983704))) else (if q < 28993701 then (q == 28985618) else (if q < 29007922 then (q == 28993701) else (q == 29007922))))) else (if q < 29090108 then (if q < 29072496 then (if q < 29064067 then (q == 29054070) else (if q < 29069508 then (q == 29064067) else (q == 29069508))) else (if q < 29077044 then (q == 29072496) else (if q < 29083296 then (q == 29077044) else (q == 29083296)))) else (if q < 29106427 then (if q < 29101054 then (q == 29090108) else (if q < 29104917 then (q == 29101054) else (q == 29104917))) else (if q < 29111207 then (q == 29106427) else (if q < 29112959 then (q == 29111207) else (q == 29112959)))))) else (if q < 29196382 then (if q < 29169100 then (if q < 29143547 then (if q < 29121607 then (q == 29120555) else (if q < 29127245 then (q == 29121607) else (q == 29127245))) else (if q < 29147410 then (q == 29143547) else (if q < 29155108 then (q == 29147410) else (q == 29155108)))) else (if q < 29175271 then (if q < 29170631 then (q == 29169100) else (if q < 29174722 then (q == 29170631) else (q == 29174722))) else (if q < 29176636 then (q == 29175271) else (if q < 29180973 then (q == 29176636) else (q == 29180973))))) else (if q < 29268062 then (if q < 29221419 then (if q < 29197601 then (q == 29196382) else (if q < 29211981 then (q == 29197601) else (q == 29211981))) else (if q < 29260526 then (q == 29221419) else (if q < 29267692 then (q == 29260526) else (q == 29267692)))) else (if q < 29296807 then (if q < 29279897 then (q == 29268062) else (if q < 29295535 then (q == 29279897) else (q == 29295535))) else (if q < 29302225 then (q == 29296807) else (if q < 29306804 then (q == 29302225) else (q == 29306804)))))))
private def hit4Block3 (q : ℕ) : Bool := (if q < 29593665 then (if q < 29454213 then (if q < 29390824 then (if q < 29340098 then (if q < 29312845 then (q == 29311573) else (if q < 29322842 then (q == 29312845) else (q == 29322842))) else (if q < 29350251 then (q == 29340098) else (if q < 29386961 then (q == 29350251) else (q == 29386961)))) else (if q < 29431524 then (if q < 29414834 then (q == 29390824) else (if q < 29420207 then (q == 29414834) else (q == 29420207))) else (if q < 29435041 then (q == 29431524) else (if q < 29444298 then (q == 29435041) else (q == 29444298))))) else (if q < 29523311 then (if q < 29490416 then (if q < 29485188 then (q == 29454213) else (if q < 29487825 then (q == 29485188) else (q == 29487825))) else (if q < 29497822 then (q == 29490416) else (if q < 29506299 then (q == 29497822) else (q == 29506299)))) else (if q < 29565804 then (if q < 29531336 then (q == 29523311) else (if q < 29545639 then (q == 29531336) else (q == 29545639))) else (if q < 29566145 then (q == 29565804) else (if q < 29581842 then (q == 29566145) else (q == 29581842)))))) else (if q < 29733153 then (if q < 29657571 then (if q < 29624676 then (if q < 29610021 then (q == 29593665) else (if q < 29614776 then (q == 29610021) else (q == 29614776))) else (if q < 29639813 then (q == 29624676) else (if q < 29649810 then (q == 29639813) else (q == 29649810)))) else (if q < 29719702 then (if q < 29664031 then (q == 29657571) else (if q < 29667035 then (q == 29664031) else (q == 29667035))) else (if q < 29725617 then (q == 29719702) else (if q < 29731239 then (q == 29725617) else (q == 29731239))))) else (if q < 29824579 then (if q < 29757163 then (if q < 29741236 then (q == 29733153) else (if q < 29744958 then (q == 29741236) else (q == 29744958))) else (if q < 29762536 then (q == 29757163) else (if q < 29777716 then (q == 29762536) else (q == 29777716)))) else (if q < 29853435 then (if q < 29830831 then (q == 29824579) else (if q < 29844606 then (q == 29830831) else (q == 29844606))) else (if q < 29853962 then (q == 29853435) else (if q < 29864304 then (q == 29853962) else (q == 29864304)))))))
private def hit4Block4 (q : ℕ) : Bool := (if q < 30182576 then (if q < 30010041 then (if q < 29923801 then (if q < 29906768 then (if q < 29868090 then (q == 29865640) else (if q < 29881916 then (q == 29868090) else (q == 29881916))) else (if q < 29916635 then (q == 29906768) else (if q < 29922806 then (q == 29916635) else (q == 29922806)))) else (if q < 29978866 then (if q < 29924171 then (q == 29923801) else (if q < 29936032 then (q == 29924171) else (q == 29936032))) else (if q < 30000577 then (q == 29978866) else (if q < 30005950 then (q == 30000577) else (q == 30005950))))) else (if q < 30103381 then (if q < 30087633 then (if q < 30043070 then (q == 30010041) else (if q < 30087343 then (q == 30043070) else (q == 30087343))) else (if q < 30097786 then (q == 30087633) else (if q < 30100407 then (q == 30097786) else (q == 30100407)))) else (if q < 30166538 then (if q < 30137544 then (q == 30103381) else (if q < 30151547 then (q == 30137544) else (q == 30151547))) else (if q < 30179420 then (q == 30166538) else (if q < 30180930 then (q == 30179420) else (q == 30180930)))))) else (if q < 30313680 then (if q < 30207310 then (if q < 30196110 then (if q < 30185021 then (q == 30182576) else (if q < 30191833 then (q == 30185021) else (q == 30191833))) else (if q < 30196968 then (q == 30196110) else (if q < 30201748 then (q == 30196968) else (q == 30201748)))) else (if q < 30278361 then (if q < 30249774 then (q == 30207310) else (if q < 30270825 then (q == 30249774) else (q == 30270825))) else (if q < 30282224 then (q == 30278361) else (if q < 30298107 then (q == 30282224) else (q == 30298107))))) else (if q < 30375811 then (if q < 30333141 then (if q < 30323144 then (q == 30313680) else (if q < 30332415 then (q == 30323144) else (q == 30332415))) else (if q < 30341200 then (q == 30333141) else (if q < 30357556 then (q == 30341200) else (q == 30357556)))) else (if q < 30413298 then (if q < 30387348 then (q == 30375811) else (if q < 30397345 then (q == 30387348) else (q == 30397345))) else (if q < 30437039 then (q == 30413298) else (if q < 30457204 then (q == 30437039) else (q == 30457204)))))))
private def hit4Block5 (q : ℕ) : Bool := (if q < 30757576 then (if q < 30622639 then (if q < 30548971 then (if q < 30520413 then (if q < 30509544 then (q == 30480688) else (if q < 30510071 then (q == 30509544) else (q == 30510071))) else (if q < 30521775 then (q == 30520413) else (if q < 30538025 then (q == 30521775) else (q == 30538025)))) else (if q < 30600970 then (if q < 30591464 then (q == 30548971) else (if q < 30592141 then (q == 30591464) else (q == 30592141))) else (if q < 30613175 then (q == 30600970) else (if q < 30618548 then (q == 30613175) else (q == 30618548))))) else (if q < 30715979 then (if q < 30666150 then (if q < 30632636 then (q == 30622639) else (if q < 30641113 then (q == 30632636) else (q == 30641113))) else (if q < 30700618 then (q == 30666150) else (if q < 30708443 then (q == 30700618) else (q == 30708443)))) else (if q < 30750142 then (if q < 30726401 then (q == 30715979) else (if q < 30743452 then (q == 30726401) else (q == 30743452))) else (if q < 30750819 then (q == 30750142) else (if q < 30753485 then (q == 30750819) else (q == 30753485)))))) else (if q < 30932556 then (if q < 30850916 then (if q < 30834878 then (if q < 30759490 then (q == 30757576) else (if q < 30819908 then (q == 30759490) else (q == 30819908))) else (if q < 30841130 then (q == 30834878) else (if q < 30847942 then (q == 30841130) else (q == 30847942)))) else (if q < 30885079 then (if q < 30862751 then (q == 30850916) else (if q < 30879441 then (q == 30862751) else (q == 30879441))) else (if q < 30926934 then (q == 30885079) else (if q < 30928465 then (q == 30926934) else (q == 30928465))))) else (if q < 30946416 then (if q < 30935742 then (if q < 30933105 then (q == 30932556) else (if q < 30934470 then (q == 30933105) else (q == 30934470))) else (if q < 30936419 then (q == 30935742) else (if q < 30945739 then (q == 30936419) else (q == 30945739)))) else (if q < 30956419 then (if q < 30954216 then (q == 30946416) else (if q < 30954845 then (q == 30954216) else (q == 30954845))) else (if q < 30979253 then (q == 30956419) else (if q < 30993556 then (q == 30979253) else (q == 30993556)))))))
private def hit4Block6 (q : ℕ) : Bool := (if q < 31278748 then (if q < 31179156 then (if q < 31070679 then (if q < 31029759 then (if q < 31018360 then (q == 30997309) else (if q < 31025896 then (q == 31018360) else (q == 31025896))) else (if q < 31042947 then (q == 31029759) else (if q < 31069407 then (q == 31042947) else (q == 31069407)))) else (if q < 31093148 then (if q < 31079950 then (q == 31070679) else (if q < 31080676 then (q == 31079950) else (q == 31080676))) else (if q < 31162246 then (q == 31093148) else (if q < 31177884 then (q == 31162246) else (q == 31177884))))) else (if q < 31222447 then (if q < 31192875 then (if q < 31184574 then (q == 31179156) else (if q < 31189153 then (q == 31184574) else (q == 31189153))) else (if q < 31204739 then (q == 31192875) else (if q < 31205080 then (q == 31204739) else (q == 31205080)))) else (if q < 31253711 then (if q < 31232600 then (q == 31222447) else (if q < 31248250 then (q == 31232600) else (q == 31248250))) else (if q < 31257079 then (q == 31253711) else (if q < 31269310 then (q == 31257079) else (q == 31269310)))))) else (if q < 31448494 then (if q < 31370174 then (if q < 31339676 then (if q < 31288745 then (q == 31278748) else (if q < 31296506 then (q == 31288745) else (q == 31296506))) else (if q < 31356727 then (q == 31339676) else (if q < 31364552 then (q == 31356727) else (q == 31364552)))) else (if q < 31388648 then (if q < 31372088 then (q == 31370174) else (if q < 31380171 then (q == 31372088) else (q == 31380171))) else (if q < 31413685 then (q == 31388648) else (if q < 31448153 then (q == 31413685) else (q == 31448153))))) else (if q < 31545703 then (if q < 31492370 then (if q < 31477536 then (q == 31448494) else (if q < 31490987 then (q == 31477536) else (q == 31490987))) else (if q < 31507025 then (q == 31492370) else (if q < 31535550 then (q == 31507025) else (q == 31535550)))) else (if q < 31588665 then (if q < 31546380 then (q == 31545703) else (if q < 31582413 then (q == 31546380) else (q == 31582413))) else (if q < 31623474 then (q == 31588665) else (if q < 31639512 then (q == 31623474) else (q == 31639512)))))))
private def hit4Block7 (q : ℕ) : Bool := (if q < 31952615 then (if q < 31806150 then (if q < 31697142 then (if q < 31674469 then (if q < 31644885 then (q == 31639750) else (if q < 31649665 then (q == 31644885) else (q == 31649665))) else (if q < 31680640 then (q == 31674469) else (if q < 31682005 then (q == 31680640) else (q == 31682005)))) else (if q < 31789117 then (if q < 31726278 then (q == 31697142) else (if q < 31782946 then (q == 31726278) else (q == 31782946))) else (if q < 31790482 then (q == 31789117) else (if q < 31805473 then (q == 31790482) else (q == 31805473))))) else (if q < 31840683 then (if q < 31833993 then (if q < 31818355 then (q == 31806150) else (if q < 31819865 then (q == 31818355) else (q == 31819865))) else (if q < 31835045 then (q == 31833993) else (if q < 31835265 then (q == 31835045) else (q == 31835265)))) else (if q < 31888709 then (if q < 31845262 then (q == 31840683) else (if q < 31861215 then (q == 31845262) else (q == 31861215))) else (if q < 31925419 then (q == 31888709) else (if q < 31940410 then (q == 31925419) else (q == 31940410)))))) else (if q < 32104262 then (if q < 32036195 then (if q < 31980135 then (if q < 31954802 then (q == 31952615) else (if q < 31969982 then (q == 31954802) else (q == 31969982))) else (if q < 31982756 then (q == 31980135) else (if q < 32026283 then (q == 31982756) else (q == 32026283)))) else (if q < 32048887 then (if q < 32036280 then (q == 32036195) else (if q < 32040058 then (q == 32036280) else (q == 32040058))) else (if q < 32061092 then (q == 32048887) else (if q < 32063279 then (q == 32061092) else (q == 32063279))))) else (if q < 32205493 then (if q < 32160710 then (if q < 32133645 then (q == 32104262) else (if q < 32148479 then (q == 32133645) else (q == 32148479))) else (if q < 32194873 then (q == 32160710) else (if q < 32196029 then (q == 32194873) else (q == 32196029)))) else (if q < 32295859 then (if q < 32238522 then (q == 32205493) else (if q < 32239905 then (q == 32238522) else (q == 32239905))) else (if q < 32339553 then (q == 32295859) else (if q < 32371009 then (q == 32339553) else (q == 32371009)))))))
private def hit4Block8 (q : ℕ) : Bool := (if q < 32723479 then (if q < 32567400 then (if q < 32445226 then (if q < 32390470 then (if q < 32380473 then (q == 32376382) else (if q < 32382387 then (q == 32380473) else (q == 32382387))) else (if q < 32392420 then (q == 32390470) else (if q < 32402762 then (q == 32392420) else (q == 32402762)))) else (if q < 32474490 then (if q < 32466277 then (q == 32445226) else (if q < 32473813 then (q == 32466277) else (q == 32473813))) else (if q < 32517324 then (q == 32474490) else (if q < 32538017 then (q == 32517324) else (q == 32538017))))) else (if q < 32632491 then (if q < 32595354 then (if q < 32577742 then (q == 32567400) else (if q < 32581528 then (q == 32577742) else (q == 32581528))) else (if q < 32608750 then (q == 32595354) else (if q < 32625801 then (q == 32608750) else (q == 32625801)))) else (if q < 32704996 then (if q < 32636244 then (q == 32632491) else (if q < 32692304 then (q == 32636244) else (q == 32692304))) else (if q < 32717227 then (q == 32704996) else (if q < 32719388 then (q == 32717227) else (q == 32719388)))))) else (if q < 32861602 then (if q < 32810814 then (if q < 32787593 then (if q < 32730291 then (q == 32723479) else (if q < 32783730 then (q == 32730291) else (q == 32783730))) else (if q < 32800781 then (q == 32787593) else (if q < 32809283 then (q == 32800781) else (q == 32809283)))) else (if q < 32828088 then (if q < 32816819 then (q == 32810814) else (if q < 32818091 then (q == 32816819) else (q == 32818091))) else (if q < 32836565 then (q == 32828088) else (if q < 32850982 then (q == 32836565) else (q == 32850982))))) else (if q < 32995662 then (if q < 32920080 then (if q < 32896014 then (q == 32861602) else (if q < 32908245 then (q == 32896014) else (q == 32908245))) else (if q < 32942408 then (q == 32920080) else (if q < 32990434 then (q == 32942408) else (q == 32990434)))) else (if q < 33046579 then (if q < 33011545 then (q == 32995662) else (if q < 33036582 then (q == 33011545) else (q == 33036582))) else (if q < 33087088 then (q == 33046579) else (if q < 33087429 then (q == 33087088) else (q == 33087429)))))))
private def hit4Block9 (q : ℕ) : Bool := (if q < 33484197 then (if q < 33373336 then (if q < 33238399 then (if q < 33130599 then (if q < 33128008 then (q == 33122386) else (if q < 33129922 then (q == 33128008) else (q == 33129922))) else (if q < 33138005 then (q == 33130599) else (if q < 33221348 then (q == 33138005) else (q == 33221348)))) else (if q < 33264859 then (if q < 33250204 then (q == 33238399) else (if q < 33262409 then (q == 33250204) else (q == 33262409))) else (if q < 33288600 then (q == 33264859) else (if q < 33336077 then (q == 33288600) else (q == 33336077))))) else (if q < 33429417 then (if q < 33417899 then (if q < 33397346 then (q == 33373336) else (if q < 33402719 then (q == 33397346) else (q == 33402719))) else (if q < 33421881 then (q == 33417899) else (if q < 33428052 then (q == 33421881) else (q == 33428052)))) else (if q < 33471014 then (if q < 33439839 then (q == 33429417) else (if q < 33466923 then (q == 33439839) else (q == 33466923))) else (if q < 33472928 then (q == 33471014) else (if q < 33474200 then (q == 33472928) else (q == 33474200)))))) else (if q < 33737969 then (if q < 33592879 then (if q < 33556818 then (if q < 33505823 then (q == 33484197) else (if q < 33548316 then (q == 33505823) else (q == 33548316))) else (if q < 33564354 then (q == 33556818) else (if q < 33576189 then (q == 33564354) else (q == 33576189)))) else (if q < 33687822 then (if q < 33598517 then (q == 33592879) else (if q < 33646543 then (q == 33598517) else (q == 33646543))) else (if q < 33702214 then (q == 33687822) else (if q < 33706994 then (q == 33702214) else (q == 33706994))))) else (if q < 33877457 then (if q < 33794114 then (if q < 33743197 then (q == 33737969) else (if q < 33784117 then (q == 33743197) else (q == 33784117))) else (if q < 33818926 then (q == 33794114) else (if q < 33834964 then (q == 33818926) else (q == 33834964)))) else (if q < 33906313 then (if q < 33892594 then (q == 33877457) else (if q < 33902591 then (q == 33892594) else (q == 33902591))) else (if q < 33918544 then (q == 33906313) else (if q < 33985934 then (q == 33918544) else (q == 33985934)))))))
private def hit4Block10 (q : ℕ) : Bool := (if q < 34439716 then (if q < 34231647 then (if q < 34097387 then (if q < 34015994 then (if q < 34009944 then (q == 33997739) else (if q < 34015317 then (q == 34009944) else (q == 34015317))) else (if q < 34029445 then (q == 34015994) else (if q < 34084161 then (q == 34029445) else (q == 34084161)))) else (if q < 34161932 then (if q < 34120871 then (q == 34097387) else (if q < 34150254 then (q == 34120871) else (q == 34150254))) else (if q < 34178208 then (q == 34161932) else (if q < 34220463 then (q == 34178208) else (q == 34220463))))) else (if q < 34343931 then (if q < 34262822 then (if q < 34253358 then (q == 34231647) else (if q < 34258731 then (q == 34253358) else (q == 34258731))) else (if q < 34264736 then (q == 34262822) else (if q < 34295851 then (q == 34264736) else (q == 34295851)))) else (if q < 34358323 then (if q < 34353188 then (q == 34343931) else (if q < 34356162 then (q == 34353188) else (q == 34356162))) else (if q < 34390325 then (q == 34358323) else (if q < 34394078 then (q == 34390325) else (q == 34394078)))))) else (if q < 34762325 then (if q < 34585922 then (if q < 34502555 then (if q < 34449749 then (q == 34439716) else (if q < 34460091 then (q == 34449749) else (q == 34460091))) else (if q < 34574653 then (q == 34502555) else (if q < 34575925 then (q == 34574653) else (q == 34575925)))) else (if q < 34683130 then (if q < 34653848 then (q == 34585922) else (if q < 34666079 then (q == 34653848) else (q == 34666079))) else (if q < 34733331 then (q == 34683130) else (if q < 34753496 then (q == 34733331) else (q == 34753496))))) else (if q < 34914840 then (if q < 34887756 then (if q < 34844922 then (q == 34762325) else (if q < 34845263 then (q == 34844922) else (q == 34845263))) else (if q < 34893894 then (q == 34887756) else (if q < 34909467 then (q == 34893894) else (q == 34909467)))) else (if q < 34996233 then (if q < 34918931 then (q == 34914840) else (if q < 34928928 then (q == 34918931) else (q == 34928928))) else (if q < 35004735 then (q == 34996233) else (if q < 35012271 then (q == 35004735) else (q == 35012271)))))))
private def hit4Block11 (q : ℕ) : Bool := (if q < 35541526 then (if q < 35339239 then (if q < 35185886 then (if q < 35116200 then (if q < 35093911 then (q == 35046434) else (if q < 35105858 then (q == 35093911) else (q == 35105858))) else (if q < 35144758 then (q == 35116200) else (if q < 35179715 then (q == 35144758) else (q == 35179715)))) else (if q < 35232034 then (if q < 35187251 then (q == 35185886) else (if q < 35230762 then (q == 35187251) else (q == 35230762))) else (if q < 35242031 then (q == 35232034) else (if q < 35322188 then (q == 35242031) else (q == 35322188))))) else (if q < 35460048 then (if q < 35445656 then (if q < 35345929 then (q == 35339239) else (if q < 35430665 then (q == 35345929) else (q == 35430665))) else (if q < 35457861 then (q == 35445656) else (if q < 35458538 then (q == 35457861) else (q == 35458538)))) else (if q < 35501031 then (if q < 35475228 then (q == 35460048) else (if q < 35480866 then (q == 35475228) else (q == 35480866))) else (if q < 35528892 then (q == 35501031) else (if q < 35531529 then (q == 35528892) else (q == 35531529)))))) else (if q < 35841995 then (if q < 35676463 then (if q < 35592798 then (if q < 35550003 then (q == 35541526) else (if q < 35575040 then (q == 35550003) else (q == 35575040))) else (if q < 35666466 then (q == 35592798) else (if q < 35668380 then (q == 35666466) else (q == 35668380)))) else (if q < 35759806 then (if q < 35701275 then (q == 35676463) else (if q < 35743768 then (q == 35701275) else (q == 35743768))) else (if q < 35788662 then (q == 35759806) else (if q < 35800867 then (q == 35788662) else (q == 35800867))))) else (if q < 36086774 then (if q < 35934786 then (if q < 35892293 then (q == 35841995) else (if q < 35897666 then (q == 35892293) else (q == 35897666))) else (if q < 35978297 then (q == 35934786) else (if q < 36022570 then (q == 35978297) else (q == 36022570)))) else (if q < 36116157 then (if q < 36101765 then (q == 36086774) else (if q < 36113996 then (q == 36101765) else (q == 36113996))) else (if q < 36131337 then (q == 36116157) else (if q < 36141490 then (q == 36131337) else (q == 36141490)))))))
private def hit4Block12 (q : ℕ) : Bool := (if q < 37062064 then (if q < 36635845 then (if q < 36401260 then (if q < 36276427 then (if q < 36207583 then (q == 36178200) else (if q < 36235537 then (q == 36207583) else (q == 36235537))) else (if q < 36322065 then (q == 36276427) else (if q < 36357384 then (q == 36322065) else (q == 36357384)))) else (if q < 36548402 then (if q < 36457002 then (q == 36401260) else (if q < 36536197 then (q == 36457002) else (q == 36536197))) else (if q < 36553775 then (q == 36548402) else (if q < 36635168 then (q == 36553775) else (q == 36635168))))) else (if q < 36902592 then (if q < 36863692 then (if q < 36770105 then (q == 36635845) else (if q < 36834309 then (q == 36770105) else (q == 36834309))) else (if q < 36878582 then (q == 36863692) else (if q < 36891646 then (q == 36878582) else (q == 36891646)))) else (if q < 36972169 then (if q < 36928783 then (q == 36902592) else (if q < 36945085 then (q == 36928783) else (q == 36945085))) else (if q < 36976260 then (q == 36972169) else (if q < 36978174 then (q == 36976260) else (q == 36978174)))))) else (if q < 37426214 then (if q < 37204537 then (if q < 37113111 then (if q < 37069600 then (q == 37062064) else (if q < 37103763 then (q == 37069600) else (q == 37103763))) else (if q < 37114383 then (q == 37113111) else (if q < 37124380 then (q == 37114383) else (q == 37124380)))) else (if q < 37340210 then (if q < 37289363 then (q == 37204537) else (if q < 37299360 then (q == 37289363) else (q == 37299360))) else (if q < 37382703 then (q == 37340210) else (if q < 37383380 then (q == 37382703) else (q == 37383380))))) else (if q < 37650127 then (if q < 37558701 then (if q < 37517640 then (q == 37426214) else (if q < 37534691 then (q == 37517640) else (q == 37534691))) else (if q < 37626117 then (q == 37558701) else (if q < 37632369 then (q == 37626117) else (q == 37632369)))) else (if q < 37724344 then (if q < 37655500 then (q == 37650127) else (if q < 37718173 then (q == 37655500) else (q == 37718173))) else (if q < 37725709 then (q == 37724344) else (if q < 37817135 then (q == 37725709) else (q == 37817135)))))))
private def hit4Block13 (q : ℕ) : Bool := (if q < 39308563 then (if q < 38517517 then (if q < 38159094 then (if q < 37996319 then (if q < 37899324 then (q == 37860646) else (if q < 37984114 then (q == 37899324) else (q == 37984114))) else (if q < 37998506 then (q == 37996319) else (if q < 38079899 then (q == 37998506) else (q == 38079899)))) else (if q < 38311609 then (if q < 38282226 then (q == 38159094) else (if q < 38306236 then (q == 38282226) else (q == 38306236))) else (if q < 38414713 then (q == 38311609) else (if q < 38473244 then (q == 38414713) else (q == 38473244))))) else (if q < 38986112 then (if q < 38736008 then (if q < 38611104 then (q == 38517517) else (if q < 38652454 then (q == 38611104) else (q == 38652454))) else (if q < 38746041 then (q == 38736008) else (if q < 38827434 then (q == 38746041) else (q == 38827434)))) else (if q < 39173626 then (if q < 39098044 then (q == 38986112) else (if q < 39171712 then (q == 39098044) else (q == 39171712))) else (if q < 39181709 then (q == 39173626) else (if q < 39265052 then (q == 39181709) else (q == 39265052)))))) else (if q < 40053648 then (if q < 39754153 then (if q < 39574969 then (if q < 39441050 then (q == 39308563) else (if q < 39483543 then (q == 39441050) else (q == 39483543))) else (if q < 39592020 then (q == 39574969) else (if q < 39642221 then (q == 39592020) else (q == 39642221)))) else (if q < 39837818 then (if q < 39781673 then (q == 39754153) else (if q < 39827821 then (q == 39781673) else (q == 39827821))) else (if q < 39921161 then (q == 39837818) else (if q < 40041443 then (q == 39921161) else (q == 40041443))))) else (if q < 40368938 then (if q < 40231078 then (if q < 40188585 then (q == 40053648) else (if q < 40193958 then (q == 40188585) else (q == 40193958))) else (if q < 40275351 then (q == 40231078) else (if q < 40339555 then (q == 40275351) else (q == 40339555)))) else (if q < 40697552 then (if q < 40437782 then (q == 40368938) else (if q < 40618357 then (q == 40437782) else (q == 40618357))) else (if q < 40709783 then (q == 40697552) else (if q < 40931460 then (q == 40709783) else (q == 40931460)))))))
private def hit4Block14 (q : ℕ) : Bool := (if q < 42813809 then (if q < 41811482 then (if q < 41365892 then (if q < 41230955 then (q == 41022886) else (q == 41230955)) else (if q < 41636502 then (q == 41365892) else (if q < 41678995 then (q == 41636502) else (q == 41678995)))) else (if q < 42022001 then (if q < 41978490 then (q == 41811482) else (q == 41978490)) else (if q < 42113427 then (q == 42022001) else (if q < 42251287 then (q == 42113427) else (q == 42251287))))) else (if q < 43736324 then (if q < 42988789 then (if q < 42907396 then (q == 42813809) else (q == 42907396)) else (if q < 43561344 then (q == 42988789) else (if q < 43693831 then (q == 43561344) else (q == 43693831)))) else (if q < 45527247 then (if q < 44349940 then (q == 43736324) else (if q < 44871138 then (q == 44349940) else (q == 44871138))) else (if q < 45618673 then (q == 45527247) else (if q < 46274782 then (q == 45618673) else (q == 46274782))))))
private def hit4 (q : ℕ) : Bool := (if q < 31639750 then (if q < 29311573 then (if q < 28397961 then hit4Block0 q else (if q < 28875227 then hit4Block1 q else hit4Block2 q)) else (if q < 30480688 then (if q < 29865640 then hit4Block3 q else hit4Block4 q) else (if q < 30997309 then hit4Block5 q else hit4Block6 q))) else (if q < 35046434 then (if q < 33122386 then (if q < 32376382 then hit4Block7 q else hit4Block8 q) else (if q < 33997739 then hit4Block9 q else hit4Block10 q)) else (if q < 37860646 then (if q < 36178200 then hit4Block11 q else hit4Block12 q) else (if q < 41022886 then hit4Block13 q else hit4Block14 q))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 148395938 27872648 hit4) (upCost.drop 0) 4 38645680 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan hit4 (downCost.drop 25) 3 46274782 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan hit4 (downCost.drop 25) 2 32302901 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan hit4 (downCost.drop 24) 3 46274782 0 = false := by
  change scan hit4 (13971881 :: downCost.drop 25) 3 46274782 0 = false
  exact scan_reassemble hit4 13971881 (downCost.drop 25) 3 46274782 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan hit4 (downCost.drop 24) 2 32324820 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan hit4 (downCost.drop 23) 3 46274782 0 = false := by
  change scan hit4 (13949962 :: downCost.drop 24) 3 46274782 0 = false
  exact scan_reassemble hit4 13949962 (downCost.drop 24) 3 46274782 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan hit4 (downCost.drop 23) 2 32337264 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan hit4 (downCost.drop 22) 3 46274782 0 = false := by
  change scan hit4 (13937518 :: downCost.drop 23) 3 46274782 0 = false
  exact scan_reassemble hit4 13937518 (downCost.drop 23) 3 46274782 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan hit4 (downCost.drop 22) 2 32381230 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan hit4 (downCost.drop 21) 3 46274782 0 = false := by
  change scan hit4 (13893552 :: downCost.drop 22) 3 46274782 0 = false
  exact scan_reassemble hit4 13893552 (downCost.drop 22) 3 46274782 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan hit4 (downCost.drop 21) 2 32416681 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan hit4 (downCost.drop 20) 3 46274782 0 = false := by
  change scan hit4 (13858101 :: downCost.drop 21) 3 46274782 0 = false
  exact scan_reassemble hit4 13858101 (downCost.drop 21) 3 46274782 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan hit4 (downCost.drop 20) 2 32480364 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan hit4 (downCost.drop 19) 3 46274782 0 = false := by
  change scan hit4 (13794418 :: downCost.drop 20) 3 46274782 0 = false
  exact scan_reassemble hit4 13794418 (downCost.drop 20) 3 46274782 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan hit4 (downCost.drop 19) 2 32587810 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan hit4 (downCost.drop 18) 3 46274782 0 = false := by
  change scan hit4 (13686972 :: downCost.drop 19) 3 46274782 0 = false
  exact scan_reassemble hit4 13686972 (downCost.drop 19) 3 46274782 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan hit4 (downCost.drop 18) 2 32652523 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan hit4 (downCost.drop 17) 3 46274782 0 = false := by
  change scan hit4 (13622259 :: downCost.drop 18) 3 46274782 0 = false
  exact scan_reassemble hit4 13622259 (downCost.drop 18) 3 46274782 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan hit4 (downCost.drop 17) 2 32687900 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan hit4 (downCost.drop 16) 3 46274782 0 = false := by
  change scan hit4 (13586882 :: downCost.drop 17) 3 46274782 0 = false
  exact scan_reassemble hit4 13586882 (downCost.drop 17) 3 46274782 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan hit4 (downCost.drop 16) 2 32765103 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan hit4 (downCost.drop 15) 3 46274782 0 = false := by
  change scan hit4 (13509679 :: downCost.drop 16) 3 46274782 0 = false
  exact scan_reassemble hit4 13509679 (downCost.drop 16) 3 46274782 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan hit4 (downCost.drop 15) 2 32807097 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan hit4 (downCost.drop 14) 3 46274782 0 = false := by
  change scan hit4 (13467685 :: downCost.drop 15) 3 46274782 0 = false
  exact scan_reassemble hit4 13467685 (downCost.drop 15) 3 46274782 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan hit4 (downCost.drop 14) 2 32898302 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan hit4 (downCost.drop 13) 3 46274782 0 = false := by
  change scan hit4 (13376480 :: downCost.drop 14) 3 46274782 0 = false
  exact scan_reassemble hit4 13376480 (downCost.drop 14) 3 46274782 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan hit4 (downCost.drop 13) 2 33302874 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan hit4 (downCost.drop 12) 3 46274782 0 = false := by
  change scan hit4 (12971908 :: downCost.drop 13) 3 46274782 0 = false
  exact scan_reassemble hit4 12971908 (downCost.drop 13) 3 46274782 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan hit4 (downCost.drop 12) 2 33446021 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan hit4 (downCost.drop 11) 3 46274782 0 = false := by
  change scan hit4 (12828761 :: downCost.drop 12) 3 46274782 0 = false
  exact scan_reassemble hit4 12828761 (downCost.drop 12) 3 46274782 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan hit4 (downCost.drop 11) 2 33686752 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan hit4 (downCost.drop 10) 3 46274782 0 = false := by
  change scan hit4 (12588030 :: downCost.drop 11) 3 46274782 0 = false
  exact scan_reassemble hit4 12588030 (downCost.drop 11) 3 46274782 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan hit4 (downCost.drop 10) 2 33774359 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan hit4 (downCost.drop 9) 3 46274782 0 = false := by
  change scan hit4 (12500423 :: downCost.drop 10) 3 46274782 0 = false
  exact scan_reassemble hit4 12500423 (downCost.drop 10) 3 46274782 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan hit4 (downCost.drop 9) 2 34272623 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan hit4 (downCost.drop 8) 3 46274782 0 = false := by
  change scan hit4 (12002159 :: downCost.drop 9) 3 46274782 0 = false
  exact scan_reassemble hit4 12002159 (downCost.drop 9) 3 46274782 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan hit4 (downCost.drop 8) 2 34385128 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan hit4 (downCost.drop 7) 3 46274782 0 = false := by
  change scan hit4 (11889654 :: downCost.drop 8) 3 46274782 0 = false
  exact scan_reassemble hit4 11889654 (downCost.drop 8) 3 46274782 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan hit4 (downCost.drop 7) 2 34750493 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan hit4 (downCost.drop 6) 3 46274782 0 = false := by
  change scan hit4 (11524289 :: downCost.drop 7) 3 46274782 0 = false
  exact scan_reassemble hit4 11524289 (downCost.drop 7) 3 46274782 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan hit4 (downCost.drop 6) 2 35160237 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan hit4 (downCost.drop 5) 3 46274782 0 = false := by
  change scan hit4 (11114545 :: downCost.drop 6) 3 46274782 0 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 6) 3 46274782 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan hit4 (downCost.drop 6) 2 35459756 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan hit4 (downCost.drop 6) 1 24345211 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan hit4 (downCost.drop 5) 2 35459756 10815026 = false := by
  change scan hit4 (11114545 :: downCost.drop 6) 2 35459756 10815026 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 6) 2 35459756 10815026
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan hit4 (downCost.drop 4) 3 46274782 0 = false := by
  change scan hit4 (10815026 :: downCost.drop 5) 3 46274782 0 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 5) 3 46274782 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan hit4 (downCost.drop 6) 2 35951209 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan hit4 (downCost.drop 6) 1 24836664 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan hit4 (downCost.drop 5) 2 35951209 10323573 = false := by
  change scan hit4 (11114545 :: downCost.drop 6) 2 35951209 10323573 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 6) 2 35951209 10323573
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan hit4 (downCost.drop 5) 1 25136183 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan hit4 (downCost.drop 4) 2 35951209 10323573 = false := by
  change scan hit4 (10815026 :: downCost.drop 5) 2 35951209 10323573 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 5) 2 35951209 10323573
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan hit4 (downCost.drop 3) 3 46274782 0 = false := by
  change scan hit4 (10323573 :: downCost.drop 4) 3 46274782 0 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 4) 3 46274782 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan hit4 (downCost.drop 6) 2 36496545 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan hit4 (downCost.drop 6) 1 25382000 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan hit4 (downCost.drop 5) 2 36496545 9778237 = false := by
  change scan hit4 (11114545 :: downCost.drop 6) 2 36496545 9778237 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 6) 2 36496545 9778237
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan hit4 (downCost.drop 5) 1 25681519 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan hit4 (downCost.drop 4) 2 36496545 9778237 = false := by
  change scan hit4 (10815026 :: downCost.drop 5) 2 36496545 9778237 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 5) 2 36496545 9778237
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan hit4 (downCost.drop 4) 1 26172972 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan hit4 (downCost.drop 3) 2 36496545 9778237 = false := by
  change scan hit4 (10323573 :: downCost.drop 4) 2 36496545 9778237 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 4) 2 36496545 9778237
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan hit4 (downCost.drop 2) 3 46274782 0 = false := by
  change scan hit4 (9778237 :: downCost.drop 3) 3 46274782 0 = false
  exact scan_reassemble hit4 9778237 (downCost.drop 3) 3 46274782 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan hit4 (downCost.drop 6) 2 36690951 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan hit4 (downCost.drop 6) 1 25576406 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan hit4 (downCost.drop 5) 2 36690951 9583831 = false := by
  change scan hit4 (11114545 :: downCost.drop 6) 2 36690951 9583831 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 6) 2 36690951 9583831
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan hit4 (downCost.drop 5) 1 25875925 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan hit4 (downCost.drop 4) 2 36690951 9583831 = false := by
  change scan hit4 (10815026 :: downCost.drop 5) 2 36690951 9583831 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 5) 2 36690951 9583831
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan hit4 (downCost.drop 4) 1 26367378 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan hit4 (downCost.drop 3) 2 36690951 9583831 = false := by
  change scan hit4 (10323573 :: downCost.drop 4) 2 36690951 9583831 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 4) 2 36690951 9583831
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan hit4 (downCost.drop 3) 1 26912714 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan hit4 (downCost.drop 2) 2 36690951 9583831 = false := by
  change scan hit4 (9778237 :: downCost.drop 3) 2 36690951 9583831 = false
  exact scan_reassemble hit4 9778237 (downCost.drop 3) 2 36690951 9583831
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan hit4 (downCost.drop 1) 3 46274782 0 = false := by
  change scan hit4 (9583831 :: downCost.drop 2) 3 46274782 0 = false
  exact scan_reassemble hit4 9583831 (downCost.drop 2) 3 46274782 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan hit4 (downCost.drop 6) 2 37764202 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan hit4 (downCost.drop 6) 1 26649657 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan hit4 (downCost.drop 5) 2 37764202 8510580 = false := by
  change scan hit4 (11114545 :: downCost.drop 6) 2 37764202 8510580 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 6) 2 37764202 8510580
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan hit4 (downCost.drop 5) 1 26949176 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan hit4 (downCost.drop 4) 2 37764202 8510580 = false := by
  change scan hit4 (10815026 :: downCost.drop 5) 2 37764202 8510580 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 5) 2 37764202 8510580
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan hit4 (downCost.drop 4) 1 27440629 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan hit4 (downCost.drop 3) 2 37764202 8510580 = false := by
  change scan hit4 (10323573 :: downCost.drop 4) 2 37764202 8510580 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 4) 2 37764202 8510580
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan hit4 (downCost.drop 3) 1 27985965 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan hit4 (downCost.drop 2) 2 37764202 8510580 = false := by
  change scan hit4 (9778237 :: downCost.drop 3) 2 37764202 8510580 = false
  exact scan_reassemble hit4 9778237 (downCost.drop 3) 2 37764202 8510580
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan hit4 (downCost.drop 2) 1 28180371 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan hit4 (downCost.drop 1) 2 37764202 8510580 = false := by
  change scan hit4 (9583831 :: downCost.drop 2) 2 37764202 8510580 = false
  exact scan_reassemble hit4 9583831 (downCost.drop 2) 2 37764202 8510580
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan hit4 (downCost.drop 0) 3 46274782 0 = false := by
  change scan hit4 (8510580 :: downCost.drop 1) 3 46274782 0 = false
  exact scan_reassemble hit4 8510580 (downCost.drop 1) 3 46274782 0
    (by decide) (by decide) down4Chunk68 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 148395938 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 148395938 66518328 3 4 27872648 20243546 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([8510580,9583831,9778237] : List ℕ).toFinset downCost.toFinset 3 9778237 27872648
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := SparseExchangePoints.answer
