import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1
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



private def downCost : List ℕ := [2597267,2992353,3751788,5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 141896740+78986584 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 18418122 then (if q < 13417504 then (if q < 11276391 then (if q < 10222195 then (if q < 9761960 then (if q < 9578709 then (if q < 9485183 then (if q < 9431826 then (if q < 9414400 then (if q < 9376726 then (q == 9350246) else (q == 9376726)) else (if q < 9415077 then (q == 9414400) else (q == 9415077))) else (if q < 9437604 then (if q < 9434992 then (q == 9431826) else (q == 9434992)) else (if q < 9450315 then (q == 9437604) else (if q < 9467064 then (q == 9450315) else (q == 9467064))))) else (if q < 9527942 then (if q < 9501808 then (if q < 9492621 then (q == 9485183) else (q == 9492621)) else (if q < 9522857 then (q == 9501808) else (if q < 9526720 then (q == 9522857) else (q == 9526720)))) else (if q < 9549337 then (if q < 9543469 then (q == 9527942) else (q == 9543469)) else (if q < 9552881 then (q == 9549337) else (if q < 9566086 then (q == 9552881) else (q == 9566086)))))) else (if q < 9675747 then (if q < 9602001 then (if q < 9593660 then (if q < 9579386 then (q == 9578709) else (q == 9579386)) else (if q < 9596135 then (q == 9593660) else (q == 9596135))) else (if q < 9620140 then (if q < 9617085 then (q == 9602001) else (q == 9617085)) else (if q < 9638969 then (q == 9620140) else (if q < 9659472 then (q == 9638969) else (q == 9659472))))) else (if q < 9717738 then (if q < 9710478 then (if q < 9701700 then (q == 9675747) else (q == 9701700)) else (if q < 9713646 then (q == 9710478) else (if q < 9716256 then (q == 9713646) else (q == 9716256)))) else (if q < 9730395 then (if q < 9728180 then (q == 9717738) else (q == 9728180)) else (if q < 9733005 then (q == 9730395) else (if q < 9744929 then (q == 9733005) else (q == 9744929))))))) else (if q < 10015751 then (if q < 9855998 then (if q < 9835627 then (if q < 9811158 then (if q < 9795120 then (q == 9761960) else (q == 9795120)) else (if q < 9822123 then (q == 9811158) else (q == 9822123))) else (if q < 9850727 then (if q < 9848832 then (q == 9835627) else (q == 9848832)) else (if q < 9852376 then (q == 9850727) else (if q < 9853386 then (q == 9852376) else (q == 9853386))))) else (if q < 9921713 then (if q < 9879866 then (if q < 9869049 then (q == 9855998) else (q == 9869049)) else (if q < 9882383 then (q == 9879866) else (if q < 9919198 then (q == 9882383) else (q == 9919198)))) else (if q < 9960475 then (if q < 9921715 then (q == 9921713) else (q == 9921715)) else (if q < 10011050 then (q == 9960475) else (if q < 10013141 then (q == 10011050) else (q == 10013141)))))) else (if q < 10161935 then (if q < 10076011 then (if q < 10027675 then (if q < 10020735 then (q == 10015751) else (q == 10020735)) else (if q < 10057363 then (q == 10027675) else (if q < 10073401 then (q == 10057363) else (q == 10073401)))) else (if q < 10087935 then (if q < 10084459 then (q == 10076011) else (q == 10084459)) else (if q < 10144719 then (q == 10087935) else (if q < 10148730 then (q == 10144719) else (q == 10148730))))) else (if q < 10179361 then (if q < 10165479 then (if q < 10162612 then (q == 10161935) else (q == 10162612)) else (if q < 10166156 then (q == 10165479) else (if q < 10178966 then (q == 10166156) else (q == 10178966)))) else (if q < 10185139 then (if q < 10184051 then (q == 10179361) else (q == 10184051)) else (if q < 10195715 then (q == 10185139) else (if q < 10199578 then (q == 10195715) else (q == 10199578)))))))) else (if q < 10744786 then (if q < 10504941 then (if q < 10366587 then (if q < 10293616 then (if q < 10252244 then (if q < 10249769 then (q == 10222195) else (q == 10249769)) else (if q < 10275477 then (q == 10252244) else (q == 10275477))) else (if q < 10328258 then (if q < 10300416 then (q == 10293616) else (q == 10300416)) else (if q < 10335737 then (q == 10328258) else (if q < 10353876 then (q == 10335737) else (q == 10353876))))) else (if q < 10427465 then (if q < 10389114 then (if q < 10386504 then (q == 10366587) else (q == 10386504)) else (if q < 10408893 then (q == 10389114) else (if q < 10426788 then (q == 10408893) else (q == 10426788)))) else (if q < 10448225 then (if q < 10444214 then (q == 10427465) else (q == 10444214)) else (if q < 10478232 then (q == 10448225) else (if q < 10494981 then (q == 10478232) else (q == 10494981)))))) else (if q < 10616584 then (if q < 10561725 then (if q < 10509495 then (if q < 10508485 then (q == 10504941) else (q == 10508485)) else (if q < 10512107 then (q == 10509495) else (if q < 10528856 then (q == 10512107) else (q == 10528856)))) else (if q < 10583162 then (if q < 10578474 then (q == 10561725) else (q == 10578474)) else (if q < 10599911 then (q == 10583162) else (if q < 10603533 then (q == 10599911) else (q == 10603533))))) else (if q < 10669250 then (if q < 10632528 then (if q < 10629918 then (q == 10616584) else (q == 10629918)) else (if q < 10663793 then (q == 10632528) else (if q < 10667159 then (q == 10663793) else (q == 10667159)))) else (if q < 10711006 then (if q < 10671860 then (q == 10669250) else (q == 10671860)) else (if q < 10728037 then (q == 10711006) else (if q < 10740568 then (q == 10728037) else (q == 10740568))))))) else (if q < 11023440 then (if q < 10835470 then (if q < 10771266 then (if q < 10761197 then (if q < 10757317 then (q == 10744786) else (q == 10757317)) else (if q < 10770882 then (q == 10761197) else (q == 10770882))) else (if q < 10807508 then (if q < 10804898 then (q == 10771266) else (q == 10804898)) else (if q < 10821457 then (q == 10807508) else (if q < 10823546 then (q == 10821457) else (q == 10823546))))) else (if q < 10945862 then (if q < 10892254 then (if q < 10861220 then (q == 10835470) else (q == 10861220)) else (if q < 10931586 then (q == 10892254) else (if q < 10933100 then (q == 10931586) else (q == 10933100)))) else (if q < 10970774 then (if q < 10949725 then (q == 10945862) else (q == 10949725)) else (if q < 10984367 then (q == 10970774) else (if q < 11023438 then (q == 10984367) else (q == 11023438)))))) else (if q < 11175000 then (if q < 11100323 then (if q < 11049918 then (if q < 11040063 then (q == 11023440) else (q == 11040063)) else (if q < 11054012 then (q == 11049918) else (if q < 11065002 then (q == 11054012) else (q == 11065002)))) else (if q < 11161792 then (if q < 11101411 then (q == 11100323) else (q == 11101411)) else (if q < 11165655 then (q == 11161792) else (if q < 11174323 then (q == 11165655) else (q == 11174323))))) else (if q < 11232595 then (if q < 11189660 then (if q < 11188272 then (q == 11175000) else (q == 11188272)) else (if q < 11191749 then (q == 11189660) else (if q < 11215846 then (q == 11191749) else (q == 11215846)))) else (if q < 11256020 then (if q < 11234583 then (q == 11232595) else (q == 11234583)) else (if q < 11259075 then (q == 11256020) else (if q < 11259642 then (q == 11259075) else (q == 11259642))))))))) else (if q < 12302728 then (if q < 11801547 then (if q < 11584049 then (if q < 11417306 then (if q < 11340635 then (if q < 11301303 then (if q < 11296749 then (q == 11276391) else (q == 11296749)) else (if q < 11332664 then (q == 11301303) else (q == 11332664))) else (if q < 11353969 then (if q < 11349413 then (q == 11340635) else (q == 11349413)) else (if q < 11367115 then (q == 11353969) else (if q < 11400895 then (q == 11367115) else (q == 11400895))))) else (if q < 11494933 then (if q < 11461058 then (if q < 11434055 then (q == 11417306) else (q == 11434055)) else (if q < 11475572 then (q == 11461058) else (if q < 11492321 then (q == 11475572) else (q == 11492321)))) else (if q < 11518801 then (if q < 11517329 then (q == 11494933) else (q == 11517329)) else (if q < 11521318 then (q == 11518801) else (if q < 11568992 then (q == 11521318) else (q == 11568992)))))) else (if q < 11679549 then (if q < 11627278 then (if q < 11610210 then (if q < 11606666 then (q == 11584049) else (q == 11606666)) else (if q < 11610529 then (q == 11610210) else (if q < 11626883 then (q == 11610529) else (q == 11626883)))) else (if q < 11644309 then (if q < 11643632 then (q == 11627278) else (q == 11643632)) else (if q < 11677469 then (q == 11644309) else (if q < 11679547 then (q == 11677469) else (q == 11679547))))) else (if q < 11770975 then (if q < 11718309 then (if q < 11696298 then (q == 11679549) else (q == 11696298)) else (if q < 11723394 then (q == 11718309) else (if q < 11733076 then (q == 11723394) else (q == 11733076)))) else (if q < 11778569 then (if q < 11773585 then (q == 11770975) else (q == 11773585)) else (if q < 11783654 then (q == 11778569) else (if q < 11785509 then (q == 11783654) else (q == 11785509))))))) else (if q < 12066400 then (if q < 11939712 then (if q < 11845769 then (if q < 11831235 then (if q < 11817901 then (q == 11801547) else (q == 11817901)) else (if q < 11833845 then (q == 11831235) else (q == 11833845))) else (if q < 11888704 then (if q < 11847858 then (q == 11845769) else (q == 11847858)) else (if q < 11926378 then (q == 11888704) else (if q < 11937195 then (q == 11926378) else (q == 11937195))))) else (if q < 12031079 then (if q < 11957412 then (if q < 11952858 then (q == 11939712) else (q == 11952858)) else (if q < 12005522 then (q == 11957412) else (if q < 12010078 then (q == 12005522) else (q == 12010078)))) else (if q < 12047828 then (if q < 12044284 then (q == 12031079) else (q == 12044284)) else (if q < 12051450 then (q == 12047828) else (if q < 12061315 then (q == 12051450) else (q == 12061315)))))) else (if q < 12240158 then (if q < 12148430 then (if q < 12104544 then (if q < 12078064 then (q == 12066400) else (q == 12078064)) else (if q < 12111710 then (q == 12104544) else (if q < 12117167 then (q == 12111710) else (q == 12117167)))) else (if q < 12200660 then (if q < 12151042 then (q == 12148430) else (q == 12151042)) else (if q < 12202048 then (q == 12200660) else (if q < 12206059 then (q == 12202048) else (q == 12206059))))) else (if q < 12266319 then (if q < 12252815 then (if q < 12242468 then (q == 12240158) else (q == 12242468)) else (if q < 12256907 then (q == 12252815) else (if q < 12262775 then (q == 12256907) else (q == 12262775)))) else (if q < 12271463 then (if q < 12268853 then (q == 12266319) else (q == 12268853)) else (if q < 12279524 then (q == 12271463) else (if q < 12283387 then (q == 12279524) else (q == 12283387)))))))) else (if q < 12828211 then (if q < 12545465 then (if q < 12393779 then (if q < 12374418 then (if q < 12333578 then (if q < 12309137 then (q == 12302728) else (q == 12309137)) else (if q < 12357745 then (q == 12333578) else (q == 12357745))) else (if q < 12389185 then (if q < 12379503 then (q == 12374418) else (q == 12379503)) else (if q < 12391167 then (q == 12389185) else (if q < 12391844 then (q == 12391167) else (q == 12391844))))) else (if q < 12443833 then (if q < 12411205 then (if q < 12394456 then (q == 12393779) else (q == 12394456)) else (if q < 12427084 then (q == 12411205) else (if q < 12429694 then (q == 12427084) else (q == 12429694)))) else (if q < 12528716 then (if q < 12446443 then (q == 12443833) else (q == 12446443)) else (if q < 12531189 then (q == 12528716) else (if q < 12535561 then (q == 12531189) else (q == 12535561)))))) else (if q < 12687247 then (if q < 12609709 then (if q < 12581380 then (if q < 12549508 then (q == 12545465) else (q == 12549508)) else (if q < 12593304 then (q == 12581380) else (if q < 12595821 then (q == 12593304) else (q == 12595821)))) else (if q < 12622917 then (if q < 12619054 then (q == 12609709) else (q == 12619054)) else (if q < 12639666 then (q == 12622917) else (if q < 12673913 then (q == 12639666) else (q == 12673913))))) else (if q < 12724308 then (if q < 12700393 then (if q < 12689857 then (q == 12687247) else (q == 12689857)) else (if q < 12703937 then (q == 12700393) else (if q < 12707559 then (q == 12703937) else (q == 12707559)))) else (if q < 12797897 then (if q < 12734173 then (q == 12724308) else (q == 12734173)) else (if q < 12811846 then (q == 12797897) else (if q < 12813935 then (q == 12811846) else (q == 12813935))))))) else (if q < 13141314 then (if q < 12990429 then (if q < 12898577 then (if q < 12858157 then (if q < 12828595 then (q == 12828211) else (q == 12828595)) else (if q < 12859245 then (q == 12858157) else (q == 12859245))) else (if q < 12940238 then (if q < 12923489 then (q == 12898577) else (q == 12923489)) else (if q < 12949583 then (q == 12940238) else (if q < 12965246 then (q == 12949583) else (q == 12965246))))) else (if q < 13056672 then (if q < 13013854 then (if q < 13007054 then (q == 12990429) else (q == 13007054)) else (if q < 13016909 then (q == 13013854) else (if q < 13054583 then (q == 13016909) else (q == 13054583)))) else (if q < 13107247 then (if q < 13067314 then (q == 13056672) else (q == 13067314)) else (if q < 13116932 then (q == 13107247) else (if q < 13122331 then (q == 13116932) else (q == 13122331)))))) else (if q < 13279152 then (if q < 13222984 then (if q < 13158740 then (if q < 13141991 then (q == 13141314) else (q == 13141991)) else (if q < 13201574 then (q == 13158740) else (if q < 13218892 then (q == 13201574) else (q == 13218892)))) else (if q < 13249464 then (if q < 13245601 then (q == 13222984) else (q == 13245601)) else (if q < 13265818 then (q == 13249464) else (if q < 13275163 then (q == 13265818) else (q == 13275163))))) else (if q < 13316404 then (if q < 13291912 then (if q < 13283244 then (q == 13279152) else (q == 13283244)) else (if q < 13295775 then (q == 13291912) else (if q < 13299655 then (q == 13295775) else (q == 13299655)))) else (if q < 13345966 then (if q < 13343356 then (q == 13316404) else (q == 13343356)) else (if q < 13357244 then (q == 13345966) else (if q < 13385112 then (q == 13357244) else (q == 13385112)))))))))) else (if q < 15768021 then (if q < 14475653 then (if q < 14010187 then (if q < 13712781 then (if q < 13576130 then (if q < 13509232 then (if q < 13484320 then (if q < 13424444 then (q == 13417504) else (q == 13424444)) else (if q < 13484704 then (q == 13484320) else (q == 13484704))) else (if q < 13559381 then (if q < 13525981 then (q == 13509232) else (q == 13525981)) else (if q < 13561896 then (q == 13559381) else (if q < 13561898 then (q == 13561896) else (q == 13561898))))) else (if q < 13667858 then (if q < 13596347 then (if q < 13578647 then (q == 13576130) else (q == 13578647)) else (if q < 13605692 then (q == 13596347) else (if q < 13646538 then (q == 13605692) else (q == 13646538)))) else (if q < 13690385 then (if q < 13684212 then (q == 13667858) else (q == 13684212)) else (if q < 13700250 then (q == 13690385) else (if q < 13710692 then (q == 13700250) else (q == 13710692)))))) else (if q < 13835898 then (if q < 13763356 then (if q < 13728118 then (if q < 13727441 then (q == 13712781) else (q == 13727441)) else (if q < 13750645 then (q == 13728118) else (q == 13750645))) else (if q < 13805662 then (if q < 13802118 then (q == 13763356) else (q == 13802118)) else (if q < 13814849 then (q == 13805662) else (if q < 13824234 then (q == 13814849) else (q == 13824234))))) else (if q < 13879093 then (if q < 13840983 then (if q < 13839761 then (q == 13835898) else (q == 13839761)) else (if q < 13862378 then (q == 13840983) else (if q < 13875001 then (q == 13862378) else (q == 13875001)))) else (if q < 13892427 then (if q < 13891750 then (q == 13879093) else (q == 13891750)) else (if q < 13901710 then (q == 13892427) else (if q < 13972513 then (q == 13901710) else (q == 13972513))))))) else (if q < 14232239 then (if q < 14088408 then (if q < 14029297 then (if q < 14014741 then (if q < 14013353 then (q == 14010187) else (q == 14013353)) else (if q < 14026687 then (q == 14014741) else (q == 14026687))) else (if q < 14033391 then (if q < 14030779 then (q == 14029297) else (q == 14030779)) else (if q < 14041221 then (q == 14033391) else (if q < 14066971 then (q == 14041221) else (q == 14066971))))) else (if q < 14161873 then (if q < 14135164 then (if q < 14121830 then (q == 14088408) else (q == 14121830)) else (if q < 14145124 then (q == 14135164) else (if q < 14148668 then (q == 14145124) else (q == 14148668)))) else (if q < 14169039 then (if q < 14167651 then (q == 14161873) else (q == 14167651)) else (if q < 14174496 then (q == 14169039) else (if q < 14182090 then (q == 14174496) else (q == 14182090)))))) else (if q < 14326182 then (if q < 14273516 then (if q < 14256767 then (if q < 14234756 then (q == 14232239) else (q == 14234756)) else (if q < 14257989 then (q == 14256767) else (if q < 14261852 then (q == 14257989) else (q == 14261852)))) else (if q < 14309433 then (if q < 14276128 then (q == 14273516) else (q == 14276128)) else (if q < 14312043 then (q == 14309433) else (if q < 14323967 then (q == 14312043) else (q == 14323967))))) else (if q < 14431747 then (if q < 14340716 then (if q < 14328792 then (q == 14326182) else (q == 14328792)) else (if q < 14346494 then (q == 14340716) else (if q < 14397500 then (q == 14346494) else (q == 14397500)))) else (if q < 14458227 then (if q < 14436832 then (q == 14431747) else (q == 14436832)) else (if q < 14461771 then (q == 14458227) else (if q < 14474976 then (q == 14461771) else (q == 14474976)))))))) else (if q < 15074238 then (if q < 14780926 then (if q < 14606657 then (if q < 14535854 then (if q < 14497092 then (if q < 14492007 then (q == 14475653) else (q == 14492007)) else (if q < 14498180 then (q == 14497092) else (q == 14498180))) else (if q < 14586045 then (if q < 14571769 then (q == 14535854) else (q == 14571769)) else (if q < 14588518 then (q == 14586045) else (if q < 14589908 then (q == 14588518) else (q == 14589908))))) else (if q < 14740506 then (if q < 14693518 then (if q < 14680246 then (q == 14606657) else (q == 14680246)) else (if q < 14723080 then (q == 14693518) else (if q < 14739829 then (q == 14723080) else (q == 14739829)))) else (if q < 14757722 then (if q < 14744517 then (q == 14740506) else (q == 14744517)) else (if q < 14761266 then (q == 14757722) else (if q < 14764888 then (q == 14761266) else (q == 14764888)))))) else (if q < 14932237 then (if q < 14874766 then (if q < 14814506 then (if q < 14791273 then (q == 14780926) else (q == 14791273)) else (if q < 14817982 then (q == 14814506) else (if q < 14825148 then (q == 14817982) else (q == 14825148)))) else (if q < 14914098 then (if q < 14896203 then (q == 14874766) else (q == 14896203)) else (if q < 14916574 then (q == 14914098) else (if q < 14929625 then (q == 14916574) else (q == 14929625))))) else (if q < 15022575 then (if q < 14982291 then (if q < 14980818 then (q == 14932237) else (q == 14980818)) else (if q < 14984901 then (q == 14982291) else (if q < 15007298 then (q == 14984901) else (q == 15007298)))) else (if q < 15024047 then (if q < 15023663 then (q == 15022575) else (q == 15023663)) else (if q < 15041078 then (q == 15024047) else (if q < 15053609 then (q == 15041078) else (q == 15053609))))))) else (if q < 15458084 then (if q < 15262766 then (if q < 15174261 then (if q < 15148167 then (if q < 15083923 then (q == 15074238) else (q == 15083923)) else (if q < 15157512 then (q == 15148167) else (q == 15157512))) else (if q < 15242154 then (if q < 15191963 then (q == 15174261) else (q == 15191963)) else (if q < 15244627 then (q == 15242154) else (if q < 15258903 then (q == 15244627) else (q == 15258903))))) else (if q < 15336481 then (if q < 15306793 then (if q < 15283815 then (q == 15262766) else (q == 15283815)) else (if q < 15323147 then (q == 15306793) else (if q < 15336355 then (q == 15323147) else (q == 15336355)))) else (if q < 15353104 then (if q < 15349627 then (q == 15336481) else (q == 15349627)) else (if q < 15367053 then (q == 15353104) else (if q < 15441053 then (q == 15367053) else (q == 15441053)))))) else (if q < 15593041 then (if q < 15488041 then (if q < 15474833 then (if q < 15470615 then (q == 15458084) else (q == 15470615)) else (if q < 15478696 then (q == 15474833) else (if q < 15487364 then (q == 15478696) else (q == 15487364)))) else (if q < 15528887 then (if q < 15501313 then (q == 15488041) else (q == 15501313)) else (if q < 15566561 then (q == 15528887) else (if q < 15572683 then (q == 15566561) else (q == 15572683))))) else (if q < 15679772 then (if q < 15636927 then (if q < 15609790 then (q == 15593041) else (q == 15609790)) else (if q < 15645705 then (q == 15636927) else (if q < 15653676 then (q == 15645705) else (q == 15653676)))) else (if q < 15705906 then (if q < 15680156 then (q == 15679772) else (q == 15680156)) else (if q < 15730347 then (q == 15705906) else (if q < 15757350 then (q == 15730347) else (q == 15757350))))))))) else (if q < 17013434 then (if q < 16362015 then (if q < 16033962 then (if q < 15895702 then (if q < 15788613 then (if q < 15774099 then (if q < 15770110 then (q == 15768021) else (q == 15770110)) else (if q < 15784059 then (q == 15774099) else (q == 15784059))) else (if q < 15807974 then (if q < 15791225 then (q == 15788613) else (q == 15791225)) else (if q < 15830370 then (q == 15807974) else (if q < 15879664 then (q == 15830370) else (q == 15879664))))) else (if q < 15939924 then (if q < 15919707 then (if q < 15897090 then (q == 15895702) else (q == 15897090)) else (if q < 15923570 then (q == 15919707) else (if q < 15932330 then (q == 15923570) else (q == 15932330)))) else (if q < 15992590 then (if q < 15962902 then (q == 15939924) else (q == 15962902)) else (if q < 16019686 then (q == 15992590) else (if q < 16031350 then (q == 16019686) else (q == 16031350)))))) else (if q < 16222670 then (if q < 16097162 then (if q < 16070682 then (if q < 16036435 then (q == 16033962) else (q == 16036435)) else (if q < 16084016 then (q == 16070682) else (if q < 16086626 then (q == 16084016) else (q == 16086626)))) else (if q < 16114588 then (if q < 16098550 then (q == 16097162) else (q == 16098550)) else (if q < 16130942 then (q == 16114588) else (if q < 16205639 then (q == 16130942) else (q == 16205639))))) else (if q < 16314096 then (if q < 16228843 then (if q < 16224980 then (q == 16222670) else (q == 16224980)) else (if q < 16239419 then (q == 16228843) else (if q < 16265899 then (q == 16239419) else (q == 16265899)))) else (if q < 16340576 then (if q < 16319181 then (q == 16314096) else (q == 16319181)) else (if q < 16344120 then (q == 16340576) else (if q < 16357325 then (q == 16344120) else (q == 16357325))))))) else (if q < 16690071 then (if q < 16515556 then (if q < 16403823 then (if q < 16374356 then (if q < 16364491 then (q == 16362015) else (q == 16364491)) else (if q < 16379441 then (q == 16374356) else (q == 16379441))) else (if q < 16453441 then (if q < 16430208 then (q == 16403823) else (q == 16430208)) else (if q < 16464083 then (q == 16453441) else (if q < 16513701 then (q == 16464083) else (q == 16513701))))) else (if q < 16575816 then (if q < 16538760 then (if q < 16519100 then (q == 16515556) else (q == 16519100)) else (if q < 16553199 then (q == 16538760) else (if q < 16555509 then (q == 16553199) else (q == 16555509)))) else (if q < 16622178 then (if q < 16605429 then (q == 16575816) else (q == 16605429)) else (if q < 16647237 then (q == 16622178) else (if q < 16687459 then (q == 16647237) else (q == 16687459)))))) else (if q < 16848602 then (if q < 16742735 then (if q < 16706820 then (if q < 16692544 then (q == 16690071) else (q == 16692544)) else (if q < 16707497 then (q == 16706820) else (if q < 16740125 then (q == 16707497) else (q == 16740125)))) else (if q < 16781497 then (if q < 16780409 then (q == 16742735) else (q == 16780409)) else (if q < 16796447 then (q == 16781497) else (if q < 16841757 then (q == 16796447) else (q == 16841757))))) else (if q < 16935958 then (if q < 16906001 then (if q < 16881089 then (q == 16848602) else (q == 16881089)) else (if q < 16922750 then (q == 16906001) else (if q < 16932095 then (q == 16922750) else (q == 16932095)))) else (if q < 16975290 then (if q < 16970205 then (q == 16935958) else (q == 16970205)) else (if q < 16986954 then (q == 16975290) else (if q < 16989566 then (q == 16986954) else (q == 16989566)))))))) else (if q < 17670285 then (if q < 17352964 then (if q < 17141252 then (if q < 17109550 then (if q < 17064627 then (if q < 17020600 then (q == 17013434) else (q == 17020600)) else (if q < 17074312 then (q == 17064627) else (q == 17074312))) else (if q < 17124503 then (if q < 17110938 then (q == 17109550) else (q == 17110938)) else (if q < 17124887 then (q == 17124503) else (if q < 17126976 then (q == 17124887) else (q == 17126976))))) else (if q < 17236530 then (if q < 17211618 then (if q < 17205496 then (q == 17141252) else (q == 17205496)) else (if q < 17218027 then (q == 17211618) else (if q < 17231976 then (q == 17218027) else (q == 17231976)))) else (if q < 17278287 then (if q < 17249292 then (q == 17236530) else (q == 17249292)) else (if q < 17303346 then (q == 17278287) else (if q < 17320095 then (q == 17303346) else (q == 17320095)))))) else (if q < 17531933 then (if q < 17454355 then (if q < 17369713 then (if q < 17367624 then (q == 17352964) else (q == 17367624)) else (if q < 17406956 then (q == 17369713) else (if q < 17437606 then (q == 17406956) else (q == 17437606)))) else (if q < 17518599 then (if q < 17455032 then (q == 17454355) else (q == 17455032)) else (if q < 17519276 then (q == 17518599) else (if q < 17527944 then (q == 17519276) else (q == 17527944))))) else (if q < 17578859 then (if q < 17541893 then (if q < 17536025 then (q == 17531933) else (q == 17536025)) else (if q < 17558642 then (q == 17541893) else (if q < 17562505 then (q == 17558642) else (q == 17562505)))) else (if q < 17612696 then (if q < 17588204 then (q == 17578859) else (q == 17588204)) else (if q < 17650370 then (q == 17612696) else (if q < 17653536 then (q == 17650370) else (q == 17653536))))))) else (if q < 18013291 then (if q < 17861605 then (if q < 17737485 then (if q < 17720736 then (if q < 17672897 then (q == 17670285) else (q == 17672897)) else (if q < 17737101 then (q == 17720736) else (q == 17737101))) else (if q < 17797361 then (if q < 17762013 then (q == 17737485) else (q == 17762013)) else (if q < 17814679 then (q == 17797361) else (if q < 17822273 then (q == 17814679) else (q == 17822273))))) else (if q < 17979511 then (if q < 17874939 then (if q < 17872422 then (q == 17861605) else (q == 17872422)) else (if q < 17953031 then (q == 17874939) else (if q < 17963473 then (q == 17953031) else (q == 17963473)))) else (if q < 17986677 then (if q < 17980899 then (q == 17979511) else (q == 17980899)) else (if q < 17997253 then (q == 17986677) else (if q < 18003426 then (q == 17997253) else (q == 18003426)))))) else (if q < 18244364 then (if q < 18137275 then (if q < 18025822 then (if q < 18023733 then (q == 18013291) else (q == 18023733)) else (if q < 18077015 then (q == 18025822) else (if q < 18115159 then (q == 18077015) else (q == 18115159)))) else (if q < 18188042 then (if q < 18154491 then (q == 18137275) else (q == 18154491)) else (if q < 18192134 then (q == 18188042) else (if q < 18214751 then (q == 18192134) else (q == 18214751))))) else (if q < 18329006 then (if q < 18306479 then (if q < 18286172 then (q == 18244364) else (q == 18286172)) else (if q < 18323228 then (q == 18306479) else (if q < 18326394 then (q == 18323228) else (q == 18326394)))) else (if q < 18380012 then (if q < 18346432 then (q == 18329006) else (q == 18346432)) else (if q < 18397905 then (q == 18380012) else (if q < 18401449 then (q == 18397905) else (q == 18401449))))))))))) else (if q < 25120245 then (if q < 21377284 then (if q < 19771125 then (if q < 19006559 then (if q < 18662758 then (if q < 18569808 then (if q < 18458165 then (if q < 18420432 then (if q < 18419344 then (q == 18418122) else (q == 18419344)) else (if q < 18434871 then (q == 18420432) else (q == 18434871))) else (if q < 18480692 then (if q < 18470788 then (q == 18458165) else (q == 18470788)) else (if q < 18487537 then (q == 18480692) else (if q < 18554281 then (q == 18487537) else (q == 18554281))))) else (if q < 18609140 then (if q < 18572420 then (if q < 18571030 then (q == 18569808) else (q == 18571030)) else (if q < 18574893 then (q == 18572420) else (if q < 18589169 then (q == 18574893) else (q == 18589169)))) else (if q < 18625084 then (if q < 18622474 then (q == 18609140) else (q == 18622474)) else (if q < 18637008 then (q == 18625084) else (if q < 18659535 then (q == 18637008) else (q == 18659535)))))) else (if q < 18848895 then (if q < 18747400 then (if q < 18733124 then (if q < 18697209 then (q == 18662758) else (q == 18697209)) else (if q < 18744788 then (q == 18733124) else (q == 18744788))) else (if q < 18763438 then (if q < 18749873 then (q == 18747400) else (q == 18749873)) else (if q < 18771268 then (q == 18763438) else (if q < 18832146 then (q == 18771268) else (q == 18832146))))) else (if q < 18963330 then (if q < 18899086 then (if q < 18884810 then (q == 18848895) else (q == 18884810)) else (if q < 18902949 then (q == 18899086) else (if q < 18942281 then (q == 18902949) else (q == 18942281)))) else (if q < 18989810 then (if q < 18975861 then (q == 18963330) else (q == 18975861)) else (if q < 18991899 then (q == 18989810) else (if q < 18993287 then (q == 18991899) else (q == 18993287))))))) else (if q < 19335616 then (if q < 19131641 then (if q < 19070763 then (if q < 19054014 then (if q < 19036121 then (q == 19006559) else (q == 19036121)) else (if q < 19057558 then (q == 19054014) else (q == 19057558))) else (if q < 19077929 then (if q < 19076541 then (q == 19070763) else (q == 19076541)) else (if q < 19093967 then (q == 19077929) else (if q < 19127547 then (q == 19093967) else (q == 19127547))))) else (if q < 19289305 then (if q < 19185018 then (if q < 19166879 then (q == 19131641) else (q == 19166879)) else (if q < 19227139 then (q == 19185018) else (if q < 19245278 then (q == 19227139) else (q == 19245278)))) else (if q < 19318867 then (if q < 19293859 then (q == 19289305) else (q == 19293859)) else (if q < 19319955 then (q == 19318867) else (if q < 19320339 then (q == 19319955) else (q == 19320339)))))) else (if q < 19602408 then (if q < 19461208 then (if q < 19400948 then (if q < 19336704 then (q == 19335616) else (q == 19336704)) else (if q < 19410293 then (q == 19400948) else (if q < 19444744 then (q == 19410293) else (q == 19444744)))) else (if q < 19494935 then (if q < 19470553 then (q == 19461208) else (q == 19470553)) else (if q < 19505004 then (q == 19494935) else (if q < 19555195 then (q == 19505004) else (q == 19555195))))) else (if q < 19649396 then (if q < 19619439 then (if q < 19603085 then (q == 19602408) else (q == 19603085)) else (if q < 19619834 then (q == 19619439) else (if q < 19636188 then (q == 19619834) else (q == 19636188)))) else (if q < 19710865 then (if q < 19662668 then (q == 19649396) else (q == 19662668)) else (if q < 19737345 then (q == 19710865) else (if q < 19754094 then (q == 19737345) else (q == 19754094)))))))) else (if q < 20541884 then (if q < 20104266 then (if q < 20002198 then (if q < 19879602 then (if q < 19787750 then (if q < 19783656 then (q == 19771125) else (q == 19783656)) else (if q < 19845822 then (q == 19787750) else (q == 19845822))) else (if q < 19945414 then (if q < 19906082 then (q == 19879602) else (q == 19906082)) else (if q < 19949968 then (q == 19945414) else (if q < 19992813 then (q == 19949968) else (q == 19992813))))) else (if q < 20066402 then (if q < 20036840 then (if q < 20018947 then (q == 20002198) else (q == 20018947)) else (if q < 20044006 then (q == 20036840) else (if q < 20057057 then (q == 20044006) else (q == 20057057)))) else (if q < 20081062 then (if q < 20070391 then (q == 20066402) else (q == 20070391)) else (if q < 20083151 then (q == 20081062) else (if q < 20097100 then (q == 20083151) else (q == 20097100)))))) else (if q < 20383723 then (if q < 20275943 then (if q < 20208743 then (if q < 20192705 then (q == 20104266) else (q == 20192705)) else (if q < 20211355 then (q == 20208743) else (if q < 20245371 then (q == 20211355) else (q == 20245371)))) else (if q < 20332727 then (if q < 20301693 then (q == 20275943) else (q == 20301693)) else (if q < 20347003 then (q == 20332727) else (if q < 20366974 then (q == 20347003) else (q == 20366974))))) else (if q < 20501931 then (if q < 20410203 then (if q < 20386335 then (q == 20383723) else (q == 20386335)) else (if q < 20471081 then (q == 20410203) else (if q < 20475451 then (q == 20471081) else (q == 20475451)))) else (if q < 20521272 then (if q < 20518680 then (q == 20501931) else (q == 20518680)) else (if q < 20535711 then (q == 20521272) else (if q < 20538021 then (q == 20535711) else (q == 20538021))))))) else (if q < 20942852 then (if q < 20692949 then (if q < 20627137 then (if q < 20614796 then (if q < 20579558 then (q == 20541884) else (q == 20579558)) else (if q < 20615473 then (q == 20614796) else (q == 20615473))) else (if q < 20632222 then (if q < 20629749 then (q == 20627137) else (q == 20629749)) else (if q < 20653617 then (q == 20632222) else (if q < 20675056 then (q == 20653617) else (q == 20675056))))) else (if q < 20828597 then (if q < 20716864 then (if q < 20700115 then (q == 20692949) else (q == 20700115)) else (if q < 20749733 then (q == 20716864) else (if q < 20766482 then (q == 20749733) else (q == 20766482)))) else (if q < 20858210 then (if q < 20851801 then (q == 20828597) else (q == 20851801)) else (if q < 20889475 then (q == 20858210) else (if q < 20918470 then (q == 20889475) else (q == 20918470)))))) else (if q < 21133870 then (if q < 21047139 then (if q < 20958890 then (if q < 20957802 then (q == 20942852) else (q == 20957802)) else (if q < 20960278 then (q == 20958890) else (if q < 21003112 then (q == 20960278) else (q == 21003112)))) else (if q < 21093450 then (if q < 21049228 then (q == 21047139) else (q == 21049228)) else (if q < 21094538 then (q == 21093450) else (if q < 21109488 then (q == 21094538) else (q == 21109488))))) else (if q < 21283246 then (if q < 21194130 then (if q < 21158782 then (q == 21133870) else (q == 21158782)) else (if q < 21219042 then (q == 21194130) else (if q < 21235667 then (q == 21219042) else (q == 21235667)))) else (if q < 21288331 then (if q < 21285858 then (q == 21283246) else (q == 21285858)) else (if q < 21302607 then (q == 21288331) else (if q < 21327093 then (q == 21302607) else (q == 21327093))))))))) else (if q < 23084927 then (if q < 22249323 then (if q < 21794674 then (if q < 21531068 then (if q < 21437544 then (if q < 21387353 then (if q < 21377668 then (q == 21377284) else (q == 21377668)) else (if q < 21422591 then (q == 21387353) else (q == 21422591))) else (if q < 21501788 then (if q < 21484757 then (q == 21437544) else (q == 21484757)) else (if q < 21514319 then (q == 21501788) else (if q < 21518537 then (q == 21514319) else (q == 21518537))))) else (if q < 21666005 then (if q < 21545584 then (if q < 21545017 then (q == 21531068) else (q == 21545017)) else (if q < 21562333 then (q == 21545584) else (if q < 21616387 then (q == 21562333) else (q == 21616387)))) else (if q < 21705337 then (if q < 21703248 then (q == 21666005) else (q == 21703248)) else (if q < 21719997 then (q == 21705337) else (if q < 21750647 then (q == 21719997) else (q == 21750647)))))) else (if q < 21985938 then (if q < 21854934 then (if q < 21831640 then (if q < 21814891 then (q == 21794674) else (q == 21814891)) else (if q < 21832317 then (q == 21831640) else (if q < 21840985 then (q == 21832317) else (q == 21840985)))) else (if q < 21966577 then (if q < 21963411 then (q == 21854934) else (q == 21963411)) else (if q < 21969189 then (q == 21966577) else (if q < 21983202 then (q == 21969189) else (q == 21983202))))) else (if q < 22075054 then (if q < 22033777 then (if q < 22033393 then (q == 21985938) else (q == 22033393)) else (if q < 22050142 then (q == 22033777) else (if q < 22059527 then (q == 22050142) else (q == 22059527)))) else (if q < 22127720 then (if q < 22114386 then (q == 22075054) else (q == 22114386)) else (if q < 22140866 then (q == 22127720) else (if q < 22174646 then (q == 22140866) else (q == 22174646))))))) else (if q < 22710946 then (if q < 22467532 then (if q < 22292552 then (if q < 22268684 then (if q < 22266072 then (q == 22249323) else (q == 22266072)) else (if q < 22276514 then (q == 22268684) else (q == 22276514))) else (if q < 22337392 then (if q < 22299718 then (q == 22292552) else (q == 22299718)) else (if q < 22390056 then (q == 22337392) else (if q < 22450783 then (q == 22390056) else (q == 22450783))))) else (if q < 22581787 then (if q < 22528410 then (if q < 22497145 then (q == 22467532) else (q == 22497145)) else (if q < 22557405 then (q == 22528410) else (if q < 22559260 then (q == 22557405) else (q == 22559260)))) else (if q < 22599213 then (if q < 22582464 then (q == 22581787) else (q == 22582464)) else (if q < 22619520 then (q == 22599213) else (if q < 22642047 then (q == 22619520) else (q == 22642047)))))) else (if q < 22885461 then (if q < 22733473 then (if q < 22716724 then (if q < 22715636 then (q == 22710946) else (q == 22715636)) else (if q < 22731163 then (q == 22716724) else (if q < 22732385 then (q == 22731163) else (q == 22732385)))) else (if q < 22807062 then (if q < 22783829 then (q == 22733473) else (q == 22783829)) else (if q < 22825201 then (q == 22807062) else (if q < 22867322 then (q == 22825201) else (q == 22867322))))) else (if q < 23010250 then (if q < 22924793 then (if q < 22922181 then (q == 22885461) else (q == 22922181)) else (if q < 22975799 then (q == 22924793) else (if q < 22993501 then (q == 22975799) else (q == 22993501)))) else (if q < 23046165 then (if q < 23016219 then (q == 23010250) else (q == 23016219)) else (if q < 23060441 then (q == 23046165) else (if q < 23076479 then (q == 23060441) else (q == 23076479)))))))) else (if q < 24026518 then (if q < 23498059 then (if q < 23302851 then (if q < 23242591 then (if q < 23153254 then (if q < 23145187 then (q == 23084927) else (q == 23145187)) else (if q < 23184519 then (q == 23153254) else (q == 23184519))) else (if q < 23276371 then (if q < 23255322 then (q == 23242591) else (q == 23255322)) else (if q < 23288902 then (q == 23276371) else (if q < 23292996 then (q == 23288902) else (q == 23292996))))) else (if q < 23427933 then (if q < 23367055 then (if q < 23304940 then (q == 23302851) else (q == 23304940)) else (if q < 23389582 then (q == 23367055) else (if q < 23427256 then (q == 23389582) else (q == 23427256)))) else (if q < 23463171 then (if q < 23444682 then (q == 23427933) else (q == 23444682)) else (if q < 23479920 then (q == 23463171) else (if q < 23481310 then (q == 23479920) else (q == 23481310)))))) else (if q < 23741036 then (if q < 23632996 then (if q < 23585597 then (if q < 23571648 then (q == 23498059) else (q == 23571648)) else (if q < 23602346 then (q == 23585597) else (if q < 23631908 then (q == 23602346) else (q == 23631908)))) else (if q < 23697240 then (if q < 23672328 then (q == 23632996) else (q == 23672328)) else (if q < 23713989 then (q == 23697240) else (if q < 23723334 then (q == 23713989) else (q == 23723334))))) else (if q < 23915449 then (if q < 23807976 then (if q < 23757785 then (q == 23741036) else (q == 23757785)) else (if q < 23872220 then (q == 23807976) else (if q < 23898700 then (q == 23872220) else (q == 23898700)))) else (if q < 23932480 then (if q < 23916126 then (q == 23915449) else (q == 23916126)) else (if q < 23976327 then (q == 23932480) else (if q < 24023906 then (q == 23976327) else (q == 24023906))))))) else (if q < 24680015 then (if q < 24333132 then (if q < 24158863 then (if q < 24050386 then (if q < 24040531 then (q == 24026518) else (q == 24040531)) else (if q < 24100791 then (q == 24050386) else (q == 24100791))) else (if q < 24254979 then (if q < 24198195 then (q == 24158863) else (q == 24198195)) else (if q < 24258455 then (q == 24254979) else (if q < 24315239 then (q == 24258455) else (q == 24315239))))) else (if q < 24464136 then (if q < 24357047 then (if q < 24349881 then (q == 24333132) else (q == 24349881)) else (if q < 24370098 then (q == 24357047) else (if q < 24379443 then (q == 24370098) else (q == 24379443)))) else (if q < 24597985 then (if q < 24524396 then (q == 24464136) else (q == 24524396)) else (if q < 24614734 then (q == 24597985) else (if q < 24632436 then (q == 24614734) else (q == 24632436)))))) else (if q < 24892599 then (if q < 24784122 then (if q < 24699376 then (if q < 24682627 then (q == 24680015) else (q == 24682627)) else (if q < 24723862 then (q == 24699376) else (if q < 24774053 then (q == 24723862) else (q == 24774053)))) else (if q < 24814972 then (if q < 24788492 then (q == 24784122) else (q == 24788492)) else (if q < 24834313 then (q == 24814972) else (if q < 24875850 then (q == 24834313) else (q == 24875850))))) else (if q < 25005990 then (if q < 24927837 then (if q < 24911088 then (q == 24892599) else (q == 24911088)) else (if q < 24928514 then (q == 24927837) else (if q < 24942790 then (q == 24928514) else (q == 24942790)))) else (if q < 25050830 then (if q < 25013156 then (q == 25005990) else (q == 25013156)) else (if q < 25062774 then (q == 25050830) else (if q < 25066868 then (q == 25062774) else (q == 25066868)))))))))) else (if q < 31106478 then (if q < 27589288 then (if q < 26346434 then (if q < 25623385 then (if q < 25360180 then (if q < 25255893 then (if q < 25202516 then (if q < 25171251 then (q == 25120245) else (q == 25171251)) else (if q < 25210583 then (q == 25202516) else (q == 25210583))) else (if q < 25271931 then (if q < 25270843 then (q == 25255893) else (q == 25270843)) else (if q < 25309605 then (q == 25271931) else (if q < 25345520 then (q == 25309605) else (q == 25345520))))) else (if q < 25471823 then (if q < 25379971 then (if q < 25362269 then (q == 25360180) else (q == 25362269)) else (if q < 25430162 then (q == 25379971) else (if q < 25446911 then (q == 25430162) else (q == 25446911)))) else (if q < 25538639 then (if q < 25488448 then (q == 25471823) else (q == 25488448)) else (if q < 25548708 then (q == 25538639) else (if q < 25598899 then (q == 25548708) else (q == 25598899)))))) else (if q < 25858625 then (if q < 25781049 then (if q < 25690325 then (if q < 25640134 then (q == 25623385) else (q == 25640134)) else (if q < 25754569 then (q == 25690325) else (q == 25754569))) else (if q < 25798365 then (if q < 25797798 then (q == 25781049) else (q == 25797798)) else (if q < 25814829 then (q == 25798365) else (if q < 25827360 then (q == 25814829) else (q == 25827360))))) else (if q < 26107715 then (if q < 25965714 then (if q < 25956029 then (q == 25858625) else (q == 25956029)) else (if q < 26016289 then (q == 25965714) else (if q < 26018378 then (q == 26016289) else (q == 26018378)))) else (if q < 26221970 then (if q < 26127932 then (q == 26107715) else (q == 26127932)) else (if q < 26282230 then (q == 26221970) else (if q < 26296243 then (q == 26282230) else (q == 26296243))))))) else (if q < 26895505 then (if q < 26650433 then (if q < 26453907 then (if q < 26410678 then (if q < 26372568 then (q == 26346434) else (q == 26372568)) else (if q < 26427427 then (q == 26410678) else (q == 26427427))) else (if q < 26562364 then (if q < 26514785 then (q == 26453907) else (q == 26514785)) else (if q < 26564976 then (q == 26562364) else (if q < 26581725 then (q == 26564976) else (q == 26581725))))) else (if q < 26824702 then (if q < 26763824 then (if q < 26689765 then (q == 26650433) else (q == 26689765)) else (if q < 26793437 then (q == 26763824) else (if q < 26810186 then (q == 26793437) else (q == 26810186)))) else (if q < 26872301 then (if q < 26841451 then (q == 26824702) else (q == 26841451)) else (if q < 26878079 then (q == 26872301) else (if q < 26894828 then (q == 26878079) else (q == 26894828)))))) else (if q < 27246282 then (if q < 27067439 then (if q < 26968417 then (if q < 26933179 then (q == 26895505) else (q == 26933179)) else (if q < 27028677 then (q == 26968417) else (if q < 27029765 then (q == 27028677) else (q == 27029765)))) else (if q < 27138242 then (if q < 27120103 then (q == 27067439) else (q == 27120103)) else (if q < 27177574 then (q == 27138242) else (if q < 27237834 then (q == 27177574) else (q == 27237834))))) else (if q < 27397968 then (if q < 27306542 then (if q < 27262320 then (q == 27246282) else (q == 27262320)) else (if q < 27312511 then (q == 27306542) else (if q < 27329260 then (q == 27312511) else (q == 27329260)))) else (if q < 27466295 then (if q < 27437300 then (q == 27397968) else (q == 27437300)) else (if q < 27497560 then (q == 27466295) else (if q < 27555632 then (q == 27497560) else (q == 27555632)))))))) else (if q < 29128631 then (if q < 28336823 then (if q < 27884689 then (if q < 27740297 then (if q < 27680714 then (if q < 27606037 then (q == 27589288) else (q == 27606037)) else (if q < 27723548 then (q == 27680714) else (q == 27723548))) else (if q < 27776212 then (if q < 27740974 then (q == 27740297) else (q == 27740974)) else (if q < 27794351 then (q == 27776212) else (if q < 27838378 then (q == 27794351) else (q == 27838378))))) else (if q < 28054077 then (if q < 27985369 then (if q < 27898638 then (q == 27884689) else (q == 27898638)) else (if q < 28010281 then (q == 27985369) else (if q < 28023043 then (q == 28010281) else (q == 28023043)))) else (if q < 28211741 then (if q < 28185261 then (q == 28054077) else (q == 28185261)) else (if q < 28272619 then (q == 28211741) else (if q < 28289368 then (q == 28272619) else (q == 28289368)))))) else (if q < 28777177 then (if q < 28568020 then (if q < 28353572 then (if q < 28339559 then (q == 28336823) else (q == 28339559)) else (if q < 28494487 then (q == 28353572) else (if q < 28511236 then (q == 28494487) else (q == 28511236)))) else (if q < 28646173 then (if q < 28572114 then (q == 28568020) else (q == 28572114)) else (if q < 28706374 then (q == 28646173) else (if q < 28760428 then (q == 28706374) else (q == 28760428))))) else (if q < 28945477 then (if q < 28885217 then (if q < 28850766 then (q == 28777177) else (q == 28850766)) else (if q < 28911026 then (q == 28885217) else (if q < 28935408 then (q == 28911026) else (q == 28935408)))) else (if q < 29020154 then (if q < 28995668 then (q == 28945477) else (q == 28995668)) else (if q < 29036903 then (q == 29020154) else (if q < 29087094 then (q == 29036903) else (q == 29087094))))))) else (if q < 29801489 then (if q < 29470960 then (if q < 29319649 then (if q < 29224129 then (if q < 29188891 then (q == 29128631) else (q == 29188891)) else (if q < 29228223 then (q == 29224129) else (q == 29228223))) else (if q < 29363871 then (if q < 29362483 then (q == 29319649) else (q == 29362483)) else (if q < 29379909 then (q == 29363871) else (if q < 29433286 then (q == 29379909) else (q == 29433286))))) else (if q < 29658561 then (if q < 29523624 then (if q < 29506875 then (q == 29470960) else (q == 29506875)) else (if q < 29605897 then (q == 29523624) else (if q < 29622646 then (q == 29605897) else (q == 29622646)))) else (if q < 29743203 then (if q < 29693012 then (q == 29658561) else (q == 29693012)) else (if q < 29780877 then (q == 29743203) else (if q < 29784740 then (q == 29780877) else (q == 29784740)))))) else (if q < 30329948 then (if q < 30094090 then (if q < 29936426 then (if q < 29851680 then (q == 29801489) else (q == 29851680)) else (if q < 29975758 then (q == 29936426) else (if q < 30067610 then (q == 29975758) else (q == 30067610)))) else (if q < 30218495 then (if q < 30111406 then (q == 30094090) else (q == 30111406)) else (if q < 30269070 then (q == 30218495) else (if q < 30278755 then (q == 30269070) else (q == 30278755))))) else (if q < 30827826 then (if q < 30723719 then (if q < 30535011 then (q == 30329948) else (q == 30535011)) else (if q < 30767566 then (q == 30723719) else (if q < 30817757 then (q == 30767566) else (q == 30817757)))) else (if q < 30986057 then (if q < 30878017 then (q == 30827826) else (q == 30878017)) else (if q < 31002806 then (q == 30986057) else (if q < 31077483 then (q == 31002806) else (q == 31077483))))))))) else (if q < 35824581 then (if q < 33198258 then (if q < 31902329 then (if q < 31423675 then (if q < 31244832 then (if q < 31191120 then (if q < 31137743 then (q == 31106478) else (q == 31137743)) else (if q < 31228794 then (q == 31191120) else (q == 31228794))) else (if q < 31281458 then (if q < 31246220 then (q == 31244832) else (q == 31246220)) else (if q < 31380480 then (q == 31281458) else (if q < 31419812 then (q == 31380480) else (q == 31419812))))) else (if q < 31625552 then (if q < 31490615 then (if q < 31473866 then (q == 31423675) else (q == 31473866)) else (if q < 31559323 then (q == 31490615) else (if q < 31575361 then (q == 31559323) else (q == 31575361)))) else (if q < 31733592 then (if q < 31663226 then (q == 31625552) else (q == 31663226)) else (if q < 31750341 then (q == 31733592) else (if q < 31842069 then (q == 31750341) else (q == 31842069)))))) else (if q < 32807528 then (if q < 32319335 then (if q < 31993755 then (if q < 31976329 then (q == 31902329) else (q == 31976329)) else (if q < 32036589 then (q == 31993755) else (if q < 32151419 then (q == 32036589) else (q == 32151419)))) else (if q < 32525400 then (if q < 32336084 then (q == 32319335) else (q == 32336084)) else (if q < 32585660 then (q == 32525400) else (if q < 32649864 then (q == 32585660) else (q == 32649864))))) else (if q < 33019415 then (if q < 32868406 then (if q < 32867729 then (q == 32807528) else (q == 32867729)) else (if q < 32885155 then (q == 32868406) else (if q < 33002666 then (q == 32885155) else (q == 33002666)))) else (if q < 33111143 then (if q < 33073469 then (q == 33019415) else (q == 33073469)) else (if q < 33163807 then (q == 33111143) else (if q < 33181509 then (q == 33163807) else (q == 33181509))))))) else (if q < 34288799 then (if q < 33632690 then (if q < 33441672 then (if q < 33302161 then (if q < 33248449 then (q == 33198258) else (q == 33248449)) else (if q < 33333195 then (q == 33302161) else (q == 33333195))) else (if q < 33541264 then (if q < 33481004 then (q == 33441672) else (q == 33481004)) else (if q < 33615264 then (q == 33541264) else (if q < 33615941 then (q == 33615264) else (q == 33615941))))) else (if q < 33858678 then (if q < 33767252 then (if q < 33675524 then (q == 33632690) else (q == 33675524)) else (if q < 33784001 then (q == 33767252) else (if q < 33819916 then (q == 33784001) else (q == 33819916)))) else (if q < 33958270 then (if q < 33918938 then (q == 33858678) else (q == 33918938)) else (if q < 34093918 then (q == 33958270) else (if q < 34097781 then (q == 34093918) else (q == 34097781)))))) else (if q < 35299098 then (if q < 35059995 then (if q < 34531536 then (if q < 34514787 then (q == 34288799) else (q == 34514787)) else (if q < 34642989 then (q == 34531536) else (if q < 34750078 then (q == 34642989) else (q == 34750078)))) else (if q < 35080607 then (if q < 35063858 then (q == 35059995) else (q == 35063858)) else (if q < 35130798 then (q == 35080607) else (if q < 35238838 then (q == 35130798) else (q == 35238838))))) else (if q < 35557873 then (if q < 35406187 then (if q < 35390524 then (q == 35299098) else (q == 35390524)) else (if q < 35497613 then (q == 35406187) else (if q < 35541835 then (q == 35497613) else (q == 35541835)))) else (if q < 35732853 then (if q < 35716104 then (q == 35557873) else (q == 35716104)) else (if q < 35736716 then (q == 35732853) else (if q < 35786907 then (q == 35736716) else (q == 35786907)))))))) else (if q < 39719228 then (if q < 37598453 then (if q < 36838441 then (if q < 36155110 then (if q < 36046633 then (if q < 35976267 then (q == 35824581) else (q == 35976267)) else (if q < 36153722 then (q == 36046633) else (q == 36153722))) else (if q < 36507912 then (if q < 36289370 then (q == 36155110) else (q == 36289370)) else (if q < 36572116 then (q == 36507912) else (if q < 36632376 then (q == 36572116) else (q == 36632376))))) else (if q < 37255447 then (if q < 37164021 then (if q < 37121187 then (q == 36838441) else (q == 37121187)) else (if q < 37180770 then (q == 37164021) else (if q < 37181447 then (q == 37180770) else (q == 37181447)))) else (if q < 37424184 then (if q < 37315707 then (q == 37255447) else (q == 37315707)) else (if q < 37463516 then (q == 37424184) else (if q < 37494550 then (q == 37463516) else (q == 37494550)))))) else (if q < 38211051 then (if q < 37928305 then (if q < 37777296 then (if q < 37615202 then (q == 37598453) else (q == 37615202)) else (if q < 37794045 then (q == 37777296) else (if q < 37911556 then (q == 37794045) else (q == 37911556)))) else (if q < 38020033 then (if q < 37928982 then (q == 37928305) else (q == 37928982)) else (if q < 38080293 then (q == 38020033) else (if q < 38171719 then (q == 38080293) else (q == 38171719))))) else (if q < 39221350 then (if q < 38827828 then (if q < 38271311 then (q == 38211051) else (q == 38271311)) else (if q < 39046370 then (q == 38827828) else (if q < 39063119 then (q == 39046370) else (q == 39063119)))) else (if q < 39376899 then (if q < 39373036 then (q == 39221350) else (q == 39373036)) else (if q < 39551879 then (q == 39376899) else (if q < 39658968 then (q == 39551879) else (q == 39658968))))))) else (if q < 42224597 then (if q < 41103699 then (if q < 40029145 then (if q < 39810654 then (if q < 39793905 then (q == 39719228) else (q == 39793905)) else (if q < 39968885 then (q == 39810654) else (q == 39968885))) else (if q < 40466763 then (if q < 40137622 then (q == 40029145) else (q == 40137622)) else (if q < 40820953 then (q == 40466763) else (if q < 40885157 then (q == 40820953) else (q == 40885157))))) else (if q < 41759808 then (if q < 41434228 then (if q < 41416802 then (q == 41103699) else (q == 41416802)) else (if q < 41477062 then (q == 41434228) else (if q < 41568488 then (q == 41477062) else (q == 41568488)))) else (if q < 41851234 then (if q < 41776557 then (q == 41759808) else (q == 41776557)) else (if q < 41911494 then (q == 41851234) else (if q < 42090337 then (q == 41911494) else (q == 42090337)))))) else (if q < 44281926 then (if q < 43359411 then (if q < 42507343 then (if q < 42333074 then (q == 42224597) else (q == 42333074)) else (if q < 42524092 then (q == 42507343) else (if q < 43299151 then (q == 42524092) else (q == 43299151)))) else (if q < 43955260 then (if q < 43534391 then (q == 43359411) else (q == 43534391)) else (if q < 43972009 then (q == 43955260) else (if q < 44106946 then (q == 43972009) else (q == 44106946))))) else (if q < 46164275 then (if q < 45729843 then (if q < 45416740 then (q == 44281926) else (q == 45416740)) else (if q < 46012589 then (q == 45729843) else (if q < 46072849 then (q == 46012589) else (q == 46072849)))) else (if q < 47612192 then (if q < 46820384 then (q == 46164275) else (q == 46820384)) else (if q < 48268301 then (q == 47612192) else (if q < 50325630 then (q == 48268301) else (q == 50325630))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5Chunk0 : scan (rejectedDemand queries 141896740 9341408 hit5) (upCost.drop 1) 5 69645176 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5Chunk1 : scan (rejectedDemand queries 141896740 9341408 hit5) (upCost.drop 1) 4 67162995 2482181 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 141896740 9341408 hit5) (upCost.drop 0) 5 69645176 0 = false := by
  change scan (rejectedDemand queries 141896740 9341408 hit5) (2482181 :: upCost.drop 1) 5 69645176 0 = false
  exact scan_reassemble (rejectedDemand queries 141896740 9341408 hit5) 2482181 (upCost.drop 1) 5 69645176 0
    (by decide) (by decide) up5Chunk0 up5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 32) 3 50325630 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 32) 2 36353749 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 31) 3 50325630 0 = false := by
  change scan (hit5) (13971881 :: downCost.drop 32) 3 50325630 0 = false
  exact scan_reassemble (hit5) 13971881 (downCost.drop 32) 3 50325630 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 31) 2 36375668 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 30) 3 50325630 0 = false := by
  change scan (hit5) (13949962 :: downCost.drop 31) 3 50325630 0 = false
  exact scan_reassemble (hit5) 13949962 (downCost.drop 31) 3 50325630 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 30) 2 36388112 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 29) 3 50325630 0 = false := by
  change scan (hit5) (13937518 :: downCost.drop 30) 3 50325630 0 = false
  exact scan_reassemble (hit5) 13937518 (downCost.drop 30) 3 50325630 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 29) 2 36432078 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 28) 3 50325630 0 = false := by
  change scan (hit5) (13893552 :: downCost.drop 29) 3 50325630 0 = false
  exact scan_reassemble (hit5) 13893552 (downCost.drop 29) 3 50325630 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 28) 2 36467529 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 27) 3 50325630 0 = false := by
  change scan (hit5) (13858101 :: downCost.drop 28) 3 50325630 0 = false
  exact scan_reassemble (hit5) 13858101 (downCost.drop 28) 3 50325630 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 27) 2 36531212 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 26) 3 50325630 0 = false := by
  change scan (hit5) (13794418 :: downCost.drop 27) 3 50325630 0 = false
  exact scan_reassemble (hit5) 13794418 (downCost.drop 27) 3 50325630 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 26) 2 36638658 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 25) 3 50325630 0 = false := by
  change scan (hit5) (13686972 :: downCost.drop 26) 3 50325630 0 = false
  exact scan_reassemble (hit5) 13686972 (downCost.drop 26) 3 50325630 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 25) 2 36703371 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 24) 3 50325630 0 = false := by
  change scan (hit5) (13622259 :: downCost.drop 25) 3 50325630 0 = false
  exact scan_reassemble (hit5) 13622259 (downCost.drop 25) 3 50325630 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 24) 2 36738748 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 23) 3 50325630 0 = false := by
  change scan (hit5) (13586882 :: downCost.drop 24) 3 50325630 0 = false
  exact scan_reassemble (hit5) 13586882 (downCost.drop 24) 3 50325630 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 23) 2 36815951 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 22) 3 50325630 0 = false := by
  change scan (hit5) (13509679 :: downCost.drop 23) 3 50325630 0 = false
  exact scan_reassemble (hit5) 13509679 (downCost.drop 23) 3 50325630 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 22) 2 36857945 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 21) 3 50325630 0 = false := by
  change scan (hit5) (13467685 :: downCost.drop 22) 3 50325630 0 = false
  exact scan_reassemble (hit5) 13467685 (downCost.drop 22) 3 50325630 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 21) 2 36949150 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 20) 3 50325630 0 = false := by
  change scan (hit5) (13376480 :: downCost.drop 21) 3 50325630 0 = false
  exact scan_reassemble (hit5) 13376480 (downCost.drop 21) 3 50325630 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 20) 2 37353722 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 19) 3 50325630 0 = false := by
  change scan (hit5) (12971908 :: downCost.drop 20) 3 50325630 0 = false
  exact scan_reassemble (hit5) 12971908 (downCost.drop 20) 3 50325630 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 19) 2 37496869 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 18) 3 50325630 0 = false := by
  change scan (hit5) (12828761 :: downCost.drop 19) 3 50325630 0 = false
  exact scan_reassemble (hit5) 12828761 (downCost.drop 19) 3 50325630 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 18) 2 37737600 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 17) 3 50325630 0 = false := by
  change scan (hit5) (12588030 :: downCost.drop 18) 3 50325630 0 = false
  exact scan_reassemble (hit5) 12588030 (downCost.drop 18) 3 50325630 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 17) 2 37825207 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 16) 3 50325630 0 = false := by
  change scan (hit5) (12500423 :: downCost.drop 17) 3 50325630 0 = false
  exact scan_reassemble (hit5) 12500423 (downCost.drop 17) 3 50325630 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 16) 2 38323471 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 15) 3 50325630 0 = false := by
  change scan (hit5) (12002159 :: downCost.drop 16) 3 50325630 0 = false
  exact scan_reassemble (hit5) 12002159 (downCost.drop 16) 3 50325630 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 15) 2 38435976 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 14) 3 50325630 0 = false := by
  change scan (hit5) (11889654 :: downCost.drop 15) 3 50325630 0 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 15) 3 50325630 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 14) 2 38801341 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 13) 3 50325630 0 = false := by
  change scan (hit5) (11524289 :: downCost.drop 14) 3 50325630 0 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 14) 3 50325630 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 13) 2 39211085 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 12) 3 50325630 0 = false := by
  change scan (hit5) (11114545 :: downCost.drop 13) 3 50325630 0 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 13) 3 50325630 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 13) 2 39510604 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 13) 1 28396059 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 12) 2 39510604 10815026 = false := by
  change scan (hit5) (11114545 :: downCost.drop 13) 2 39510604 10815026 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 13) 2 39510604 10815026
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 11) 3 50325630 0 = false := by
  change scan (hit5) (10815026 :: downCost.drop 12) 3 50325630 0 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 12) 3 50325630 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 13) 2 40002057 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 13) 1 28887512 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 12) 2 40002057 10323573 = false := by
  change scan (hit5) (11114545 :: downCost.drop 13) 2 40002057 10323573 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 13) 2 40002057 10323573
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 12) 1 29187031 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 11) 2 40002057 10323573 = false := by
  change scan (hit5) (10815026 :: downCost.drop 12) 2 40002057 10323573 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 12) 2 40002057 10323573
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 10) 3 50325630 0 = false := by
  change scan (hit5) (10323573 :: downCost.drop 11) 3 50325630 0 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 11) 3 50325630 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 13) 2 40547393 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 13) 1 29432848 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 12) 2 40547393 9778237 = false := by
  change scan (hit5) (11114545 :: downCost.drop 13) 2 40547393 9778237 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 13) 2 40547393 9778237
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 12) 1 29732367 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 11) 2 40547393 9778237 = false := by
  change scan (hit5) (10815026 :: downCost.drop 12) 2 40547393 9778237 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 12) 2 40547393 9778237
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 11) 1 30223820 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 10) 2 40547393 9778237 = false := by
  change scan (hit5) (10323573 :: downCost.drop 11) 2 40547393 9778237 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 11) 2 40547393 9778237
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 9) 3 50325630 0 = false := by
  change scan (hit5) (9778237 :: downCost.drop 10) 3 50325630 0 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 10) 3 50325630 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 13) 2 40741799 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 13) 1 29627254 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 12) 2 40741799 9583831 = false := by
  change scan (hit5) (11114545 :: downCost.drop 13) 2 40741799 9583831 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 13) 2 40741799 9583831
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 12) 1 29926773 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 11) 2 40741799 9583831 = false := by
  change scan (hit5) (10815026 :: downCost.drop 12) 2 40741799 9583831 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 12) 2 40741799 9583831
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 11) 1 30418226 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 10) 2 40741799 9583831 = false := by
  change scan (hit5) (10323573 :: downCost.drop 11) 2 40741799 9583831 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 11) 2 40741799 9583831
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 10) 1 30963562 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 9) 2 40741799 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 10) 2 40741799 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 10) 2 40741799 9583831
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 8) 3 50325630 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 9) 3 50325630 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 9) 3 50325630 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 13) 2 41815050 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 13) 1 30700505 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 12) 2 41815050 8510580 = false := by
  change scan (hit5) (11114545 :: downCost.drop 13) 2 41815050 8510580 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 13) 2 41815050 8510580
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 12) 1 31000024 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 11) 2 41815050 8510580 = false := by
  change scan (hit5) (10815026 :: downCost.drop 12) 2 41815050 8510580 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 12) 2 41815050 8510580
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 11) 1 31491477 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 10) 2 41815050 8510580 = false := by
  change scan (hit5) (10323573 :: downCost.drop 11) 2 41815050 8510580 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 11) 2 41815050 8510580
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 10) 1 32036813 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 9) 2 41815050 8510580 = false := by
  change scan (hit5) (9778237 :: downCost.drop 10) 2 41815050 8510580 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 10) 2 41815050 8510580
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 9) 1 32231219 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 8) 2 41815050 8510580 = false := by
  change scan (hit5) (9583831 :: downCost.drop 9) 2 41815050 8510580 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 9) 2 41815050 8510580
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 7) 3 50325630 0 = false := by
  change scan (hit5) (8510580 :: downCost.drop 8) 3 50325630 0 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 8) 3 50325630 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 13) 2 42050986 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 13) 1 30936441 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 12) 2 42050986 8274644 = false := by
  change scan (hit5) (11114545 :: downCost.drop 13) 2 42050986 8274644 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 13) 2 42050986 8274644
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 12) 1 31235960 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 11) 2 42050986 8274644 = false := by
  change scan (hit5) (10815026 :: downCost.drop 12) 2 42050986 8274644 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 12) 2 42050986 8274644
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 11) 1 31727413 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 10) 2 42050986 8274644 = false := by
  change scan (hit5) (10323573 :: downCost.drop 11) 2 42050986 8274644 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 11) 2 42050986 8274644
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 10) 1 32272749 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 9) 2 42050986 8274644 = false := by
  change scan (hit5) (9778237 :: downCost.drop 10) 2 42050986 8274644 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 10) 2 42050986 8274644
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 9) 1 32467155 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 8) 2 42050986 8274644 = false := by
  change scan (hit5) (9583831 :: downCost.drop 9) 2 42050986 8274644 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 9) 2 42050986 8274644
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 8) 1 33540406 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 7) 2 42050986 8274644 = false := by
  change scan (hit5) (8510580 :: downCost.drop 8) 2 42050986 8274644 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 8) 2 42050986 8274644
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 6) 3 50325630 0 = false := by
  change scan (hit5) (8274644 :: downCost.drop 7) 3 50325630 0 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 7) 3 50325630 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 13) 2 42545363 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 13) 1 31430818 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 12) 2 42545363 7780267 = false := by
  change scan (hit5) (11114545 :: downCost.drop 13) 2 42545363 7780267 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 13) 2 42545363 7780267
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 12) 1 31730337 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 11) 2 42545363 7780267 = false := by
  change scan (hit5) (10815026 :: downCost.drop 12) 2 42545363 7780267 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 12) 2 42545363 7780267
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 11) 1 32221790 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 10) 2 42545363 7780267 = false := by
  change scan (hit5) (10323573 :: downCost.drop 11) 2 42545363 7780267 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 11) 2 42545363 7780267
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 10) 1 32767126 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 9) 2 42545363 7780267 = false := by
  change scan (hit5) (9778237 :: downCost.drop 10) 2 42545363 7780267 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 10) 2 42545363 7780267
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 9) 1 32961532 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 8) 2 42545363 7780267 = false := by
  change scan (hit5) (9583831 :: downCost.drop 9) 2 42545363 7780267 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 9) 2 42545363 7780267
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 8) 1 34034783 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 7) 2 42545363 7780267 = false := by
  change scan (hit5) (8510580 :: downCost.drop 8) 2 42545363 7780267 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 8) 2 42545363 7780267
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 7) 1 34270719 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 6) 2 42545363 7780267 = false := by
  change scan (hit5) (8274644 :: downCost.drop 7) 2 42545363 7780267 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 7) 2 42545363 7780267
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 5) 3 50325630 0 = false := by
  change scan (hit5) (7780267 :: downCost.drop 6) 3 50325630 0 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 6) 3 50325630 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 13) 2 42804116 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 13) 1 31689571 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 12) 2 42804116 7521514 = false := by
  change scan (hit5) (11114545 :: downCost.drop 13) 2 42804116 7521514 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 13) 2 42804116 7521514
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 12) 1 31989090 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 11) 2 42804116 7521514 = false := by
  change scan (hit5) (10815026 :: downCost.drop 12) 2 42804116 7521514 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 12) 2 42804116 7521514
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 11) 1 32480543 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 10) 2 42804116 7521514 = false := by
  change scan (hit5) (10323573 :: downCost.drop 11) 2 42804116 7521514 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 11) 2 42804116 7521514
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 10) 1 33025879 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 9) 2 42804116 7521514 = false := by
  change scan (hit5) (9778237 :: downCost.drop 10) 2 42804116 7521514 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 10) 2 42804116 7521514
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 9) 1 33220285 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 8) 2 42804116 7521514 = false := by
  change scan (hit5) (9583831 :: downCost.drop 9) 2 42804116 7521514 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 9) 2 42804116 7521514
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 8) 1 34293536 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 7) 2 42804116 7521514 = false := by
  change scan (hit5) (8510580 :: downCost.drop 8) 2 42804116 7521514 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 8) 2 42804116 7521514
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 7) 1 34529472 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 6) 2 42804116 7521514 = false := by
  change scan (hit5) (8274644 :: downCost.drop 7) 2 42804116 7521514 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 7) 2 42804116 7521514
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 6) 1 35023849 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 5) 2 42804116 7521514 = false := by
  change scan (hit5) (7780267 :: downCost.drop 6) 2 42804116 7521514 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 6) 2 42804116 7521514
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 4) 3 50325630 0 = false := by
  change scan (hit5) (7521514 :: downCost.drop 5) 3 50325630 0 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 5) 3 50325630 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 13) 2 44528617 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 13) 1 33414072 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 12) 2 44528617 5797013 = false := by
  change scan (hit5) (11114545 :: downCost.drop 13) 2 44528617 5797013 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 13) 2 44528617 5797013
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 12) 1 33713591 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 11) 2 44528617 5797013 = false := by
  change scan (hit5) (10815026 :: downCost.drop 12) 2 44528617 5797013 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 12) 2 44528617 5797013
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 11) 1 34205044 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 10) 2 44528617 5797013 = false := by
  change scan (hit5) (10323573 :: downCost.drop 11) 2 44528617 5797013 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 11) 2 44528617 5797013
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 10) 1 34750380 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 9) 2 44528617 5797013 = false := by
  change scan (hit5) (9778237 :: downCost.drop 10) 2 44528617 5797013 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 10) 2 44528617 5797013
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 9) 1 34944786 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 8) 2 44528617 5797013 = false := by
  change scan (hit5) (9583831 :: downCost.drop 9) 2 44528617 5797013 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 9) 2 44528617 5797013
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 8) 1 36018037 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 7) 2 44528617 5797013 = false := by
  change scan (hit5) (8510580 :: downCost.drop 8) 2 44528617 5797013 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 8) 2 44528617 5797013
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 7) 1 36253973 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 6) 2 44528617 5797013 = false := by
  change scan (hit5) (8274644 :: downCost.drop 7) 2 44528617 5797013 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 7) 2 44528617 5797013
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 6) 1 36748350 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 5) 2 44528617 5797013 = false := by
  change scan (hit5) (7780267 :: downCost.drop 6) 2 44528617 5797013 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 6) 2 44528617 5797013
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 5) 1 37007103 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 4) 2 44528617 5797013 = false := by
  change scan (hit5) (7521514 :: downCost.drop 5) 2 44528617 5797013 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 5) 2 44528617 5797013
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 3) 3 50325630 0 = false := by
  change scan (hit5) (5797013 :: downCost.drop 4) 3 50325630 0 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 4) 3 50325630 0
    (by decide) (by decide) down5Chunk128 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 13) 2 46573842 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 13) 1 35459297 14866333 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 12) 2 46573842 3751788 = false := by
  change scan (hit5) (11114545 :: downCost.drop 13) 2 46573842 3751788 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 13) 2 46573842 3751788
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 12) 1 35758816 14566814 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 11) 2 46573842 3751788 = false := by
  change scan (hit5) (10815026 :: downCost.drop 12) 2 46573842 3751788 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 12) 2 46573842 3751788
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 11) 1 36250269 14075361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 10) 2 46573842 3751788 = false := by
  change scan (hit5) (10323573 :: downCost.drop 11) 2 46573842 3751788 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 11) 2 46573842 3751788
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 10) 1 36795605 13530025 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 9) 2 46573842 3751788 = false := by
  change scan (hit5) (9778237 :: downCost.drop 10) 2 46573842 3751788 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 10) 2 46573842 3751788
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 9) 1 36990011 13335619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 8) 2 46573842 3751788 = false := by
  change scan (hit5) (9583831 :: downCost.drop 9) 2 46573842 3751788 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 9) 2 46573842 3751788
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 8) 1 38063262 12262368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 7) 2 46573842 3751788 = false := by
  change scan (hit5) (8510580 :: downCost.drop 8) 2 46573842 3751788 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 8) 2 46573842 3751788
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 7) 1 38299198 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 6) 2 46573842 3751788 = false := by
  change scan (hit5) (8274644 :: downCost.drop 7) 2 46573842 3751788 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 7) 2 46573842 3751788
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 6) 1 38793575 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 5) 2 46573842 3751788 = false := by
  change scan (hit5) (7780267 :: downCost.drop 6) 2 46573842 3751788 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 6) 2 46573842 3751788
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 5) 1 39052328 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 4) 2 46573842 3751788 = false := by
  change scan (hit5) (7521514 :: downCost.drop 5) 2 46573842 3751788 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 5) 2 46573842 3751788
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 4) 1 40776829 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 3) 2 46573842 3751788 = false := by
  change scan (hit5) (5797013 :: downCost.drop 4) 2 46573842 3751788 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 4) 2 46573842 3751788
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 2) 3 50325630 0 = false := by
  change scan (hit5) (3751788 :: downCost.drop 3) 3 50325630 0 = false
  exact scan_reassemble (hit5) 3751788 (downCost.drop 3) 3 50325630 0
    (by decide) (by decide) down5Chunk148 down5Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 13) 2 47333277 2992353 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 13) 1 36218732 14106898 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 12) 2 47333277 2992353 = false := by
  change scan (hit5) (11114545 :: downCost.drop 13) 2 47333277 2992353 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 13) 2 47333277 2992353
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 12) 1 36518251 13807379 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 11) 2 47333277 2992353 = false := by
  change scan (hit5) (10815026 :: downCost.drop 12) 2 47333277 2992353 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 12) 2 47333277 2992353
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 11) 1 37009704 13315926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 10) 2 47333277 2992353 = false := by
  change scan (hit5) (10323573 :: downCost.drop 11) 2 47333277 2992353 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 11) 2 47333277 2992353
    (by decide) (by decide) down5Chunk175 down5Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 10) 1 37555040 12770590 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 9) 2 47333277 2992353 = false := by
  change scan (hit5) (9778237 :: downCost.drop 10) 2 47333277 2992353 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 10) 2 47333277 2992353
    (by decide) (by decide) down5Chunk177 down5Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 9) 1 37749446 12576184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 8) 2 47333277 2992353 = false := by
  change scan (hit5) (9583831 :: downCost.drop 9) 2 47333277 2992353 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 9) 2 47333277 2992353
    (by decide) (by decide) down5Chunk179 down5Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan (hit5) (downCost.drop 8) 1 38822697 11502933 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan (hit5) (downCost.drop 7) 2 47333277 2992353 = false := by
  change scan (hit5) (8510580 :: downCost.drop 8) 2 47333277 2992353 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 8) 2 47333277 2992353
    (by decide) (by decide) down5Chunk181 down5Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan (hit5) (downCost.drop 7) 1 39058633 11266997 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan (hit5) (downCost.drop 6) 2 47333277 2992353 = false := by
  change scan (hit5) (8274644 :: downCost.drop 7) 2 47333277 2992353 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 7) 2 47333277 2992353
    (by decide) (by decide) down5Chunk183 down5Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan (hit5) (downCost.drop 6) 1 39553010 10772620 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan (hit5) (downCost.drop 5) 2 47333277 2992353 = false := by
  change scan (hit5) (7780267 :: downCost.drop 6) 2 47333277 2992353 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 6) 2 47333277 2992353
    (by decide) (by decide) down5Chunk185 down5Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk188 : scan (hit5) (downCost.drop 5) 1 39811763 10513867 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk189 : scan (hit5) (downCost.drop 4) 2 47333277 2992353 = false := by
  change scan (hit5) (7521514 :: downCost.drop 5) 2 47333277 2992353 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 5) 2 47333277 2992353
    (by decide) (by decide) down5Chunk187 down5Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk190 : scan (hit5) (downCost.drop 4) 1 41536264 8789366 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk191 : scan (hit5) (downCost.drop 3) 2 47333277 2992353 = false := by
  change scan (hit5) (5797013 :: downCost.drop 4) 2 47333277 2992353 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 4) 2 47333277 2992353
    (by decide) (by decide) down5Chunk189 down5Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk192 : scan (hit5) (downCost.drop 3) 1 43581489 6744141 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk193 : scan (hit5) (downCost.drop 2) 2 47333277 2992353 = false := by
  change scan (hit5) (3751788 :: downCost.drop 3) 2 47333277 2992353 = false
  exact scan_reassemble (hit5) 3751788 (downCost.drop 3) 2 47333277 2992353
    (by decide) (by decide) down5Chunk191 down5Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk194 : scan (hit5) (downCost.drop 1) 3 50325630 0 = false := by
  change scan (hit5) (2992353 :: downCost.drop 2) 3 50325630 0 = false
  exact scan_reassemble (hit5) 2992353 (downCost.drop 2) 3 50325630 0
    (by decide) (by decide) down5Chunk170 down5Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk195 : scan (hit5) (downCost.drop 13) 2 47728363 2597267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk196 : scan (hit5) (downCost.drop 13) 1 36613818 13711812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk197 : scan (hit5) (downCost.drop 12) 2 47728363 2597267 = false := by
  change scan (hit5) (11114545 :: downCost.drop 13) 2 47728363 2597267 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 13) 2 47728363 2597267
    (by decide) (by decide) down5Chunk195 down5Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk198 : scan (hit5) (downCost.drop 12) 1 36913337 13412293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk199 : scan (hit5) (downCost.drop 11) 2 47728363 2597267 = false := by
  change scan (hit5) (10815026 :: downCost.drop 12) 2 47728363 2597267 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 12) 2 47728363 2597267
    (by decide) (by decide) down5Chunk197 down5Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk200 : scan (hit5) (downCost.drop 11) 1 37404790 12920840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk201 : scan (hit5) (downCost.drop 10) 2 47728363 2597267 = false := by
  change scan (hit5) (10323573 :: downCost.drop 11) 2 47728363 2597267 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 11) 2 47728363 2597267
    (by decide) (by decide) down5Chunk199 down5Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk202 : scan (hit5) (downCost.drop 10) 1 37950126 12375504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk203 : scan (hit5) (downCost.drop 9) 2 47728363 2597267 = false := by
  change scan (hit5) (9778237 :: downCost.drop 10) 2 47728363 2597267 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 10) 2 47728363 2597267
    (by decide) (by decide) down5Chunk201 down5Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk204 : scan (hit5) (downCost.drop 9) 1 38144532 12181098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk205 : scan (hit5) (downCost.drop 8) 2 47728363 2597267 = false := by
  change scan (hit5) (9583831 :: downCost.drop 9) 2 47728363 2597267 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 9) 2 47728363 2597267
    (by decide) (by decide) down5Chunk203 down5Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk206 : scan (hit5) (downCost.drop 8) 1 39217783 11107847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk207 : scan (hit5) (downCost.drop 7) 2 47728363 2597267 = false := by
  change scan (hit5) (8510580 :: downCost.drop 8) 2 47728363 2597267 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 8) 2 47728363 2597267
    (by decide) (by decide) down5Chunk205 down5Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk208 : scan (hit5) (downCost.drop 7) 1 39453719 10871911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk209 : scan (hit5) (downCost.drop 6) 2 47728363 2597267 = false := by
  change scan (hit5) (8274644 :: downCost.drop 7) 2 47728363 2597267 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 7) 2 47728363 2597267
    (by decide) (by decide) down5Chunk207 down5Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk210 : scan (hit5) (downCost.drop 6) 1 39948096 10377534 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk211 : scan (hit5) (downCost.drop 5) 2 47728363 2597267 = false := by
  change scan (hit5) (7780267 :: downCost.drop 6) 2 47728363 2597267 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 6) 2 47728363 2597267
    (by decide) (by decide) down5Chunk209 down5Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk212 : scan (hit5) (downCost.drop 5) 1 40206849 10118781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk213 : scan (hit5) (downCost.drop 4) 2 47728363 2597267 = false := by
  change scan (hit5) (7521514 :: downCost.drop 5) 2 47728363 2597267 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 5) 2 47728363 2597267
    (by decide) (by decide) down5Chunk211 down5Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk214 : scan (hit5) (downCost.drop 4) 1 41931350 8394280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk215 : scan (hit5) (downCost.drop 3) 2 47728363 2597267 = false := by
  change scan (hit5) (5797013 :: downCost.drop 4) 2 47728363 2597267 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 4) 2 47728363 2597267
    (by decide) (by decide) down5Chunk213 down5Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk216 : scan (hit5) (downCost.drop 3) 1 43976575 6349055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk217 : scan (hit5) (downCost.drop 2) 2 47728363 2597267 = false := by
  change scan (hit5) (3751788 :: downCost.drop 3) 2 47728363 2597267 = false
  exact scan_reassemble (hit5) 3751788 (downCost.drop 3) 2 47728363 2597267
    (by decide) (by decide) down5Chunk215 down5Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk218 : scan (hit5) (downCost.drop 2) 1 44736010 5589620 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk219 : scan (hit5) (downCost.drop 1) 2 47728363 2597267 = false := by
  change scan (hit5) (2992353 :: downCost.drop 2) 2 47728363 2597267 = false
  exact scan_reassemble (hit5) 2992353 (downCost.drop 2) 2 47728363 2597267
    (by decide) (by decide) down5Chunk217 down5Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 50325630 0 = false := by
  change scan (hit5) (2597267 :: downCost.drop 1) 3 50325630 0 = false
  exact scan_reassemble (hit5) 2597267 (downCost.drop 1) 3 50325630 0
    (by decide) (by decide) down5Chunk194 down5Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 141896740 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 141896740 78986584 3 5 9341408 28660954 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([2597267,2992353,3751788] : List ℕ).toFinset downCost.toFinset 3 3751788 9341408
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := SparseExchangePoints.answer
