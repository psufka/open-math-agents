import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

import Mathlib.Tactic.Eval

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


private def downCost : List ℕ := [1775446,2597267,2992353,3751788,5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 140582102+80301222 := by decide +kernel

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
private def hit3 (q : ℕ) : Bool := (if q < 23709160 then (if q < 13265017 then (if q < 8793745 then (if q < 6483849 then (if q < 5245554 then (if q < 4790621 then (if q < 4564219 then (if q < 4455931 then (if q < 4402650 then (if q < 4400040 then (q == 4373615) else (q == 4400040)) else (if q < 4402652 then (q == 4402650) else (q == 4402652))) else (if q < 4480704 then (if q < 4472680 then (q == 4455931) else (q == 4472680)) else (if q < 4488241 then (q == 4480704) else (q == 4488241)))) else (if q < 4631113 then (if q < 4589445 then (if q < 4572696 then (q == 4564219) else (q == 4572696)) else (if q < 4624479 then (q == 4589445) else (q == 4624479))) else (if q < 4715944 then (if q < 4655684 then (q == 4631113) else (q == 4655684)) else (if q < 4733181 then (q == 4715944) else (q == 4733181))))) else (if q < 5041485 then (if q < 4915025 then (if q < 4835124 then (if q < 4807370 then (q == 4790621) else (q == 4807370)) else (if q < 4903131 then (q == 4835124) else (q == 4903131))) else (if q < 4989422 then (if q < 4929162 then (q == 4915025) else (q == 4929162)) else (if q < 5006451 then (q == 4989422) else (q == 5006451)))) else (if q < 5128789 then (if q < 5084584 then (if q < 5066711 then (q == 5041485) else (q == 5066711)) else (if q < 5112288 then (q == 5084584) else (q == 5112288))) else (if q < 5150187 then (if q < 5137248 then (q == 5128789) else (q == 5137248)) else (if q < 5217883 then (q == 5150187) else (if q < 5220328 then (q == 5217883) else (q == 5220328))))))) else (if q < 5801201 then (if q < 5529678 then (if q < 5415113 then (if q < 5372014 then (if q < 5342274 then (q == 5245554) else (q == 5342274)) else (if q < 5380651 then (q == 5372014) else (q == 5380651))) else (if q < 5465304 then (if q < 5463479 then (q == 5415113) else (q == 5463479)) else (if q < 5500629 then (q == 5465304) else (q == 5500629)))) else (if q < 5682021 then (if q < 5662560 then (if q < 5585271 then (q == 5529678) else (q == 5585271)) else (if q < 5676054 then (q == 5662560) else (q == 5676054))) else (if q < 5736314 then (if q < 5697859 then (q == 5682021) else (q == 5697859)) else (if q < 5736957 then (q == 5736314) else (q == 5736957))))) else (if q < 6230514 then (if q < 6012550 then (if q < 5832119 then (if q < 5812120 then (q == 5801201) else (q == 5812120)) else (if q < 5847957 then (q == 5832119) else (q == 5847957))) else (if q < 6130703 then (if q < 6094866 then (q == 6012550) else (q == 6094866)) else (if q < 6211631 then (q == 6130703) else (q == 6211631)))) else (if q < 6262824 then (if q < 6246075 then (if q < 6238538 then (q == 6230514) else (q == 6238538)) else (if q < 6255287 then (q == 6246075) else (q == 6255287))) else (if q < 6393039 then (if q < 6332163 then (q == 6262824) else (q == 6332163)) else (if q < 6429556 then (q == 6393039) else (if q < 6454368 then (q == 6429556) else (q == 6454368)))))))) else (if q < 7467620 then (if q < 6918933 then (if q < 6688442 then (if q < 6538033 then (if q < 6489402 then (if q < 6486459 then (q == 6483849) else (q == 6486459)) else (if q < 6514628 then (q == 6489402) else (q == 6514628))) else (if q < 6598104 then (if q < 6542066 then (q == 6538033) else (q == 6542066)) else (if q < 6598293 then (q == 6598104) else (q == 6598293)))) else (if q < 6819931 then (if q < 6748702 then (if q < 6717473 then (q == 6688442) else (q == 6717473)) else (if q < 6797374 then (q == 6748702) else (q == 6797374))) else (if q < 6886623 then (if q < 6870122 then (q == 6819931) else (q == 6870122)) else (if q < 6911396 then (q == 6886623) else (q == 6911396))))) else (if q < 7184874 then (if q < 7104239 then (if q < 7100108 then (if q < 6979811 then (q == 6918933) else (q == 6979811)) else (if q < 7102677 then (q == 7100108) else (q == 7102677))) else (if q < 7127903 then (if q < 7110477 then (q == 7104239) else (q == 7110477)) else (if q < 7141913 then (q == 7127903) else (q == 7141913)))) else (if q < 7262163 then (if q < 7236937 then (if q < 7194142 then (q == 7184874) else (q == 7194142)) else (if q < 7258463 then (q == 7236937) else (q == 7258463))) else (if q < 7344551 then (if q < 7275212 then (q == 7262163) else (q == 7275212)) else (if q < 7345828 then (q == 7344551) else (if q < 7455693 then (q == 7345828) else (q == 7455693))))))) else (if q < 8128551 then (if q < 7877473 then (if q < 7727346 then (if q < 7496237 then (if q < 7472442 then (q == 7467620) else (q == 7472442)) else (if q < 7544909 then (q == 7496237) else (q == 7544909))) else (if q < 7852700 then (if q < 7798022 then (q == 7727346) else (q == 7798022)) else (if q < 7869449 then (q == 7852700) else (q == 7869449)))) else (if q < 7905286 then (if q < 7888537 then (if q < 7885010 then (q == 7877473) else (q == 7885010)) else (if q < 7889448 then (q == 7888537) else (q == 7889448))) else (if q < 7931766 then (if q < 7931321 then (q == 7905286) else (q == 7931321)) else (if q < 7949708 then (q == 7931766) else (q == 7949708))))) else (if q < 8525558 then (if q < 8360030 then (if q < 8295867 then (if q < 8214512 then (q == 8128551) else (q == 8214512)) else (if q < 8356127 then (q == 8295867) else (q == 8356127))) else (if q < 8476848 then (if q < 8475307 then (q == 8360030) else (q == 8475307)) else (if q < 8509057 then (q == 8476848) else (q == 8509057)))) else (if q < 8561395 then (if q < 8546731 then (if q < 8545557 then (q == 8525558) else (q == 8545557)) else (if q < 8555208 then (q == 8546731) else (q == 8555208))) else (if q < 8655433 then (if q < 8571957 then (q == 8561395) else (q == 8571957)) else (if q < 8715693 then (q == 8655433) else (if q < 8768972 then (q == 8715693) else (q == 8768972))))))))) else (if q < 10864389 then (if q < 9898312 then (if q < 9226900 then (if q < 8968725 then (if q < 8885737 then (if q < 8860511 then (if q < 8801282 then (q == 8793745) else (q == 8801282)) else (if q < 8877260 then (q == 8860511) else (q == 8877260))) else (if q < 8944154 then (if q < 8897398 then (q == 8885737) else (q == 8897398)) else (if q < 8951976 then (q == 8944154) else (q == 8951976)))) else (if q < 9167806 then (if q < 9094628 then (if q < 8992826 then (q == 8968725) else (q == 8992826)) else (if q < 9103662 then (q == 9094628) else (q == 9103662))) else (if q < 9202840 then (if q < 9175263 then (q == 9167806) else (q == 9175263)) else (if q < 9225454 then (q == 9202840) else (q == 9225454))))) else (if q < 9354526 then (if q < 9302743 then (if q < 9242203 then (if q < 9228066 then (q == 9226900) else (q == 9228066)) else (if q < 9294266 then (q == 9242203) else (q == 9294266))) else (if q < 9319492 then (if q < 9311542 then (q == 9302743) else (q == 9311542)) else (if q < 9337365 then (q == 9319492) else (q == 9337365)))) else (if q < 9527472 then (if q < 9397625 then (if q < 9363163 then (q == 9354526) else (q == 9363163)) else (if q < 9463228 then (q == 9397625) else (q == 9463228))) else (if q < 9680371 then (if q < 9533369 then (q == 9527472) else (q == 9533369)) else (if q < 9693692 then (q == 9680371) else (if q < 9813670 then (q == 9693692) else (q == 9813670))))))) else (if q < 10443744 then (if q < 10010900 then (if q < 9975601 then (if q < 9950375 then (if q < 9934802 then (q == 9898312) else (q == 9934802)) else (if q < 9972346 then (q == 9950375) else (q == 9972346))) else (if q < 9993474 then (if q < 9989095 then (q == 9975601) else (q == 9989095)) else (if q < 9995062 then (q == 9993474) else (q == 9995062)))) else (if q < 10194143 then (if q < 10114242 then (if q < 10110698 then (q == 10010900) else (q == 10110698)) else (if q < 10145160 then (q == 10114242) else (q == 10145160))) else (if q < 10407907 then (if q < 10375551 then (q == 10194143) else (q == 10375551)) else (if q < 10427906 then (q == 10407907) else (q == 10427906))))) else (if q < 10706080 then (if q < 10551579 then (if q < 10499446 then (if q < 10443839 then (q == 10443744) else (q == 10443839)) else (if q < 10524672 then (q == 10499446) else (q == 10524672))) else (if q < 10590911 then (if q < 10559116 then (q == 10551579) else (q == 10559116)) else (if q < 10645204 then (q == 10590911) else (q == 10645204)))) else (if q < 10750660 then (if q < 10742183 then (if q < 10706082 then (q == 10706080) else (q == 10706082)) else (if q < 10742597 then (q == 10742183) else (q == 10742597))) else (if q < 10802443 then (if q < 10767409 then (q == 10750660) else (q == 10767409)) else (if q < 10834325 then (q == 10802443) else (if q < 10851074 then (q == 10834325) else (q == 10851074)))))))) else (if q < 12040387 then (if q < 11453617 then (if q < 11123086 then (if q < 11001483 then (if q < 10941678 then (if q < 10911145 then (q == 10864389) else (q == 10911145)) else (if q < 10984734 then (q == 10941678) else (q == 10984734))) else (if q < 11085189 then (if q < 11050155 then (q == 11001483) else (q == 11050155)) else (if q < 11110415 then (q == 11085189) else (q == 11110415)))) else (if q < 11398292 then (if q < 11232592 then (if q < 11193891 then (q == 11123086) else (q == 11193891)) else (if q < 11292852 then (q == 11232592) else (q == 11292852))) else (if q < 11423518 then (if q < 11415718 then (q == 11398292) else (q == 11415718)) else (if q < 11438205 then (q == 11423518) else (q == 11438205))))) else (if q < 11657592 then (if q < 11549978 then (if q < 11456227 then (if q < 11454954 then (q == 11453617) else (q == 11454954)) else (if q < 11507183 then (q == 11456227) else (q == 11507183))) else (if q < 11571504 then (if q < 11558615 then (q == 11549978) else (q == 11558615)) else (if q < 11611281 then (q == 11571504) else (q == 11611281)))) else (if q < 11780661 then (if q < 11709858 then (if q < 11706264 then (q == 11657592) else (q == 11706264)) else (if q < 11768734 then (q == 11709858) else (q == 11768734))) else (if q < 11857950 then (if q < 11832724 then (q == 11780661) else (q == 11832724)) else (if q < 11875823 then (q == 11857950) else (if q < 11888701 then (q == 11875823) else (q == 11888701))))))) else (if q < 12623669 then (if q < 12202489 then (if q < 12185740 then (if q < 12111063 then (if q < 12050803 then (q == 12040387) else (q == 12050803)) else (if q < 12165741 then (q == 12111063) else (q == 12165741))) else (if q < 12198051 then (if q < 12190514 then (q == 12185740) else (q == 12190514)) else (if q < 12201578 then (q == 12198051) else (q == 12201578)))) else (if q < 12473260 then (if q < 12389595 then (if q < 12342542 then (q == 12202489) else (q == 12342542)) else (if q < 12459360 then (q == 12389595) else (q == 12459360))) else (if q < 12571003 then (if q < 12527553 then (q == 12473260) else (q == 12527553)) else (if q < 12608908 then (q == 12571003) else (q == 12608908))))) else (if q < 12901534 then (if q < 12843023 then (if q < 12789889 then (if q < 12673071 then (q == 12623669) else (q == 12673071)) else (if q < 12807989 then (q == 12789889) else (q == 12807989))) else (if q < 12859772 then (if q < 12858598 then (q == 12843023) else (q == 12858598)) else (if q < 12868249 then (q == 12859772) else (q == 12868249)))) else (if q < 13090077 then (if q < 12968474 then (if q < 12951725 then (q == 12901534) else (q == 12951725)) else (if q < 13077140 then (q == 12968474) else (q == 13077140))) else (if q < 13173552 then (if q < 13157775 then (q == 13090077) else (q == 13157775)) else (if q < 13206895 then (q == 13173552) else (if q < 13210439 then (q == 13206895) else (q == 13210439)))))))))) else (if q < 17986030 then (if q < 15436129 then (if q < 14446924 then (if q < 13633657 then (if q < 13515881 then (if q < 13455621 then (if q < 13305867 then (if q < 13280641 then (q == 13265017) else (q == 13280641)) else (if q < 13407669 then (q == 13305867) else (q == 13407669))) else (if q < 13480847 then (if q < 13464098 then (q == 13455621) else (q == 13464098)) else (if q < 13488304 then (q == 13480847) else (q == 13488304)))) else (if q < 13607307 then (if q < 13539941 then (if q < 13538495 then (q == 13515881) else (q == 13538495)) else (if q < 13590558 then (q == 13539941) else (q == 13590558))) else (if q < 13615944 then (if q < 13615784 then (q == 13607307) else (q == 13615784)) else (if q < 13624583 then (q == 13615944) else (q == 13624583))))) else (if q < 13993412 then (if q < 13824675 then (if q < 13676204 then (if q < 13650406 then (q == 13633657) else (q == 13650406)) else (if q < 13771050 then (q == 13676204) else (q == 13771050))) else (if q < 13905310 then (if q < 13840513 then (q == 13824675) else (q == 13840513)) else (if q < 13933152 then (q == 13905310) else (q == 13933152)))) else (if q < 14272053 then (if q < 14247843 then (if q < 14231094 then (q == 13993412) else (q == 14231094)) else (if q < 14263416 then (q == 14247843) else (q == 14263416))) else (if q < 14306515 then (if q < 14285387 then (q == 14272053) else (q == 14285387)) else (if q < 14423739 then (q == 14306515) else (if q < 14426351 then (q == 14423739) else (q == 14426351))))))) else (if q < 15055224 then (if q < 14688592 then (if q < 14589261 then (if q < 14507184 then (if q < 14481958 then (q == 14446924) else (q == 14481958)) else (if q < 14537994 then (q == 14507184) else (q == 14537994))) else (if q < 14628332 then (if q < 14590660 then (q == 14589261) else (q == 14590660)) else (if q < 14654812 then (q == 14628332) else (q == 14654812)))) else (if q < 14903952 then (if q < 14756880 then (if q < 14740947 then (q == 14688592) else (q == 14740947)) else (if q < 14812487 then (q == 14756880) else (q == 14812487))) else (if q < 15019123 then (if q < 14958863 then (q == 14903952) else (q == 14958863)) else (if q < 15038475 then (q == 15019123) else (q == 15038475))))) else (if q < 15254719 then (if q < 15173886 then (if q < 15103033 then (if q < 15063701 then (q == 15055224) else (q == 15063701)) else (if q < 15147366 then (q == 15103033) else (q == 15147366))) else (if q < 15215104 then (if q < 15177430 then (q == 15173886) else (q == 15177430)) else (if q < 15229493 then (q == 15215104) else (q == 15229493)))) else (if q < 15337970 then (if q < 15284441 then (if q < 15272592 then (q == 15254719) else (q == 15272592)) else (if q < 15297775 then (q == 15284441) else (q == 15297775))) else (if q < 15363196 then (if q < 15346447 then (q == 15337970) else (q == 15346447)) else (if q < 15398230 then (q == 15363196) else (if q < 15436127 then (q == 15398230) else (q == 15436127)))))))) else (if q < 16772401 then (if q < 16019305 then (if q < 15751246 then (if q < 15545633 then (if q < 15506932 then (if q < 15438739 then (q == 15436129) else (q == 15438739)) else (if q < 15528884 then (q == 15506932) else (q == 15528884))) else (if q < 15690986 then (if q < 15614972 then (q == 15545633) else (q == 15614972)) else (if q < 15711333 then (q == 15690986) else (q == 15711333)))) else (if q < 15871656 then (if q < 15769268 then (if q < 15766658 then (q == 15751246) else (q == 15766658)) else (if q < 15871213 then (q == 15769268) else (q == 15871213))) else (if q < 15962639 then (if q < 15924322 then (q == 15871656) else (q == 15924322)) else (if q < 15994079 then (q == 15962639) else (q == 15994079))))) else (if q < 16363844 then (if q < 16186274 then (if q < 16145765 then (if q < 16022899 then (q == 16019305) else (q == 16022899)) else (if q < 16154402 then (q == 16145765) else (q == 16154402))) else (if q < 16201742 then (if q < 16188864 then (q == 16186274) else (q == 16188864)) else (if q < 16347095 then (q == 16201742) else (q == 16347095)))) else (if q < 16621803 then (if q < 16595323 then (if q < 16498781 then (q == 16363844) else (q == 16498781)) else (if q < 16618748 then (q == 16595323) else (q == 16618748))) else (if q < 16677410 then (if q < 16655583 then (q == 16621803) else (q == 16655583)) else (if q < 16702636 then (q == 16677410) else (if q < 16712141 then (q == 16702636) else (q == 16712141))))))) else (if q < 17390181 then (if q < 17156064 then (if q < 16936710 then (if q < 16884044 then (if q < 16786301 then (q == 16772401) else (q == 16786301)) else (if q < 16884046 then (q == 16884044) else (q == 16884046))) else (if q < 17095804 then (if q < 16985382 then (q == 16936710) else (q == 16985382)) else (if q < 17121030 then (q == 17095804) else (q == 17121030)))) else (if q < 17251432 then (if q < 17167819 then (if q < 17166790 then (q == 17156064) else (q == 17166790)) else (if q < 17214575 then (q == 17167819) else (q == 17214575))) else (if q < 17329921 then (if q < 17264766 then (q == 17251432) else (q == 17264766)) else (if q < 17368250 then (q == 17329921) else (q == 17368250))))) else (if q < 17634191 then (if q < 17497321 then (if q < 17410556 then (if q < 17403118 then (q == 17390181) else (q == 17403118)) else (if q < 17470816 then (q == 17410556) else (q == 17470816))) else (if q < 17593682 then (if q < 17519936 then (q == 17497321) else (q == 17519936)) else (if q < 17631581 then (q == 17593682) else (q == 17631581)))) else (if q < 17777139 then (if q < 17753562 then (if q < 17751913 then (q == 17634191) else (q == 17751913)) else (if q < 17768662 then (q == 17753562) else (q == 17768662))) else (if q < 17912236 then (if q < 17903599 then (q == 17777139) else (q == 17903599)) else (if q < 17928985 then (q == 17912236) else (if q < 17946698 then (q == 17928985) else (q == 17946698))))))))) else (if q < 20891615 then (if q < 19486927 then (if q < 18794999 then (if q < 18544135 then (if q < 18218351 then (if q < 18084091 then (if q < 18066665 then (q == 17986030) else (q == 18066665)) else (if q < 18137716 then (q == 18084091) else (q == 18137716))) else (if q < 18246193 then (if q < 18229444 then (q == 18218351) else (q == 18229444)) else (if q < 18501097 then (q == 18246193) else (q == 18501097)))) else (if q < 18734739 then (if q < 18645972 then (if q < 18585094 then (q == 18544135) else (q == 18585094)) else (if q < 18679132 then (q == 18645972) else (q == 18679132))) else (if q < 18743216 then (if q < 18739392 then (q == 18734739) else (q == 18739392)) else (if q < 18759965 then (q == 18743216) else (q == 18759965))))) else (if q < 19133781 then (if q < 18924624 then (if q < 18902302 then (if q < 18851035 then (q == 18794999) else (q == 18851035)) else (if q < 18903701 then (q == 18902302) else (q == 18903701))) else (if q < 18941375 then (if q < 18941373 then (q == 18924624) else (q == 18941373)) else (if q < 18967853 then (q == 18941375) else (q == 18967853)))) else (if q < 19335241 then (if q < 19255155 then (if q < 19250599 then (q == 19133781) else (q == 19250599)) else (if q < 19271904 then (q == 19255155) else (q == 19271904))) else (if q < 19390848 then (if q < 19351516 then (q == 19335241) else (q == 19351516)) else (if q < 19393507 then (q == 19390848) else (if q < 19416074 then (q == 19393507) else (q == 19416074))))))) else (if q < 19868379 then (if q < 19634262 then (if q < 19551171 then (if q < 19528145 then (if q < 19511396 then (q == 19486927) else (q == 19511396)) else (if q < 19542534 then (q == 19528145) else (q == 19542534))) else (if q < 19597482 then (if q < 19585633 then (q == 19551171) else (q == 19585633)) else (if q < 19597484 then (q == 19597482) else (q == 19597484)))) else (if q < 19691520 then (if q < 19659488 then (if q < 19651011 then (q == 19634262) else (q == 19651011)) else (if q < 19688910 then (q == 19659488) else (q == 19688910))) else (if q < 19751780 then (if q < 19749170 then (q == 19691520) else (q == 19749170)) else (if q < 19841925 then (q == 19751780) else (q == 19841925))))) else (if q < 20307120 then (if q < 20123994 then (if q < 19949014 then (if q < 19928013 then (q == 19868379) else (q == 19928013)) else (if q < 20004027 then (q == 19949014) else (q == 20004027))) else (if q < 20258931 then (if q < 20184254 then (q == 20123994) else (q == 20184254)) else (if q < 20275680 then (q == 20258931) else (q == 20275680)))) else (if q < 20499315 then (if q < 20347629 then (if q < 20345019 then (q == 20307120) else (q == 20345019)) else (if q < 20467443 then (q == 20347629) else (q == 20467443))) else (if q < 20660136 then (if q < 20563559 then (q == 20499315) else (q == 20563559)) else (if q < 20729781 then (q == 20660136) else (if q < 20841424 then (q == 20729781) else (q == 20841424)))))))) else (if q < 22066603 then (if q < 21479831 then (if q < 21136827 then (if q < 20934844 then (if q < 20908364 then (if q < 20894090 then (q == 20891615) else (q == 20894090)) else (if q < 20931789 then (q == 20908364) else (q == 20931789))) else (if q < 21008433 then (if q < 20990451 then (q == 20934844) else (q == 20990451)) else (if q < 21025182 then (q == 21008433) else (q == 21025182)))) else (if q < 21273197 then (if q < 21197087 then (if q < 21150331 then (q == 21136827) else (q == 21150331)) else (if q < 21217590 then (q == 21197087) else (q == 21217590))) else (if q < 21408845 then (if q < 21298423 then (q == 21273197) else (q == 21298423)) else (if q < 21477316 then (q == 21408845) else (q == 21477316))))) else (if q < 21723597 then (if q < 21626213 then (if q < 21480860 then (if q < 21479833 then (q == 21479831) else (q == 21479833)) else (if q < 21564473 then (q == 21480860) else (q == 21564473))) else (if q < 21681291 then (if q < 21642962 then (q == 21626213) else (q == 21642962)) else (if q < 21706848 then (q == 21681291) else (q == 21706848)))) else (if q < 21897866 then (if q < 21792936 then (if q < 21742169 then (q == 21723597) else (q == 21742169)) else (if q < 21810362 then (q == 21792936) else (q == 21810362))) else (if q < 21947232 then (if q < 21944622 then (q == 21897866) else (q == 21944622)) else (if q < 22006343 then (q == 21947232) else (if q < 22064954 then (q == 22006343) else (q == 22064954))))))) else (if q < 22992173 then (if q < 22542485 then (if q < 22299071 then (if q < 22227368 then (if q < 22225277 then (q == 22066603) else (q == 22225277)) else (if q < 22229978 then (q == 22227368) else (q == 22229978))) else (if q < 22489704 then (if q < 22379706 then (q == 22299071) else (q == 22379706)) else (if q < 22530550 then (q == 22489704) else (q == 22530550)))) else (if q < 22898753 then (if q < 22662452 then (if q < 22647368 then (q == 22542485) else (q == 22647368)) else (if q < 22814138 then (q == 22662452) else (q == 22814138))) else (if q < 22959013 then (if q < 22925233 then (q == 22898753) else (q == 22925233)) else (if q < 22975424 then (q == 22959013) else (q == 22975424))))) else (if q < 23376019 then (if q < 23237665 then (if q < 23047780 then (if q < 23031031 then (q == 22992173) else (q == 23031031)) else (if q < 23056257 then (q == 23047780) else (q == 23056257))) else (if q < 23254416 then (if q < 23237667 then (q == 23237665) else (q == 23237667)) else (if q < 23345783 then (q == 23254416) else (q == 23345783)))) else (if q < 23568196 then (if q < 23554862 then (if q < 23446822 then (q == 23376019) else (q == 23446822)) else (if q < 23563640 then (q == 23554862) else (q == 23563640))) else (if q < 23675285 then (if q < 23648282 then (q == 23568196) else (q == 23648282)) else (if q < 23703889 then (q == 23675285) else (if q < 23706548 then (q == 23703889) else (q == 23706548))))))))))) else (if q < 37661138 then (if q < 30500399 then (if q < 27072054 then (if q < 25449868 then (if q < 24456695 then (if q < 23985202 then (if q < 23864212 then (if q < 23824437 then (if q < 23764177 then (q == 23709160) else (q == 23764177)) else (if q < 23850265 then (q == 23824437) else (q == 23850265))) else (if q < 23937621 then (if q < 23910525 then (q == 23864212) else (q == 23910525)) else (if q < 23947303 then (q == 23937621) else (q == 23947303)))) else (if q < 24181420 then (if q < 24001951 then (if q < 23987812 then (q == 23985202) else (q == 23987812)) else (if q < 24004561 then (q == 24001951) else (q == 24004561))) else (if q < 24420286 then (if q < 24262055 then (q == 24181420) else (q == 24262055)) else (if q < 24437035 then (q == 24420286) else (q == 24437035))))) else (if q < 24982562 then (if q < 24660670 then (if q < 24614359 then (if q < 24571972 then (q == 24456695) else (q == 24571972)) else (if q < 24658060 then (q == 24614359) else (q == 24658060))) else (if q < 24876600 then (if q < 24823936 then (q == 24660670) else (q == 24823936)) else (if q < 24876602 then (q == 24876600) else (q == 24876602)))) else (if q < 25207131 then (if q < 25154465 then (if q < 25042822 then (q == 24982562) else (q == 25042822)) else (if q < 25204656 then (q == 25154465) else (q == 25204656))) else (if q < 25403112 then (if q < 25321474 then (q == 25207131) else (q == 25321474)) else (if q < 25433119 then (q == 25403112) else (if q < 25437211 then (q == 25433119) else (q == 25437211))))))) else (if q < 26055210 then (if q < 25638671 then (if q < 25571471 then (if q < 25463372 then (if q < 25459828 then (q == 25449868) else (q == 25459828)) else (if q < 25530631 then (q == 25463372) else (q == 25530631))) else (if q < 25624137 then (if q < 25586238 then (q == 25571471) else (q == 25586238)) else (if q < 25626747 then (q == 25624137) else (q == 25626747)))) else (if q < 25904612 then (if q < 25790357 then (if q < 25732614 then (q == 25638671) else (q == 25732614)) else (if q < 25792874 then (q == 25790357) else (q == 25792874))) else (if q < 25994950 then (if q < 25939254 then (q == 25904612) else (q == 25939254)) else (if q < 26019889 then (q == 25994950) else (q == 26019889))))) else (if q < 26540409 then (if q < 26302635 then (if q < 26105977 then (if q < 26059221 then (q == 26055210) else (q == 26059221)) else (if q < 26210907 then (q == 26105977) else (q == 26210907))) else (if q < 26388723 then (if q < 26319384 then (q == 26302635) else (q == 26319384)) else (if q < 26472216 then (q == 26388723) else (q == 26472216)))) else (if q < 26843591 then (if q < 26651059 then (if q < 26543019 then (q == 26540409) else (q == 26543019)) else (if q < 26802745 then (q == 26651059) else (q == 26802745))) else (if q < 26907745 then (if q < 26881265 then (q == 26843591) else (q == 26881265)) else (if q < 26960409 then (q == 26907745) else (if q < 26975493 then (q == 26960409) else (q == 26975493)))))))) else (if q < 28833980 then (if q < 27941570 then (if q < 27537374 then (if q < 27288465 then (if q < 27211794 then (if q < 27195045 then (q == 27072054) else (q == 27195045)) else (if q < 27238274 then (q == 27211794) else (q == 27238274))) else (if q < 27490448 then (if q < 27344072 then (q == 27288465) else (q == 27344072)) else (if q < 27521020 then (q == 27490448) else (q == 27521020)))) else (if q < 27658824 then (if q < 27628800 then (if q < 27550708 then (q == 27537374) else (q == 27550708)) else (if q < 27655280 then (q == 27628800) else (q == 27655280))) else (if q < 27867903 then (if q < 27689060 then (q == 27658824) else (q == 27689060)) else (if q < 27920133 then (q == 27867903) else (q == 27920133))))) else (if q < 28284909 then (if q < 28077218 then (if q < 27988326 then (if q < 27961941 then (q == 27941570) else (q == 27961941)) else (if q < 28022201 then (q == 27988326) else (q == 28022201))) else (if q < 28163306 then (if q < 28146557 then (q == 28077218) else (q == 28146557)) else (if q < 28250662 then (q == 28163306) else (q == 28250662)))) else (if q < 28533408 then (if q < 28300853 then (if q < 28298243 then (q == 28284909) else (q == 28298243)) else (if q < 28439207 then (q == 28300853) else (q == 28439207))) else (if q < 28667668 then (if q < 28618050 then (q == 28533408) else (q == 28618050)) else (if q < 28733327 then (q == 28667668) else (if q < 28769736 then (q == 28733327) else (q == 28769736))))))) else (if q < 29750252 then (if q < 29295603 then (if q < 29129383 then (if q < 28965074 then (if q < 28927400 then (q == 28833980) else (q == 28927400)) else (if q < 29076717 then (q == 28965074) else (q == 29076717))) else (if q < 29189643 then (if q < 29136977 then (q == 29129383) else (q == 29136977)) else (if q < 29278854 then (q == 29189643) else (q == 29278854)))) else (if q < 29712609 then (if q < 29621183 then (if q < 29419723 then (q == 29295603) else (q == 29419723)) else (if q < 29699404 then (q == 29621183) else (q == 29699404))) else (if q < 29732826 then (if q < 29716153 then (q == 29712609) else (q == 29716153)) else (if q < 29746160 then (q == 29732826) else (q == 29746160))))) else (if q < 29977462 then (if q < 29887124 then (if q < 29785492 then (if q < 29772869 then (q == 29750252) else (q == 29772869)) else (if q < 29884512 then (q == 29785492) else (q == 29884512))) else (if q < 29939788 then (if q < 29937178 then (q == 29887124) else (q == 29937178)) else (if q < 29951712 then (q == 29939788) else (q == 29951712)))) else (if q < 30217653 then (if q < 30045655 then (if q < 30028906 then (q == 29977462) else (q == 30028906)) else (if q < 30167258 then (q == 30045655) else (q == 30167258))) else (if q < 30307991 then (if q < 30291242 then (q == 30217653) else (q == 30291242)) else (if q < 30368718 then (q == 30307991) else (if q < 30372262 then (q == 30368718) else (q == 30372262))))))))) else (if q < 34045867 then (if q < 32258233 then (if q < 31508086 then (if q < 30964100 then (if q < 30701764 then (if q < 30633571 then (if q < 30615676 then (q == 30500399) else (q == 30615676)) else (if q < 30634659 then (q == 30633571) else (q == 30634659))) else (if q < 30785257 then (if q < 30724997 then (q == 30701764) else (q == 30724997)) else (if q < 30917789 then (q == 30785257) else (q == 30917789)))) else (if q < 31220786 then (if q < 31177557 then (if q < 31160526 then (q == 30964100) else (q == 31160526)) else (if q < 31194306 then (q == 31177557) else (q == 31194306))) else (if q < 31385095 then (if q < 31381106 then (q == 31220786) else (q == 31381106)) else (if q < 31503532 then (q == 31385095) else (q == 31503532))))) else (if q < 31925092 then (if q < 31803489 then (if q < 31667841 then (if q < 31615175 then (q == 31508086) else (q == 31615175)) else (if q < 31790155 then (q == 31667841) else (q == 31790155))) else (if q < 31834061 then (if q < 31816635 then (q == 31803489) else (q == 31816635)) else (if q < 31850415 then (q == 31834061) else (q == 31850415)))) else (if q < 31968321 then (if q < 31941841 then (if q < 31930177 then (q == 31925092) else (q == 31930177)) else (if q < 31944453 then (q == 31941841) else (q == 31944453))) else (if q < 32233174 then (if q < 32172914 then (q == 31968321) else (q == 32172914)) else (if q < 32251067 then (q == 32233174) else (if q < 32254611 then (q == 32251067) else (q == 32254611))))))) else (if q < 33278115 then (if q < 32816492 then (if q < 32597950 then (if q < 32459598 then (if q < 32274982 then (q == 32258233) else (q == 32274982)) else (if q < 32515920 then (q == 32459598) else (q == 32515920))) else (if q < 32691988 then (if q < 32600562 then (q == 32597950) else (q == 32600562)) else (if q < 32752248 then (q == 32691988) else (q == 32752248)))) else (if q < 32980709 then (if q < 32846449 then (if q < 32829023 then (q == 32816492) else (q == 32829023)) else (if q < 32931091 then (q == 32846449) else (q == 32931091))) else (if q < 33261366 then (if q < 33147021 then (q == 32980709) else (q == 33147021)) else (if q < 33263455 then (q == 33261366) else (q == 33263455))))) else (if q < 33672504 then (if q < 33425675 then (if q < 33373009 then (if q < 33348097 then (q == 33278115) else (q == 33348097)) else (if q < 33389758 then (q == 33373009) else (q == 33389758))) else (if q < 33564027 then (if q < 33442424 then (q == 33425675) else (q == 33442424)) else (if q < 33591895 then (q == 33564027) else (q == 33591895)))) else (if q < 33897168 then (if q < 33732764 then (if q < 33698984 then (q == 33672504) else (q == 33698984)) else (if q < 33873964 then (q == 33732764) else (q == 33873964))) else (if q < 34008901 then (if q < 33934224 then (q == 33897168) else (q == 33934224)) else (if q < 34012445 then (q == 34008901) else (if q < 34025650 then (q == 34012445) else (q == 34025650)))))))) else (if q < 35912689 then (if q < 34886352 then (if q < 34480299 then (if q < 34273754 then (if q < 34139905 then (if q < 34098533 then (q == 34045867) else (q == 34098533)) else (if q < 34200165 then (q == 34139905) else (q == 34200165))) else (if q < 34328613 then (if q < 34290503 then (q == 34273754) else (q == 34290503)) else (if q < 34341947 then (q == 34328613) else (q == 34341947)))) else (if q < 34711372 then (if q < 34604283 then (if q < 34482911 then (q == 34480299) else (q == 34482911)) else (if q < 34681759 then (q == 34604283) else (q == 34681759))) else (if q < 34796014 then (if q < 34742637 then (q == 34711372) else (q == 34742637)) else (if q < 34813440 then (q == 34796014) else (q == 34813440))))) else (if q < 35230830 then (if q < 35011944 then (if q < 34946612 then (if q < 34900301 then (q == 34886352) else (q == 34900301)) else (if q < 34947700 then (q == 34946612) else (q == 34947700))) else (if q < 35038038 then (if q < 35021289 then (q == 35011944) else (q == 35021289)) else (if q < 35230446 then (q == 35038038) else (q == 35230446)))) else (if q < 35490598 then (if q < 35456818 then (if q < 35430338 then (q == 35230830) else (q == 35430338)) else (if q < 35473567 then (q == 35456818) else (q == 35473567))) else (if q < 35694147 then (if q < 35647836 then (q == 35490598) else (q == 35647836)) else (if q < 35756313 then (q == 35694147) else (if q < 35816573 then (q == 35756313) else (q == 35816573))))))) else (if q < 36660224 then (if q < 36240745 then (if q < 36103196 then (if q < 35980882 then (if q < 35928216 then (q == 35912689) else (q == 35928216)) else (if q < 36086447 then (q == 35980882) else (q == 36086447))) else (if q < 36190554 then (if q < 36129676 then (q == 36103196) else (q == 36129676)) else (if q < 36238133 then (q == 36190554) else (q == 36238133)))) else (if q < 36469206 then (if q < 36257494 then (if q < 36243218 then (q == 36240745) else (q == 36243218)) else (if q < 36412422 then (q == 36257494) else (q == 36412422))) else (if q < 36564108 then (if q < 36485955 then (q == 36469206) else (q == 36485955)) else (if q < 36571274 then (q == 36564108) else (q == 36571274))))) else (if q < 37005029 then (if q < 36853343 then (if q < 36768701 then (if q < 36678363 then (q == 36660224) else (q == 36678363)) else (if q < 36828961 then (q == 36768701) else (q == 36828961))) else (if q < 36938089 then (if q < 36913603 then (q == 36853343) else (q == 36913603)) else (if q < 36988280 then (q == 36938089) else (q == 36988280)))) else (if q < 37142064 then (if q < 37095753 then (if q < 37069273 then (q == 37005029) else (q == 37069273)) else (if q < 37129533 then (q == 37095753) else (q == 37129533))) else (if q < 37514147 then (if q < 37424810 then (q == 37142064) else (q == 37424810)) else (if q < 37574407 then (q == 37514147) else (if q < 37576496 then (q == 37574407) else (q == 37576496)))))))))) else (if q < 46857216 then (if q < 41365565 then (if q < 39334330 then (if q < 38452946 then (if q < 38012025 then (if q < 37877068 then (if q < 37725382 then (if q < 37686050 then (q == 37661138) else (q == 37686050)) else (if q < 37738716 then (q == 37725382) else (q == 37738716))) else (if q < 37968796 then (if q < 37879680 then (q == 37877068) else (q == 37879680)) else (if q < 37985545 then (q == 37968796) else (q == 37985545)))) else (if q < 38210209 then (if q < 38170256 then (if q < 38108141 then (q == 38012025) else (q == 38108141)) else (if q < 38187005 then (q == 38170256) else (q == 38187005))) else (if q < 38321942 then (if q < 38247883 then (q == 38210209) else (q == 38247883)) else (if q < 38436197 then (q == 38321942) else (q == 38436197))))) else (if q < 38995418 then (if q < 38641654 then (if q < 38586795 then (if q < 38526535 then (q == 38452946) else (q == 38526535)) else (if q < 38627215 then (q == 38586795) else (q == 38627215))) else (if q < 38795952 then (if q < 38735692 then (q == 38641654) else (q == 38735692)) else (if q < 38903992 then (q == 38795952) else (q == 38903992)))) else (if q < 39153082 then (if q < 39055678 then (if q < 39024413 then (q == 38995418) else (q == 39024413)) else (if q < 39109055 then (q == 39055678) else (q == 39109055))) else (if q < 39199393 then (if q < 39182644 then (q == 39153082) else (q == 39182644)) else (if q < 39213342 then (q == 39199393) else (if q < 39324985 then (q == 39213342) else (q == 39324985))))))) else (if q < 40493526 then (if q < 39960877 then (if q < 39651527 then (if q < 39543487 then (if q < 39391801 then (q == 39334330) else (q == 39391801)) else (if q < 39607731 then (q == 39543487) else (q == 39607731))) else (if q < 39769859 then (if q < 39743379 then (q == 39651527) else (q == 39743379)) else (if q < 39809191 then (q == 39769859) else (q == 39809191)))) else (if q < 40165470 then (if q < 40069354 then (if q < 40052605 then (q == 39960877) else (q == 40052605)) else (if q < 40075132 then (q == 40069354) else (q == 40075132))) else (if q < 40399488 then (if q < 40225730 then (q == 40165470) else (q == 40225730)) else (if q < 40443335 then (q == 40399488) else (q == 40443335))))) else (if q < 40973265 then (if q < 40782247 then (if q < 40553786 then (if q < 40503595 then (q == 40493526) else (q == 40503595)) else (if q < 40725463 then (q == 40553786) else (q == 40725463))) else (if q < 40821579 then (if q < 40786341 then (q == 40782247) else (q == 40786341)) else (if q < 40920601 then (q == 40821579) else (q == 40920601)))) else (if q < 41099444 then (if q < 41064993 then (if q < 40991404 then (q == 40973265) else (q == 40991404)) else (if q < 41081742 then (q == 41064993) else (q == 41081742))) else (if q < 41166384 then (if q < 41149635 then (q == 41099444) else (q == 41149635)) else (if q < 41251130 then (q == 41166384) else (if q < 41301321 then (q == 41251130) else (q == 41301321)))))))) else (if q < 43920772 then (if q < 42749238 then (if q < 42132461 then (if q < 41691540 then (if q < 41408794 then (if q < 41382314 then (q == 41365565) else (q == 41382314)) else (if q < 41533876 then (q == 41408794) else (q == 41533876))) else (if q < 41827188 then (if q < 41737851 then (q == 41691540) else (q == 41737851)) else (if q < 42038423 then (q == 41827188) else (q == 42038423)))) else (if q < 42483297 then (if q < 42281837 then (if q < 42192721 then (q == 42132461) else (q == 42192721)) else (if q < 42421182 then (q == 42281837) else (q == 42421182))) else (if q < 42560924 then (if q < 42544175 then (q == 42483297) else (q == 42544175)) else (if q < 42703928 then (q == 42560924) else (q == 42703928))))) else (if q < 43156773 then (if q < 42977930 then (if q < 42839576 then (if q < 42788570 then (q == 42749238) else (q == 42788570)) else (if q < 42940256 then (q == 42839576) else (q == 42940256))) else (if q < 43031984 then (if q < 42981793 then (q == 42977930) else (q == 42981793)) else (if q < 43048733 then (q == 43031984) else (q == 43048733)))) else (if q < 43449374 then (if q < 43291710 then (if q < 43217033 then (q == 43156773) else (q == 43217033)) else (if q < 43308459 then (q == 43291710) else (q == 43308459))) else (if q < 43495685 then (if q < 43466123 then (q == 43449374) else (q == 43466123)) else (if q < 43634039 then (q == 43495685) else (if q < 43704842 then (q == 43634039) else (q == 43704842))))))) else (if q < 45099382 then (if q < 44478511 then (if q < 44365646 then (if q < 44122232 then (if q < 43964568 then (q == 43920772) else (q == 43964568)) else (if q < 44183110 then (q == 44122232) else (q == 44183110))) else (if q < 44425847 then (if q < 44388173 then (q == 44365646) else (q == 44388173)) else (if q < 44461762 then (q == 44425847) else (q == 44461762)))) else (if q < 44806567 then (if q < 44739627 then (if q < 44670919 then (q == 44478511) else (q == 44670919)) else (if q < 44756376 then (q == 44739627) else (q == 44756376))) else (if q < 45039122 then (if q < 44930645 then (q == 44806567) else (q == 44930645)) else (if q < 45081956 then (q == 45039122) else (q == 45081956))))) else (if q < 45678606 then (if q < 45378034 then (if q < 45173382 then (if q < 45134620 then (q == 45099382) else (q == 45134620)) else (if q < 45233642 then (q == 45173382) else (q == 45233642))) else (if q < 45462676 then (if q < 45412485 then (q == 45378034) else (q == 45412485)) else (if q < 45516388 then (q == 45462676) else (q == 45516388)))) else (if q < 46004581 then (if q < 45829491 then (if q < 45695231 then (q == 45678606) else (q == 45695231)) else (if q < 45846917 then (q == 45829491) else (q == 45846917))) else (if q < 46428753 then (if q < 46378562 then (q == 46004581) else (q == 46378562)) else (if q < 46445502 then (q == 46428753) else (if q < 46796956 then (q == 46445502) else (q == 46796956))))))))) else (if q < 53334675 then (if q < 49677743 then (if q < 48435891 then (if q < 47345025 then (if q < 47139285 then (if q < 47016969 then (if q < 46964305 then (q == 46857216) else (q == 46964305)) else (if q < 47101611 then (q == 47016969) else (q == 47101611))) else (if q < 47290971 then (if q < 47274222 then (q == 47139285) else (q == 47274222)) else (if q < 47294834 then (q == 47290971) else (q == 47294834)))) else (if q < 47711840 then (if q < 47469814 then (if q < 47453065 then (q == 47345025) else (q == 47453065)) else (if q < 47604751 then (q == 47469814) else (q == 47604751))) else (if q < 47886820 then (if q < 47762415 then (q == 47711840) else (q == 47762415)) else (if q < 47947080 then (q == 47886820) else (q == 47947080))))) else (if q < 49052668 then (if q < 48774803 then (if q < 48722139 then (if q < 48496151 then (q == 48435891) else (q == 48496151)) else (if q < 48738888 then (q == 48722139) else (q == 48738888))) else (if q < 48983960 then (if q < 48913157 then (q == 48774803) else (q == 48913157)) else (if q < 49021634 then (q == 48983960) else (q == 49021634)))) else (if q < 49335414 then (if q < 49243686 then (if q < 49092000 then (q == 49052668) else (q == 49092000)) else (if q < 49334737 then (q == 49243686) else (q == 49334737))) else (if q < 49394997 then (if q < 49352163 then (q == 49335414) else (q == 49352163)) else (if q < 49469674 then (q == 49394997) else (if q < 49486423 then (q == 49469674) else (q == 49486423))))))) else (if q < 51452326 then (if q < 50741794 then (if q < 50142532 then (if q < 49829429 then (if q < 49769169 then (q == 49677743) else (q == 49769169)) else (if q < 50008272 then (q == 49829429) else (q == 50008272))) else (if q < 50425278 then (if q < 50361074 then (q == 50142532) else (q == 50361074)) else (if q < 50691603 then (q == 50425278) else (q == 50691603)))) else (if q < 51109997 then (if q < 50974349 then (if q < 50779468 then (q == 50741794) else (q == 50779468)) else (if q < 51108609 then (q == 50974349) else (q == 51108609))) else (if q < 51277346 then (if q < 51217086 then (q == 51109997) else (q == 51217086)) else (if q < 51435577 then (q == 51277346) else (q == 51435577))))) else (if q < 52418403 then (if q < 51873195 then (if q < 51587263 then (if q < 51527003 then (q == 51452326) else (q == 51527003)) else (if q < 51766106 then (q == 51587263) else (q == 51766106))) else (if q < 52183112 then (if q < 52024881 then (q == 51873195) else (q == 52024881)) else (if q < 52199861 then (q == 52183112) else (q == 52199861)))) else (if q < 53035180 then (if q < 52748932 then (if q < 52732183 then (q == 52418403) else (q == 52732183)) else (if q < 52974920 then (q == 52748932) else (q == 52974920))) else (if q < 53165938 then (if q < 53074512 then (q == 53035180) else (q == 53074512)) else (if q < 53226198 then (q == 53165938) else (if q < 53317926 then (q == 53226198) else (q == 53317926)))))))) else (if q < 57387553 then (if q < 55269964 then (if q < 53990784 then (if q < 53648455 then (if q < 53631029 then (if q < 53405041 then (q == 53334675) else (q == 53405041)) else (if q < 53647778 then (q == 53631029) else (q == 53647778))) else (if q < 53822047 then (if q < 53782715 then (q == 53648455) else (q == 53782715)) else (if q < 53930524 then (q == 53822047) else (q == 53930524)))) else (if q < 54674115 then (if q < 54082210 then (if q < 54065461 then (q == 53990784) else (q == 54065461)) else (if q < 54613855 then (q == 54082210) else (q == 54613855))) else (if q < 54956861 then (if q < 54738319 then (q == 54674115) else (q == 54738319)) else (if q < 55092509 then (q == 54956861) else (q == 55092509))))) else (if q < 55840044 then (if q < 55530127 then (if q < 55421650 then (if q < 55287390 then (q == 55269964) else (q == 55287390)) else (if q < 55513378 then (q == 55421650) else (q == 55513378))) else (if q < 55704396 then (if q < 55688358 then (q == 55530127) else (q == 55688358)) else (if q < 55748618 then (q == 55704396) else (q == 55748618)))) else (if q < 56731444 then (if q < 56496153 then (if q < 56186236 then (q == 55840044) else (q == 56186236)) else (if q < 56714695 then (q == 56496153) else (q == 56714695))) else (if q < 57152313 then (if q < 57045224 then (q == 56731444) else (q == 57045224)) else (if q < 57287961 then (q == 57152313) else (if q < 57327293 then (q == 57287961) else (q == 57327293))))))) else (if q < 60001399 then (if q < 58243565 then (if q < 57630967 then (if q < 57478979 then (if q < 57462230 then (q == 57387553) else (q == 57462230)) else (if q < 57570707 then (q == 57478979) else (q == 57570707))) else (if q < 58135088 then (if q < 57944070 then (q == 57630967) else (q == 57944070)) else (if q < 58226816 then (q == 58135088) else (q == 58226816)))) else (if q < 59209642 then (if q < 58910147 then (if q < 58378502 then (q == 58243565) else (q == 58378502)) else (if q < 58926896 then (q == 58910147) else (q == 58926896))) else (if q < 59583005 then (if q < 59269902 then (q == 59209642) else (q == 59269902)) else (if q < 59826419 then (q == 59583005) else (if q < 59865751 then (q == 59826419) else (q == 59865751)))))) else (if q < 61883748 then (if q < 61465354 then (if q < 60967476 then (if q < 60017437 then (q == 60001399) else (q == 60017437)) else (if q < 61027736 then (q == 60967476) else (q == 61027736))) else (if q < 61640334 then (if q < 61623585 then (q == 61465354) else (q == 61623585)) else (if q < 61775271 then (q == 61640334) else (q == 61775271)))) else (if q < 63522683 then (if q < 63223188 then (if q < 62539857 then (q == 61883748) else (q == 62539857)) else (if q < 63505934 then (q == 63223188) else (q == 63505934))) else (if q < 65280517 then (if q < 64178792 then (q == 63522683) else (q == 64178792)) else (if q < 65936626 then (q == 65280517) else (if q < 67818975 then (q == 65936626) else (q == 67818975))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up3Chunk0 : scan (rejectedDemand queries 140582102 4372713 hit3) (upCost.drop 1) 3 75928509 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up3Chunk1 : scan (rejectedDemand queries 140582102 4372713 hit3) (upCost.drop 1) 2 73446328 2482181 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up3 : scan (rejectedDemand queries 140582102 4372713 hit3) (upCost.drop 0) 3 75928509 0 = false := by
  change scan (rejectedDemand queries 140582102 4372713 hit3) (2482181 :: upCost.drop 1) 3 75928509 0 = false
  exact scan_reassemble (rejectedDemand queries 140582102 4372713 hit3) 2482181 (upCost.drop 1) 3 75928509 0
    (by decide) (by decide) up3Chunk0 up3Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk0 : scan hit3 (downCost.drop 14) 2 67818975 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk1 : scan hit3 (downCost.drop 14) 1 56704430 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk2 : scan hit3 (downCost.drop 13) 2 67818975 0 = false := by
  change scan hit3 (11114545 :: downCost.drop 14) 2 67818975 0 = false
  exact scan_reassemble hit3 11114545 (downCost.drop 14) 2 67818975 0
    (by decide) (by decide) down3Chunk0 down3Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk3 : scan hit3 (downCost.drop 13) 1 57003949 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk4 : scan hit3 (downCost.drop 12) 2 67818975 0 = false := by
  change scan hit3 (10815026 :: downCost.drop 13) 2 67818975 0 = false
  exact scan_reassemble hit3 10815026 (downCost.drop 13) 2 67818975 0
    (by decide) (by decide) down3Chunk2 down3Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk5 : scan hit3 (downCost.drop 12) 1 57495402 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk6 : scan hit3 (downCost.drop 11) 2 67818975 0 = false := by
  change scan hit3 (10323573 :: downCost.drop 12) 2 67818975 0 = false
  exact scan_reassemble hit3 10323573 (downCost.drop 12) 2 67818975 0
    (by decide) (by decide) down3Chunk4 down3Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk7 : scan hit3 (downCost.drop 11) 1 58040738 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk8 : scan hit3 (downCost.drop 10) 2 67818975 0 = false := by
  change scan hit3 (9778237 :: downCost.drop 11) 2 67818975 0 = false
  exact scan_reassemble hit3 9778237 (downCost.drop 11) 2 67818975 0
    (by decide) (by decide) down3Chunk6 down3Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk9 : scan hit3 (downCost.drop 10) 1 58235144 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk10 : scan hit3 (downCost.drop 9) 2 67818975 0 = false := by
  change scan hit3 (9583831 :: downCost.drop 10) 2 67818975 0 = false
  exact scan_reassemble hit3 9583831 (downCost.drop 10) 2 67818975 0
    (by decide) (by decide) down3Chunk8 down3Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk11 : scan hit3 (downCost.drop 9) 1 59308395 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk12 : scan hit3 (downCost.drop 8) 2 67818975 0 = false := by
  change scan hit3 (8510580 :: downCost.drop 9) 2 67818975 0 = false
  exact scan_reassemble hit3 8510580 (downCost.drop 9) 2 67818975 0
    (by decide) (by decide) down3Chunk10 down3Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk13 : scan hit3 (downCost.drop 8) 1 59544331 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk14 : scan hit3 (downCost.drop 7) 2 67818975 0 = false := by
  change scan hit3 (8274644 :: downCost.drop 8) 2 67818975 0 = false
  exact scan_reassemble hit3 8274644 (downCost.drop 8) 2 67818975 0
    (by decide) (by decide) down3Chunk12 down3Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk15 : scan hit3 (downCost.drop 7) 1 60038708 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk16 : scan hit3 (downCost.drop 6) 2 67818975 0 = false := by
  change scan hit3 (7780267 :: downCost.drop 7) 2 67818975 0 = false
  exact scan_reassemble hit3 7780267 (downCost.drop 7) 2 67818975 0
    (by decide) (by decide) down3Chunk14 down3Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk17 : scan hit3 (downCost.drop 6) 1 60297461 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk18 : scan hit3 (downCost.drop 5) 2 67818975 0 = false := by
  change scan hit3 (7521514 :: downCost.drop 6) 2 67818975 0 = false
  exact scan_reassemble hit3 7521514 (downCost.drop 6) 2 67818975 0
    (by decide) (by decide) down3Chunk16 down3Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk19 : scan hit3 (downCost.drop 5) 1 62021962 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk20 : scan hit3 (downCost.drop 4) 2 67818975 0 = false := by
  change scan hit3 (5797013 :: downCost.drop 5) 2 67818975 0 = false
  exact scan_reassemble hit3 5797013 (downCost.drop 5) 2 67818975 0
    (by decide) (by decide) down3Chunk18 down3Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk21 : scan hit3 (downCost.drop 4) 1 64067187 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk22 : scan hit3 (downCost.drop 3) 2 67818975 0 = false := by
  change scan hit3 (3751788 :: downCost.drop 4) 2 67818975 0 = false
  exact scan_reassemble hit3 3751788 (downCost.drop 4) 2 67818975 0
    (by decide) (by decide) down3Chunk20 down3Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk23 : scan hit3 (downCost.drop 3) 1 64826622 2992353 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk24 : scan hit3 (downCost.drop 2) 2 67818975 0 = false := by
  change scan hit3 (2992353 :: downCost.drop 3) 2 67818975 0 = false
  exact scan_reassemble hit3 2992353 (downCost.drop 3) 2 67818975 0
    (by decide) (by decide) down3Chunk22 down3Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk25 : scan hit3 (downCost.drop 2) 1 65221708 2597267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk26 : scan hit3 (downCost.drop 1) 2 67818975 0 = false := by
  change scan hit3 (2597267 :: downCost.drop 2) 2 67818975 0 = false
  exact scan_reassemble hit3 2597267 (downCost.drop 2) 2 67818975 0
    (by decide) (by decide) down3Chunk24 down3Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk27 : scan hit3 (downCost.drop 1) 1 66043529 1775446 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3 : scan hit3 (downCost.drop 0) 2 67818975 0 = false := by
  change scan hit3 (1775446 :: downCost.drop 1) 2 67818975 0 = false
  exact scan_reassemble hit3 1775446 (downCost.drop 1) 2 67818975 0
    (by decide) (by decide) down3Chunk26 down3Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=3) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 140582102 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 140582102 80301222 2 3 4372713 12482247 downCost upCost queries hit3 downOrder upOrder qBound
  · exact floor ([1775446,2597267] : List ℕ).toFinset downCost.toFinset 2 2597267 4372713
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950] : List ℕ).toFinset upCost.toFinset 3 5878950 12482247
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=3 := by omega
  exact row3 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := SparseExchangePoints.answer
