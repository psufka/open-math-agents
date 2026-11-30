import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 145648528+75234796 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 27076038 then (if q < 23554754 then (if q < 22204241 then (if q < 21608392 then (if q < 21315080 then (if q < 21191002 then (if q < 21159300 then (if q < 21140811 then (q == 21124062) else (q == 21140811)) else (if q < 21176049 then (q == 21159300) else (if q < 21176726 then (q == 21176049) else (q == 21176726)))) else (if q < 21261368 then (if q < 21254202 then (q == 21191002) else (q == 21254202)) else (if q < 21299042 then (q == 21261368) else (if q < 21310986 then (q == 21299042) else (q == 21310986))))) else (if q < 21504105 then (if q < 21419463 then (if q < 21368457 then (q == 21315080) else (q == 21368457)) else (if q < 21450728 then (q == 21419463) else (if q < 21458795 then (q == 21450728) else (q == 21458795)))) else (if q < 21520143 then (if q < 21519055 then (q == 21504105) else (q == 21519055)) else (if q < 21557817 then (q == 21520143) else (if q < 21593732 then (q == 21557817) else (q == 21593732)))))) else (if q < 21871597 then (if q < 21720035 then (if q < 21628183 then (if q < 21610481 then (q == 21608392) else (q == 21610481)) else (if q < 21678374 then (q == 21628183) else (if q < 21695123 then (q == 21678374) else (q == 21695123)))) else (if q < 21786851 then (if q < 21736660 then (q == 21720035) else (q == 21736660)) else (if q < 21796920 then (q == 21786851) else (if q < 21847111 then (q == 21796920) else (q == 21847111))))) else (if q < 22046010 then (if q < 21938537 then (if q < 21888346 then (q == 21871597) else (q == 21888346)) else (if q < 22002781 then (q == 21938537) else (if q < 22029261 then (q == 22002781) else (q == 22029261)))) else (if q < 22063041 then (if q < 22046577 then (q == 22046010) else (q == 22046577)) else (if q < 22075572 then (q == 22063041) else (if q < 22106837 then (q == 22075572) else (q == 22106837))))))) else (if q < 23012036 then (if q < 22620780 then (if q < 22376144 then (if q < 22264501 then (if q < 22213926 then (q == 22204241) else (q == 22213926)) else (if q < 22266590 then (q == 22264501) else (if q < 22355927 then (q == 22266590) else (q == 22355927)))) else (if q < 22530442 then (if q < 22470182 then (q == 22376144) else (q == 22470182)) else (if q < 22544455 then (q == 22530442) else (if q < 22594646 then (q == 22544455) else (q == 22594646))))) else (if q < 22810576 then (if q < 22675639 then (if q < 22658890 then (q == 22620780) else (q == 22658890)) else (if q < 22702119 then (q == 22675639) else (if q < 22762997 then (q == 22702119) else (q == 22762997)))) else (if q < 22829937 then (if q < 22813188 then (q == 22810576) else (q == 22813188)) else (if q < 22898645 then (q == 22829937) else (if q < 22937977 then (q == 22898645) else (q == 22937977)))))) else (if q < 23216629 then (if q < 23120513 then (if q < 23058398 then (if q < 23041649 then (q == 23012036) else (q == 23041649)) else (if q < 23072914 then (q == 23058398) else (if q < 23089663 then (q == 23072914) else (q == 23089663)))) else (if q < 23143040 then (if q < 23126291 then (q == 23120513) else (q == 23126291)) else (if q < 23143717 then (q == 23143040) else (if q < 23181391 then (q == 23143717) else (q == 23181391))))) else (if q < 23386454 then (if q < 23277977 then (if q < 23276889 then (q == 23216629) else (q == 23276889)) else (if q < 23315651 then (q == 23277977) else (if q < 23368315 then (q == 23315651) else (q == 23368315)))) else (if q < 23486046 then (if q < 23425786 then (q == 23386454) else (q == 23425786)) else (if q < 23494494 then (q == 23486046) else (if q < 23510532 then (q == 23494494) else (q == 23510532)))))))) else (if q < 25159238 then (if q < 24258493 then (if q < 23928926 then (if q < 23714507 then (if q < 23577472 then (if q < 23560723 then (q == 23554754) else (q == 23560723)) else (if q < 23646180 then (q == 23577472) else (if q < 23685512 then (q == 23646180) else (q == 23685512)))) else (if q < 23803844 then (if q < 23745772 then (q == 23714507) else (q == 23745772)) else (if q < 23837500 then (q == 23803844) else (if q < 23854249 then (q == 23837500) else (q == 23854249))))) else (if q < 24042563 then (if q < 23988509 then (if q < 23971760 then (q == 23928926) else (q == 23971760)) else (if q < 23989186 then (q == 23988509) else (if q < 24024424 then (q == 23989186) else (q == 24024424)))) else (if q < 24132901 then (if q < 24086590 then (q == 24042563) else (q == 24086590)) else (if q < 24146850 then (q == 24132901) else (if q < 24233581 then (q == 24146850) else (q == 24233581)))))) else (if q < 24742699 then (if q < 24520831 then (if q < 24302289 then (if q < 24271255 then (q == 24258493) else (q == 24271255)) else (if q < 24433473 then (q == 24302289) else (if q < 24459953 then (q == 24433473) else (q == 24459953)))) else (if q < 24585035 then (if q < 24537580 then (q == 24520831) else (q == 24537580)) else (if q < 24587771 then (q == 24585035) else (if q < 24601784 then (q == 24587771) else (q == 24601784))))) else (if q < 24954586 then (if q < 24816232 then (if q < 24759448 then (q == 24742699) else (q == 24759448)) else (if q < 24820326 then (q == 24816232) else (if q < 24894385 then (q == 24820326) else (q == 24894385)))) else (if q < 25025389 then (if q < 25008640 then (q == 24954586) else (q == 25008640)) else (if q < 25098978 then (q == 25025389) else (if q < 25133429 then (q == 25098978) else (q == 25133429))))))) else (if q < 25870858 then (if q < 25476435 then (if q < 25285115 then (if q < 25193689 then (if q < 25183620 then (q == 25159238) else (q == 25183620)) else (if q < 25243880 then (q == 25193689) else (if q < 25268366 then (q == 25243880) else (q == 25268366)))) else (if q < 25376843 then (if q < 25335306 then (q == 25285115) else (q == 25335306)) else (if q < 25437103 then (q == 25376843) else (if q < 25472341 then (q == 25437103) else (q == 25472341))))) else (if q < 25681498 then (if q < 25610695 then (if q < 25567861 then (q == 25476435) else (q == 25567861)) else (if q < 25612083 then (q == 25610695) else (if q < 25628121 then (q == 25612083) else (q == 25628121)))) else (if q < 25755087 then (if q < 25719172 then (q == 25681498) else (q == 25719172)) else (if q < 25771836 then (q == 25755087) else (if q < 25854109 then (q == 25771836) else (q == 25854109)))))) else (if q < 26315822 then (if q < 26032952 then (if q < 25941224 then (if q < 25906773 then (q == 25870858) else (q == 25906773)) else (if q < 25991415 then (q == 25941224) else (if q < 26029089 then (q == 25991415) else (q == 26029089)))) else (if q < 26099892 then (if q < 26049701 then (q == 26032952) else (q == 26049701)) else (if q < 26184638 then (q == 26099892) else (if q < 26223970 then (q == 26184638) else (q == 26223970))))) else (if q < 26526967 then (if q < 26359618 then (if q < 26342302 then (q == 26315822) else (q == 26342302)) else (if q < 26466707 then (q == 26359618) else (if q < 26517282 then (q == 26466707) else (q == 26517282)))) else (if q < 26971931 then (if q < 26578160 then (q == 26526967) else (if q < 26783223 then (q == 26578160) else (q == 26783223))) else (if q < 27015778 then (q == 26971931) else (if q < 27065969 then (q == 27015778) else (q == 27065969))))))))) else (if q < 31981065 then (if q < 29321681 then (if q < 27911438 then (if q < 27494432 then (if q < 27354690 then (if q < 27234269 then (if q < 27126229 then (q == 27076038) else (q == 27126229)) else (if q < 27251018 then (q == 27234269) else (if q < 27325695 then (q == 27251018) else (q == 27325695)))) else (if q < 27439332 then (if q < 27385955 then (q == 27354690) else (q == 27385955)) else (if q < 27477006 then (q == 27439332) else (if q < 27493044 then (q == 27477006) else (q == 27493044))))) else (if q < 27722078 then (if q < 27628692 then (if q < 27529670 then (q == 27494432) else (q == 27529670)) else (if q < 27668024 then (q == 27628692) else (if q < 27671887 then (q == 27668024) else (q == 27671887)))) else (if q < 27807535 then (if q < 27738827 then (q == 27722078) else (q == 27738827)) else (if q < 27823573 then (q == 27807535) else (if q < 27873764 then (q == 27823573) else (q == 27873764)))))) else (if q < 28584296 then (if q < 28224541 then (if q < 27998553 then (if q < 27981804 then (q == 27911438) else (q == 27981804)) else (if q < 28090281 then (q == 27998553) else (if q < 28150541 then (q == 28090281) else (q == 28150541)))) else (if q < 28284801 then (if q < 28241967 then (q == 28224541) else (q == 28241967)) else (if q < 28399631 then (q == 28284801) else (if q < 28567547 then (q == 28399631) else (q == 28567547))))) else (if q < 29115941 then (if q < 28833872 then (if q < 28773612 then (q == 28584296) else (q == 28773612)) else (if q < 28898076 then (q == 28833872) else (if q < 29055740 then (q == 28898076) else (q == 29055740)))) else (if q < 29133367 then (if q < 29116618 then (q == 29115941) else (q == 29116618)) else (if q < 29250878 then (q == 29133367) else (if q < 29267627 then (q == 29250878) else (q == 29267627))))))) else (if q < 30206482 then (if q < 29789476 then (if q < 29496661 then (if q < 29412019 then (if q < 29359355 then (q == 29321681) else (q == 29359355)) else (if q < 29429721 then (q == 29412019) else (if q < 29446470 then (q == 29429721) else (q == 29446470)))) else (if q < 29581407 then (if q < 29550373 then (q == 29496661) else (q == 29550373)) else (if q < 29689884 then (q == 29581407) else (if q < 29729216 then (q == 29689884) else (q == 29729216))))) else (if q < 30015464 then (if q < 29864153 then (if q < 29863476 then (q == 29789476) else (q == 29863476)) else (if q < 29880902 then (q == 29864153) else (if q < 29923736 then (q == 29880902) else (q == 29923736)))) else (if q < 30068128 then (if q < 30032213 then (q == 30015464) else (q == 30032213)) else (if q < 30106890 then (q == 30068128) else (if q < 30167150 then (q == 30106890) else (q == 30167150)))))) else (if q < 31328819 then (if q < 30779748 then (if q < 30345993 then (if q < 30342130 then (q == 30206482) else (q == 30342130)) else (if q < 30537011 then (q == 30345993) else (if q < 30762999 then (q == 30537011) else (q == 30762999)))) else (if q < 30998290 then (if q < 30891201 then (q == 30779748) else (q == 30891201)) else (if q < 31308207 then (q == 30998290) else (if q < 31312070 then (q == 31308207) else (q == 31312070))))) else (if q < 31654399 then (if q < 31487050 then (if q < 31379010 then (q == 31328819) else (q == 31379010)) else (if q < 31547310 then (q == 31487050) else (if q < 31638736 then (q == 31547310) else (q == 31638736)))) else (if q < 31790047 then (if q < 31745825 then (q == 31654399) else (q == 31745825)) else (if q < 31806085 then (q == 31790047) else (if q < 31964316 then (q == 31806085) else (q == 31964316)))))))) else (if q < 35800091 then (if q < 33711728 then (if q < 32820328 then (if q < 32294845 then (if q < 32035119 then (if q < 31984928 then (q == 31981065) else (q == 31984928)) else (if q < 32072793 then (q == 32035119) else (if q < 32224479 then (q == 32072793) else (q == 32224479)))) else (if q < 32403322 then (if q < 32401934 then (q == 32294845) else (q == 32401934)) else (if q < 32537582 then (q == 32403322) else (if q < 32756124 then (q == 32537582) else (q == 32756124))))) else (if q < 33428982 then (if q < 33086653 then (if q < 32880588 then (q == 32820328) else (q == 32880588)) else (if q < 33369399 then (q == 33086653) else (if q < 33412233 then (q == 33369399) else (q == 33412233)))) else (if q < 33503659 then (if q < 33429659 then (q == 33428982) else (q == 33429659)) else (if q < 33563919 then (q == 33503659) else (if q < 33672396 then (q == 33563919) else (q == 33672396)))))) else (if q < 34328505 then (if q < 34042257 then (if q < 33846665 then (if q < 33742762 then (q == 33711728) else (q == 33742762)) else (if q < 33863414 then (q == 33846665) else (if q < 34025508 then (q == 33863414) else (q == 34025508)))) else (if q < 34176517 then (if q < 34159768 then (q == 34042257) else (q == 34159768)) else (if q < 34177194 then (q == 34176517) else (if q < 34268245 then (q == 34177194) else (q == 34268245))))) else (if q < 35294582 then (if q < 34459263 then (if q < 34419931 then (q == 34328505) else (q == 34419931)) else (if q < 34519523 then (q == 34459263) else (if q < 35076040 then (q == 34519523) else (q == 35076040)))) else (if q < 35469562 then (if q < 35311331 then (q == 35294582) else (q == 35311331)) else (if q < 35621248 then (q == 35469562) else (if q < 35625111 then (q == 35621248) else (q == 35625111))))))) else (if q < 38338549 then (if q < 37133369 then (if q < 36217097 then (if q < 35967440 then (if q < 35907180 then (q == 35800091) else (q == 35907180)) else (if q < 36042117 then (q == 35967440) else (if q < 36058866 then (q == 36042117) else (q == 36058866)))) else (if q < 36385834 then (if q < 36277357 then (q == 36217097) else (q == 36277357)) else (if q < 36714975 then (q == 36385834) else (if q < 37069165 then (q == 36714975) else (q == 37069165))))) else (if q < 37816700 then (if q < 37665014 then (if q < 37351911 then (q == 37133369) else (q == 37351911)) else (if q < 37682440 then (q == 37665014) else (if q < 37725274 then (q == 37682440) else (q == 37725274)))) else (if q < 38024769 then (if q < 38008020 then (q == 37816700) else (q == 38008020)) else (if q < 38099446 then (q == 38024769) else (if q < 38159706 then (q == 38099446) else (q == 38159706)))))) else (if q < 40355158 then (if q < 39547363 then (if q < 38581286 then (if q < 38472809 then (q == 38338549) else (q == 38472809)) else (if q < 38755555 then (q == 38581286) else (if q < 38772304 then (q == 38755555) else (q == 38772304)))) else (if q < 39782603 then (if q < 39607623 then (q == 39547363) else (q == 39607623)) else (if q < 40203472 then (q == 39782603) else (if q < 40220221 then (q == 40203472) else (q == 40220221))))) else (if q < 42321061 then (if q < 41664952 then (if q < 40530138 then (q == 40355158) else (q == 40530138)) else (if q < 41978055 then (q == 41664952) else (if q < 42260801 then (q == 41978055) else (q == 42260801)))) else (if q < 43860404 then (if q < 42412487 then (q == 42321061) else (if q < 43068596 then (q == 42412487) else (q == 43068596))) else (if q < 44516513 then (q == 43860404) else (if q < 46573842 then (q == 44516513) else (q == 46573842))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 145648528 21098794 hit5) (upCost.drop 0) 5 54136002 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 29) 3 46573842 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 29) 2 32601961 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 28) 3 46573842 0 = false := by
  change scan (hit5) (13971881 :: downCost.drop 29) 3 46573842 0 = false
  exact scan_reassemble (hit5) 13971881 (downCost.drop 29) 3 46573842 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 28) 2 32623880 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 27) 3 46573842 0 = false := by
  change scan (hit5) (13949962 :: downCost.drop 28) 3 46573842 0 = false
  exact scan_reassemble (hit5) 13949962 (downCost.drop 28) 3 46573842 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 27) 2 32636324 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 26) 3 46573842 0 = false := by
  change scan (hit5) (13937518 :: downCost.drop 27) 3 46573842 0 = false
  exact scan_reassemble (hit5) 13937518 (downCost.drop 27) 3 46573842 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 26) 2 32680290 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 25) 3 46573842 0 = false := by
  change scan (hit5) (13893552 :: downCost.drop 26) 3 46573842 0 = false
  exact scan_reassemble (hit5) 13893552 (downCost.drop 26) 3 46573842 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 25) 2 32715741 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 24) 3 46573842 0 = false := by
  change scan (hit5) (13858101 :: downCost.drop 25) 3 46573842 0 = false
  exact scan_reassemble (hit5) 13858101 (downCost.drop 25) 3 46573842 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 24) 2 32779424 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 23) 3 46573842 0 = false := by
  change scan (hit5) (13794418 :: downCost.drop 24) 3 46573842 0 = false
  exact scan_reassemble (hit5) 13794418 (downCost.drop 24) 3 46573842 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 23) 2 32886870 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 22) 3 46573842 0 = false := by
  change scan (hit5) (13686972 :: downCost.drop 23) 3 46573842 0 = false
  exact scan_reassemble (hit5) 13686972 (downCost.drop 23) 3 46573842 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 22) 2 32951583 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 21) 3 46573842 0 = false := by
  change scan (hit5) (13622259 :: downCost.drop 22) 3 46573842 0 = false
  exact scan_reassemble (hit5) 13622259 (downCost.drop 22) 3 46573842 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 21) 2 32986960 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 20) 3 46573842 0 = false := by
  change scan (hit5) (13586882 :: downCost.drop 21) 3 46573842 0 = false
  exact scan_reassemble (hit5) 13586882 (downCost.drop 21) 3 46573842 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 20) 2 33064163 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 19) 3 46573842 0 = false := by
  change scan (hit5) (13509679 :: downCost.drop 20) 3 46573842 0 = false
  exact scan_reassemble (hit5) 13509679 (downCost.drop 20) 3 46573842 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 19) 2 33106157 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 18) 3 46573842 0 = false := by
  change scan (hit5) (13467685 :: downCost.drop 19) 3 46573842 0 = false
  exact scan_reassemble (hit5) 13467685 (downCost.drop 19) 3 46573842 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 18) 2 33197362 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 17) 3 46573842 0 = false := by
  change scan (hit5) (13376480 :: downCost.drop 18) 3 46573842 0 = false
  exact scan_reassemble (hit5) 13376480 (downCost.drop 18) 3 46573842 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 17) 2 33601934 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 16) 3 46573842 0 = false := by
  change scan (hit5) (12971908 :: downCost.drop 17) 3 46573842 0 = false
  exact scan_reassemble (hit5) 12971908 (downCost.drop 17) 3 46573842 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 16) 2 33745081 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 15) 3 46573842 0 = false := by
  change scan (hit5) (12828761 :: downCost.drop 16) 3 46573842 0 = false
  exact scan_reassemble (hit5) 12828761 (downCost.drop 16) 3 46573842 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 15) 2 33985812 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 14) 3 46573842 0 = false := by
  change scan (hit5) (12588030 :: downCost.drop 15) 3 46573842 0 = false
  exact scan_reassemble (hit5) 12588030 (downCost.drop 15) 3 46573842 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 14) 2 34073419 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 13) 3 46573842 0 = false := by
  change scan (hit5) (12500423 :: downCost.drop 14) 3 46573842 0 = false
  exact scan_reassemble (hit5) 12500423 (downCost.drop 14) 3 46573842 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 13) 2 34571683 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 12) 3 46573842 0 = false := by
  change scan (hit5) (12002159 :: downCost.drop 13) 3 46573842 0 = false
  exact scan_reassemble (hit5) 12002159 (downCost.drop 13) 3 46573842 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 12) 2 34684188 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 11) 3 46573842 0 = false := by
  change scan (hit5) (11889654 :: downCost.drop 12) 3 46573842 0 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 12) 3 46573842 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 11) 2 35049553 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 10) 3 46573842 0 = false := by
  change scan (hit5) (11524289 :: downCost.drop 11) 3 46573842 0 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 11) 3 46573842 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 10) 2 35459297 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 9) 3 46573842 0 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 3 46573842 0 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 3 46573842 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 10) 2 35758816 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 10) 1 24644271 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 9) 2 35758816 10815026 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 35758816 10815026 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 35758816 10815026
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 8) 3 46573842 0 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 3 46573842 0 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 3 46573842 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 10) 2 36250269 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 10) 1 25135724 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 9) 2 36250269 10323573 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 36250269 10323573 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 36250269 10323573
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 9) 1 25435243 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 8) 2 36250269 10323573 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 36250269 10323573 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 36250269 10323573
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 7) 3 46573842 0 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 3 46573842 0 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 3 46573842 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 10) 2 36795605 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 10) 1 25681060 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 9) 2 36795605 9778237 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 36795605 9778237 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 36795605 9778237
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 9) 1 25980579 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 8) 2 36795605 9778237 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 36795605 9778237 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 36795605 9778237
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 8) 1 26472032 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 7) 2 36795605 9778237 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 36795605 9778237 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 36795605 9778237
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 6) 3 46573842 0 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 3 46573842 0 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 3 46573842 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 10) 2 36990011 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 10) 1 25875466 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 9) 2 36990011 9583831 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 36990011 9583831 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 36990011 9583831
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 9) 1 26174985 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 8) 2 36990011 9583831 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 36990011 9583831 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 36990011 9583831
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 8) 1 26666438 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 7) 2 36990011 9583831 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 36990011 9583831 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 36990011 9583831
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 7) 1 27211774 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 6) 2 36990011 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 2 36990011 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 2 36990011 9583831
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 5) 3 46573842 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 6) 3 46573842 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 6) 3 46573842 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 10) 2 38063262 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 10) 1 26948717 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 9) 2 38063262 8510580 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 38063262 8510580 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 38063262 8510580
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 9) 1 27248236 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 8) 2 38063262 8510580 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 38063262 8510580 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 38063262 8510580
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 8) 1 27739689 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 7) 2 38063262 8510580 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 38063262 8510580 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 38063262 8510580
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 7) 1 28285025 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 6) 2 38063262 8510580 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 2 38063262 8510580 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 2 38063262 8510580
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 6) 1 28479431 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 5) 2 38063262 8510580 = false := by
  change scan (hit5) (9583831 :: downCost.drop 6) 2 38063262 8510580 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 6) 2 38063262 8510580
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 4) 3 46573842 0 = false := by
  change scan (hit5) (8510580 :: downCost.drop 5) 3 46573842 0 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 5) 3 46573842 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 10) 2 38299198 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 10) 1 27184653 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 9) 2 38299198 8274644 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 38299198 8274644 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 38299198 8274644
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 9) 1 27484172 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 8) 2 38299198 8274644 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 38299198 8274644 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 38299198 8274644
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 8) 1 27975625 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 7) 2 38299198 8274644 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 38299198 8274644 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 38299198 8274644
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 7) 1 28520961 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 6) 2 38299198 8274644 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 2 38299198 8274644 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 2 38299198 8274644
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 6) 1 28715367 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 5) 2 38299198 8274644 = false := by
  change scan (hit5) (9583831 :: downCost.drop 6) 2 38299198 8274644 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 6) 2 38299198 8274644
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 5) 1 29788618 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 4) 2 38299198 8274644 = false := by
  change scan (hit5) (8510580 :: downCost.drop 5) 2 38299198 8274644 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 5) 2 38299198 8274644
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 3) 3 46573842 0 = false := by
  change scan (hit5) (8274644 :: downCost.drop 4) 3 46573842 0 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 4) 3 46573842 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 10) 2 38793575 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 10) 1 27679030 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 9) 2 38793575 7780267 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 38793575 7780267 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 38793575 7780267
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 9) 1 27978549 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 8) 2 38793575 7780267 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 38793575 7780267 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 38793575 7780267
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 8) 1 28470002 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 7) 2 38793575 7780267 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 38793575 7780267 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 38793575 7780267
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 7) 1 29015338 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 6) 2 38793575 7780267 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 2 38793575 7780267 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 2 38793575 7780267
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 6) 1 29209744 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 5) 2 38793575 7780267 = false := by
  change scan (hit5) (9583831 :: downCost.drop 6) 2 38793575 7780267 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 6) 2 38793575 7780267
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 5) 1 30282995 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 4) 2 38793575 7780267 = false := by
  change scan (hit5) (8510580 :: downCost.drop 5) 2 38793575 7780267 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 5) 2 38793575 7780267
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 4) 1 30518931 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 3) 2 38793575 7780267 = false := by
  change scan (hit5) (8274644 :: downCost.drop 4) 2 38793575 7780267 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 4) 2 38793575 7780267
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 2) 3 46573842 0 = false := by
  change scan (hit5) (7780267 :: downCost.drop 3) 3 46573842 0 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 3) 3 46573842 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 10) 2 39052328 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 10) 1 27937783 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 9) 2 39052328 7521514 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 39052328 7521514 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 39052328 7521514
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 9) 1 28237302 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 8) 2 39052328 7521514 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 39052328 7521514 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 39052328 7521514
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 8) 1 28728755 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 7) 2 39052328 7521514 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 39052328 7521514 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 39052328 7521514
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 7) 1 29274091 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 6) 2 39052328 7521514 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 2 39052328 7521514 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 2 39052328 7521514
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 6) 1 29468497 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 5) 2 39052328 7521514 = false := by
  change scan (hit5) (9583831 :: downCost.drop 6) 2 39052328 7521514 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 6) 2 39052328 7521514
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 5) 1 30541748 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 4) 2 39052328 7521514 = false := by
  change scan (hit5) (8510580 :: downCost.drop 5) 2 39052328 7521514 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 5) 2 39052328 7521514
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 4) 1 30777684 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 3) 2 39052328 7521514 = false := by
  change scan (hit5) (8274644 :: downCost.drop 4) 2 39052328 7521514 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 4) 2 39052328 7521514
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 3) 1 31272061 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 2) 2 39052328 7521514 = false := by
  change scan (hit5) (7780267 :: downCost.drop 3) 2 39052328 7521514 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 3) 2 39052328 7521514
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 1) 3 46573842 0 = false := by
  change scan (hit5) (7521514 :: downCost.drop 2) 3 46573842 0 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 2) 3 46573842 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 10) 2 40776829 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 10) 1 29662284 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 9) 2 40776829 5797013 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 40776829 5797013 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 40776829 5797013
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 9) 1 29961803 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 8) 2 40776829 5797013 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 40776829 5797013 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 40776829 5797013
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 8) 1 30453256 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 7) 2 40776829 5797013 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 40776829 5797013 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 40776829 5797013
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 7) 1 30998592 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 6) 2 40776829 5797013 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 2 40776829 5797013 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 2 40776829 5797013
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 6) 1 31192998 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 5) 2 40776829 5797013 = false := by
  change scan (hit5) (9583831 :: downCost.drop 6) 2 40776829 5797013 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 6) 2 40776829 5797013
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 5) 1 32266249 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 4) 2 40776829 5797013 = false := by
  change scan (hit5) (8510580 :: downCost.drop 5) 2 40776829 5797013 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 5) 2 40776829 5797013
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 4) 1 32502185 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 3) 2 40776829 5797013 = false := by
  change scan (hit5) (8274644 :: downCost.drop 4) 2 40776829 5797013 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 4) 2 40776829 5797013
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 3) 1 32996562 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 2) 2 40776829 5797013 = false := by
  change scan (hit5) (7780267 :: downCost.drop 3) 2 40776829 5797013 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 3) 2 40776829 5797013
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 2) 1 33255315 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 1) 2 40776829 5797013 = false := by
  change scan (hit5) (7521514 :: downCost.drop 2) 2 40776829 5797013 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 2) 2 40776829 5797013
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 46573842 0 = false := by
  change scan (hit5) (5797013 :: downCost.drop 1) 3 46573842 0 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 1) 3 46573842 0
    (by decide) (by decide) down5Chunk128 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 145648528 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 145648528 75234796 3 5 21098794 28660954 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := SparseExchangePoints.answer
