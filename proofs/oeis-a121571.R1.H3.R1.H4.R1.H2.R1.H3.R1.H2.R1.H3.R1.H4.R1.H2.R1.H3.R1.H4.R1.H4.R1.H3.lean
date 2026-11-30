import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1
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



private def downCost : List ℕ := [8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 147901561+72981763 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 33490070 then (if q < 29397753 then (if q < 27772767 then (if q < 27111963 then (if q < 26684315 then (if q < 26455854 then (if q < 26439105 then (if q < 26436493 then (q == 26388914) else (q == 26436493)) else (if q < 26453118 then (q == 26439105) else (q == 26453118))) else (if q < 26571450 then (if q < 26544970 then (q == 26455854) else (q == 26544970)) else (if q < 26610782 then (q == 26571450) else (if q < 26667566 then (q == 26610782) else (q == 26667566))))) else (if q < 26876723 then (if q < 26762468 then (if q < 26746430 then (q == 26684315) else (q == 26746430)) else (if q < 26769634 then (q == 26762468) else (if q < 26807308 then (q == 26769634) else (q == 26807308)))) else (if q < 27012371 then (if q < 26967061 then (q == 26876723) else (q == 26967061)) else (if q < 27027321 then (q == 27012371) else (if q < 27051703 then (q == 27027321) else (q == 27051703)))))) else (if q < 27463417 then (if q < 27244926 then (if q < 27186640 then (if q < 27136449 then (q == 27111963) else (q == 27136449)) else (if q < 27201079 then (q == 27186640) else (if q < 27203389 then (q == 27201079) else (q == 27203389)))) else (if q < 27305186 then (if q < 27295117 then (q == 27244926) else (q == 27295117)) else (if q < 27340424 then (q == 27305186) else (if q < 27355377 then (q == 27340424) else (q == 27355377))))) else (if q < 27623170 then (if q < 27554843 then (if q < 27480166 then (q == 27463417) else (q == 27480166)) else (if q < 27583838 then (q == 27554843) else (if q < 27615103 then (q == 27583838) else (q == 27615103)))) else (if q < 27712507 then (if q < 27668480 then (q == 27623170) else (q == 27668480)) else (if q < 27722192 then (q == 27712507) else (if q < 27758818 then (q == 27722192) else (q == 27758818))))))) else (if q < 28628779 then (if q < 28102912 then (if q < 27897172 then (if q < 27859498 then (if q < 27774856 then (q == 27772767) else (q == 27774856)) else (if q < 27884410 then (q == 27859498) else (q == 27884410))) else (if q < 27951226 then (if q < 27901035 then (q == 27897172) else (q == 27901035)) else (if q < 27967975 then (q == 27951226) else (if q < 28052721 then (q == 27967975) else (q == 28052721))))) else (if q < 28227701 then (if q < 28183905 then (if q < 28167156 then (q == 28102912) else (q == 28167156)) else (if q < 28210385 then (q == 28183905) else (if q < 28210952 then (q == 28210385) else (q == 28210952)))) else (if q < 28385365 then (if q < 28368616 then (q == 28227701) else (q == 28368616)) else (if q < 28446243 then (q == 28385365) else (if q < 28520302 then (q == 28446243) else (q == 28520302)))))) else (if q < 29102352 then (if q < 28840014 then (if q < 28651306 then (if q < 28634557 then (q == 28628779) else (q == 28634557)) else (if q < 28724895 then (q == 28651306) else (if q < 28785155 then (q == 28724895) else (q == 28785155)))) else (if q < 28994312 then (if q < 28934052 then (q == 28840014) else (q == 28934052)) else (if q < 29002760 then (q == 28994312) else (if q < 29063020 then (q == 29002760) else (q == 29063020))))) else (if q < 29307415 then (if q < 29222773 then (if q < 29193778 then (q == 29102352) else (q == 29193778)) else (if q < 29254038 then (q == 29222773) else (if q < 29284888 then (q == 29254038) else (q == 29284888)))) else (if q < 29345766 then (if q < 29345089 then (q == 29307415) else (q == 29345089)) else (if q < 29362515 then (q == 29345766) else (if q < 29381004 then (q == 29362515) else (q == 29381004)))))))) else (if q < 31263353 then (if q < 30093301 then (if q < 29725809 then (if q < 29550829 then (if q < 29496775 then (if q < 29480026 then (q == 29397753) else (q == 29480026)) else (if q < 29532690 then (q == 29496775) else (q == 29532690))) else (if q < 29641167 then (if q < 29590161 then (q == 29550829) else (q == 29590161)) else (if q < 29658869 then (q == 29641167) else (if q < 29675618 then (q == 29658869) else (q == 29675618))))) else (if q < 29941739 then (if q < 29779521 then (if q < 29741847 then (q == 29725809) else (q == 29741847)) else (if q < 29810555 then (q == 29779521) else (if q < 29849887 then (q == 29810555) else (q == 29849887)))) else (if q < 29968219 then (if q < 29958364 then (q == 29941739) else (q == 29958364)) else (if q < 30018624 then (q == 29968219) else (if q < 30092624 then (q == 30018624) else (q == 30092624)))))) else (if q < 30701955 then (if q < 30297276 then (if q < 30152884 then (if q < 30110050 then (q == 30093301) else (q == 30110050)) else (if q < 30250965 then (q == 30152884) else (if q < 30267714 then (q == 30250965) else (q == 30267714)))) else (if q < 30597848 then (if q < 30435630 then (q == 30297276) else (q == 30435630)) else (if q < 30641695 then (q == 30597848) else (if q < 30691886 then (q == 30641695) else (q == 30691886))))) else (if q < 30984701 then (if q < 30766159 then (if q < 30752146 then (q == 30701955) else (q == 30752146)) else (if q < 30923823 then (q == 30766159) else (if q < 30980607 then (q == 30923823) else (q == 30980607)))) else (if q < 31120349 then (if q < 31118961 then (q == 30984701) else (q == 31118961)) else (if q < 31189764 then (q == 31120349) else (if q < 31227438 then (q == 31189764) else (q == 31227438))))))) else (if q < 32193464 then (if q < 31608158 then (if q < 31449490 then (if q < 31297804 then (if q < 31280102 then (q == 31263353) else (q == 31280102)) else (if q < 31347995 then (q == 31297804) else (if q < 31364744 then (q == 31347995) else (q == 31364744)))) else (if q < 31537355 then (if q < 31499681 then (q == 31449490) else (q == 31499681)) else (if q < 31541218 then (q == 31537355) else (if q < 31557967 then (q == 31541218) else (q == 31557967))))) else (if q < 31883547 then (if q < 31732236 then (if q < 31716198 then (q == 31608158) else (q == 31716198)) else (if q < 31776458 then (q == 31732236) else (if q < 31867884 then (q == 31776458) else (q == 31867884)))) else (if q < 31974973 then (if q < 31936211 then (q == 31883547) else (q == 31936211)) else (if q < 32025548 then (q == 31974973) else (if q < 32035233 then (q == 32025548) else (q == 32035233)))))) else (if q < 32947598 then (if q < 32523993 then (if q < 32214076 then (if q < 32210213 then (q == 32193464) else (q == 32210213)) else (if q < 32264267 then (q == 32214076) else (if q < 32480197 then (q == 32264267) else (q == 32480197)))) else (if q < 32681657 then (if q < 32631082 then (q == 32523993) else (q == 32631082)) else (if q < 32742535 then (q == 32681657) else (if q < 32759284 then (q == 32742535) else (q == 32759284))))) else (if q < 33230344 then (if q < 33037936 then (if q < 32985272 then (q == 32947598) else (q == 32985272)) else (if q < 33176290 then (q == 33037936) else (if q < 33180153 then (q == 33176290) else (q == 33180153)))) else (if q < 33315801 then (if q < 33247093 then (q == 33230344) else (q == 33247093)) else (if q < 33355133 then (q == 33315801) else (if q < 33415393 then (q == 33355133) else (q == 33415393))))))))) else (if q < 38920499 then (if q < 35714748 then (if q < 34405665 then (if q < 33832399 then (if q < 33658130 then (if q < 33598547 then (if q < 33506819 then (q == 33490070) else (q == 33506819)) else (if q < 33641381 then (q == 33598547) else (q == 33641381))) else (if q < 33694045 then (if q < 33658807 then (q == 33658130) else (q == 33658807)) else (if q < 33732807 then (q == 33694045) else (if q < 33793067 then (q == 33732807) else (q == 33793067))))) else (if q < 34092562 then (if q < 33940876 then (if q < 33903202 then (q == 33832399) else (q == 33903202)) else (if q < 33971910 then (q == 33940876) else (if q < 34075813 then (q == 33971910) else (q == 34075813)))) else (if q < 34254656 then (if q < 34162928 then (q == 34092562) else (q == 34162928)) else (if q < 34271405 then (q == 34254656) else (if q < 34388916 then (q == 34271405) else (q == 34388916)))))) else (if q < 35280316 then (if q < 34748671 then (if q < 34564006 then (if q < 34406342 then (q == 34405665) else (q == 34406342)) else (if q < 34624207 then (q == 34564006) else (if q < 34688411 then (q == 34624207) else (q == 34688411)))) else (if q < 34954736 then (if q < 34937987 then (q == 34748671) else (q == 34937987)) else (if q < 35004927 then (q == 34954736) else (if q < 35237482 then (q == 35004927) else (q == 35237482))))) else (if q < 35540479 then (if q < 35371742 then (if q < 35297742 then (q == 35280316) else (q == 35297742)) else (if q < 35432002 then (q == 35371742) else (if q < 35523730 then (q == 35432002) else (q == 35523730)))) else (if q < 35610845 then (if q < 35576394 then (q == 35540479) else (q == 35576394)) else (if q < 35661036 then (q == 35610845) else (if q < 35698710 then (q == 35661036) else (q == 35698710))))))) else (if q < 37489331 then (if q < 36288014 then (if q < 36029239 then (if q < 35854259 then (if q < 35850396 then (q == 35714748) else (q == 35850396)) else (if q < 35893591 then (q == 35854259) else (if q < 36027851 then (q == 35893591) else (q == 36027851)))) else (if q < 36136328 then (if q < 36045277 then (q == 36029239) else (q == 36045277)) else (if q < 36196588 then (q == 36136328) else (if q < 36271265 then (q == 36196588) else (q == 36271265))))) else (if q < 37055576 then (if q < 36506505 then (if q < 36446245 then (q == 36288014) else (q == 36446245)) else (if q < 36944123 then (q == 36506505) else (if q < 36995316 then (q == 36944123) else (q == 36995316)))) else (if q < 37298313 then (if q < 37162665 then (q == 37055576) else (q == 37162665)) else (if q < 37337645 then (q == 37298313) else (if q < 37472582 then (q == 37337645) else (q == 37472582)))))) else (if q < 37954422 then (if q < 37668174 then (if q < 37543385 then (if q < 37493194 then (q == 37489331) else (q == 37493194)) else (if q < 37581059 then (q == 37543385) else (if q < 37651425 then (q == 37581059) else (q == 37651425)))) else (if q < 37894162 then (if q < 37803111 then (q == 37668174) else (q == 37803111)) else (if q < 37910200 then (q == 37894162) else (if q < 37911588 then (q == 37910200) else (q == 37911588))))) else (if q < 38253917 then (if q < 38085180 then (if q < 38045848 then (q == 37954422) else (q == 38045848)) else (if q < 38145440 then (q == 38085180) else (if q < 38237168 then (q == 38145440) else (q == 38237168)))) else (if q < 38388854 then (if q < 38328594 then (q == 38253917) else (q == 38328594)) else (if q < 38567697 then (q == 38388854) else (if q < 38701957 then (q == 38567697) else (q == 38701957)))))))) else (if q < 42398221 then (if q < 40340892 then (if q < 39593357 then (if q < 39219994 then (if q < 38984703 then (if q < 38937248 then (q == 38920499) else (q == 38937248)) else (if q < 39001452 then (q == 38984703) else (q == 39001452))) else (if q < 39533097 then (if q < 39251028 then (q == 39219994) else (q == 39251028)) else (if q < 39533774 then (q == 39533097) else (if q < 39550523 then (q == 39533774) else (q == 39550523))))) else (if q < 39876103 then (if q < 39684783 then (if q < 39668034 then (q == 39593357) else (q == 39668034)) else (if q < 39776511 then (q == 39684783) else (if q < 39836771 then (q == 39776511) else (q == 39836771)))) else (if q < 40011751 then (if q < 39967529 then (q == 39876103) else (q == 39967529)) else (if q < 40027789 then (q == 40011751) else (if q < 40206632 then (q == 40027789) else (q == 40206632)))))) else (if q < 41633937 then (if q < 40759286 then (if q < 40449369 then (if q < 40432620 then (q == 40340892) else (q == 40432620)) else (if q < 40584306 then (q == 40449369) else (if q < 40623638 then (q == 40584306) else (q == 40623638)))) else (if q < 41308357 then (if q < 40977828 then (q == 40759286) else (q == 40977828)) else (if q < 41415446 then (q == 41308357) else (if q < 41475706 then (q == 41415446) else (q == 41475706))))) else (if q < 41964466 then (if q < 41725363 then (if q < 41650686 then (q == 41633937) else (q == 41650686)) else (if q < 41785623 then (q == 41725363) else (if q < 41894100 then (q == 41785623) else (q == 41894100)))) else (if q < 42207203 then (if q < 42071555 then (q == 41964466) else (q == 42071555)) else (if q < 42223241 then (q == 42207203) else (if q < 42381472 then (q == 42223241) else (q == 42381472))))))) else (if q < 45290869 then (if q < 43846138 then (if q < 43233540 then (if q < 42550209 then (if q < 42489949 then (q == 42398221) else (q == 42489949)) else (if q < 42641635 then (q == 42550209) else (if q < 43173280 then (q == 42641635) else (q == 43173280)))) else (if q < 43516286 then (if q < 43297744 then (q == 43233540) else (q == 43297744)) else (if q < 43533035 then (q == 43516286) else (if q < 43829389 then (q == 43533035) else (q == 43829389))))) else (if q < 44189144 then (if q < 43981075 then (if q < 43846815 then (q == 43846138) else (q == 43846815)) else (if q < 44089552 then (q == 43981075) else (if q < 44128884 then (q == 44089552) else (q == 44128884)))) else (if q < 44280570 then (if q < 44263821 then (q == 44189144) else (q == 44263821)) else (if q < 44745661 then (q == 44280570) else (if q < 44936679 then (q == 44745661) else (q == 44936679)))))) else (if q < 47769067 then (if q < 46038404 then (if q < 45728487 then (if q < 45711738 then (q == 45290869) else (q == 45711738)) else (if q < 45886718 then (q == 45728487) else (if q < 45946978 then (q == 45886718) else (q == 45946978)))) else (if q < 46694513 then (if q < 46384596 then (q == 46038404) else (q == 46384596)) else (if q < 46802990 then (q == 46694513) else (if q < 47486321 then (q == 46802990) else (q == 47486321))))) else (if q < 48576862 then (if q < 48142430 then (if q < 47829327 then (q == 47769067) else (q == 47829327)) else (if q < 48425176 then (q == 48142430) else (if q < 48441925 then (q == 48425176) else (q == 48441925)))) else (if q < 50199759 then (if q < 50024779 then (q == 48576862) else (q == 50024779)) else (if q < 52082108 then (q == 50199759) else (if q < 52738217 then (q == 52082108) else (q == 52738217))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 147901561 26369055 hit4) (upCost.drop 0) 4 46612708 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 26) 3 52738217 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 26) 2 38766336 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 25) 3 52738217 0 = false := by
  change scan (hit4) (13971881 :: downCost.drop 26) 3 52738217 0 = false
  exact scan_reassemble (hit4) 13971881 (downCost.drop 26) 3 52738217 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 25) 2 38788255 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 24) 3 52738217 0 = false := by
  change scan (hit4) (13949962 :: downCost.drop 25) 3 52738217 0 = false
  exact scan_reassemble (hit4) 13949962 (downCost.drop 25) 3 52738217 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 24) 2 38800699 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 23) 3 52738217 0 = false := by
  change scan (hit4) (13937518 :: downCost.drop 24) 3 52738217 0 = false
  exact scan_reassemble (hit4) 13937518 (downCost.drop 24) 3 52738217 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 23) 2 38844665 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 22) 3 52738217 0 = false := by
  change scan (hit4) (13893552 :: downCost.drop 23) 3 52738217 0 = false
  exact scan_reassemble (hit4) 13893552 (downCost.drop 23) 3 52738217 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 22) 2 38880116 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 21) 3 52738217 0 = false := by
  change scan (hit4) (13858101 :: downCost.drop 22) 3 52738217 0 = false
  exact scan_reassemble (hit4) 13858101 (downCost.drop 22) 3 52738217 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 21) 2 38943799 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 20) 3 52738217 0 = false := by
  change scan (hit4) (13794418 :: downCost.drop 21) 3 52738217 0 = false
  exact scan_reassemble (hit4) 13794418 (downCost.drop 21) 3 52738217 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 20) 2 39051245 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 19) 3 52738217 0 = false := by
  change scan (hit4) (13686972 :: downCost.drop 20) 3 52738217 0 = false
  exact scan_reassemble (hit4) 13686972 (downCost.drop 20) 3 52738217 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 19) 2 39115958 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 18) 3 52738217 0 = false := by
  change scan (hit4) (13622259 :: downCost.drop 19) 3 52738217 0 = false
  exact scan_reassemble (hit4) 13622259 (downCost.drop 19) 3 52738217 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 18) 2 39151335 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 17) 3 52738217 0 = false := by
  change scan (hit4) (13586882 :: downCost.drop 18) 3 52738217 0 = false
  exact scan_reassemble (hit4) 13586882 (downCost.drop 18) 3 52738217 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 17) 2 39228538 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 16) 3 52738217 0 = false := by
  change scan (hit4) (13509679 :: downCost.drop 17) 3 52738217 0 = false
  exact scan_reassemble (hit4) 13509679 (downCost.drop 17) 3 52738217 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 16) 2 39270532 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 15) 3 52738217 0 = false := by
  change scan (hit4) (13467685 :: downCost.drop 16) 3 52738217 0 = false
  exact scan_reassemble (hit4) 13467685 (downCost.drop 16) 3 52738217 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 15) 2 39361737 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 14) 3 52738217 0 = false := by
  change scan (hit4) (13376480 :: downCost.drop 15) 3 52738217 0 = false
  exact scan_reassemble (hit4) 13376480 (downCost.drop 15) 3 52738217 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 14) 2 39766309 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 13) 3 52738217 0 = false := by
  change scan (hit4) (12971908 :: downCost.drop 14) 3 52738217 0 = false
  exact scan_reassemble (hit4) 12971908 (downCost.drop 14) 3 52738217 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 13) 2 39909456 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 12) 3 52738217 0 = false := by
  change scan (hit4) (12828761 :: downCost.drop 13) 3 52738217 0 = false
  exact scan_reassemble (hit4) 12828761 (downCost.drop 13) 3 52738217 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 12) 2 40150187 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 11) 3 52738217 0 = false := by
  change scan (hit4) (12588030 :: downCost.drop 12) 3 52738217 0 = false
  exact scan_reassemble (hit4) 12588030 (downCost.drop 12) 3 52738217 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 11) 2 40237794 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 10) 3 52738217 0 = false := by
  change scan (hit4) (12500423 :: downCost.drop 11) 3 52738217 0 = false
  exact scan_reassemble (hit4) 12500423 (downCost.drop 11) 3 52738217 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 10) 2 40736058 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 9) 3 52738217 0 = false := by
  change scan (hit4) (12002159 :: downCost.drop 10) 3 52738217 0 = false
  exact scan_reassemble (hit4) 12002159 (downCost.drop 10) 3 52738217 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 9) 2 40848563 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 8) 3 52738217 0 = false := by
  change scan (hit4) (11889654 :: downCost.drop 9) 3 52738217 0 = false
  exact scan_reassemble (hit4) 11889654 (downCost.drop 9) 3 52738217 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 8) 2 41213928 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 7) 3 52738217 0 = false := by
  change scan (hit4) (11524289 :: downCost.drop 8) 3 52738217 0 = false
  exact scan_reassemble (hit4) 11524289 (downCost.drop 8) 3 52738217 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 7) 2 41623672 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 6) 3 52738217 0 = false := by
  change scan (hit4) (11114545 :: downCost.drop 7) 3 52738217 0 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 7) 3 52738217 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 7) 2 41923191 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 7) 1 30808646 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 6) 2 41923191 10815026 = false := by
  change scan (hit4) (11114545 :: downCost.drop 7) 2 41923191 10815026 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 7) 2 41923191 10815026
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 5) 3 52738217 0 = false := by
  change scan (hit4) (10815026 :: downCost.drop 6) 3 52738217 0 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 6) 3 52738217 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 7) 2 42414644 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 7) 1 31300099 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 6) 2 42414644 10323573 = false := by
  change scan (hit4) (11114545 :: downCost.drop 7) 2 42414644 10323573 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 7) 2 42414644 10323573
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 6) 1 31599618 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 5) 2 42414644 10323573 = false := by
  change scan (hit4) (10815026 :: downCost.drop 6) 2 42414644 10323573 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 6) 2 42414644 10323573
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 4) 3 52738217 0 = false := by
  change scan (hit4) (10323573 :: downCost.drop 5) 3 52738217 0 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 5) 3 52738217 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 7) 2 42959980 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 7) 1 31845435 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 6) 2 42959980 9778237 = false := by
  change scan (hit4) (11114545 :: downCost.drop 7) 2 42959980 9778237 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 7) 2 42959980 9778237
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 6) 1 32144954 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 5) 2 42959980 9778237 = false := by
  change scan (hit4) (10815026 :: downCost.drop 6) 2 42959980 9778237 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 6) 2 42959980 9778237
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 5) 1 32636407 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 4) 2 42959980 9778237 = false := by
  change scan (hit4) (10323573 :: downCost.drop 5) 2 42959980 9778237 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 5) 2 42959980 9778237
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 3) 3 52738217 0 = false := by
  change scan (hit4) (9778237 :: downCost.drop 4) 3 52738217 0 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 4) 3 52738217 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 7) 2 43154386 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 7) 1 32039841 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 6) 2 43154386 9583831 = false := by
  change scan (hit4) (11114545 :: downCost.drop 7) 2 43154386 9583831 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 7) 2 43154386 9583831
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 6) 1 32339360 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 5) 2 43154386 9583831 = false := by
  change scan (hit4) (10815026 :: downCost.drop 6) 2 43154386 9583831 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 6) 2 43154386 9583831
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 5) 1 32830813 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 4) 2 43154386 9583831 = false := by
  change scan (hit4) (10323573 :: downCost.drop 5) 2 43154386 9583831 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 5) 2 43154386 9583831
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 4) 1 33376149 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 3) 2 43154386 9583831 = false := by
  change scan (hit4) (9778237 :: downCost.drop 4) 2 43154386 9583831 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 4) 2 43154386 9583831
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 2) 3 52738217 0 = false := by
  change scan (hit4) (9583831 :: downCost.drop 3) 3 52738217 0 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 3) 3 52738217 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 7) 2 44227637 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 7) 1 33113092 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 6) 2 44227637 8510580 = false := by
  change scan (hit4) (11114545 :: downCost.drop 7) 2 44227637 8510580 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 7) 2 44227637 8510580
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 6) 1 33412611 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 5) 2 44227637 8510580 = false := by
  change scan (hit4) (10815026 :: downCost.drop 6) 2 44227637 8510580 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 6) 2 44227637 8510580
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 5) 1 33904064 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 4) 2 44227637 8510580 = false := by
  change scan (hit4) (10323573 :: downCost.drop 5) 2 44227637 8510580 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 5) 2 44227637 8510580
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 4) 1 34449400 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 3) 2 44227637 8510580 = false := by
  change scan (hit4) (9778237 :: downCost.drop 4) 2 44227637 8510580 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 4) 2 44227637 8510580
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 3) 1 34643806 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 2) 2 44227637 8510580 = false := by
  change scan (hit4) (9583831 :: downCost.drop 3) 2 44227637 8510580 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 3) 2 44227637 8510580
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 1) 3 52738217 0 = false := by
  change scan (hit4) (8510580 :: downCost.drop 2) 3 52738217 0 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 2) 3 52738217 0
    (by decide) (by decide) down4Chunk68 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 7) 2 44463573 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 7) 1 33349028 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 6) 2 44463573 8274644 = false := by
  change scan (hit4) (11114545 :: downCost.drop 7) 2 44463573 8274644 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 7) 2 44463573 8274644
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 6) 1 33648547 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 5) 2 44463573 8274644 = false := by
  change scan (hit4) (10815026 :: downCost.drop 6) 2 44463573 8274644 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 6) 2 44463573 8274644
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 5) 1 34140000 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 4) 2 44463573 8274644 = false := by
  change scan (hit4) (10323573 :: downCost.drop 5) 2 44463573 8274644 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 5) 2 44463573 8274644
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 4) 1 34685336 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 3) 2 44463573 8274644 = false := by
  change scan (hit4) (9778237 :: downCost.drop 4) 2 44463573 8274644 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 4) 2 44463573 8274644
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 3) 1 34879742 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 2) 2 44463573 8274644 = false := by
  change scan (hit4) (9583831 :: downCost.drop 3) 2 44463573 8274644 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 3) 2 44463573 8274644
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 2) 1 35952993 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 1) 2 44463573 8274644 = false := by
  change scan (hit4) (8510580 :: downCost.drop 2) 2 44463573 8274644 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 2) 2 44463573 8274644
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 52738217 0 = false := by
  change scan (hit4) (8274644 :: downCost.drop 1) 3 52738217 0 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 1) 3 52738217 0
    (by decide) (by decide) down4Chunk80 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 147901561 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 147901561 72981763 3 4 26369055 20243546 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([8274644,8510580,9583831] : List ℕ).toFinset downCost.toFinset 3 9583831 26369055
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1.H3 := SparseExchangePoints.answer
