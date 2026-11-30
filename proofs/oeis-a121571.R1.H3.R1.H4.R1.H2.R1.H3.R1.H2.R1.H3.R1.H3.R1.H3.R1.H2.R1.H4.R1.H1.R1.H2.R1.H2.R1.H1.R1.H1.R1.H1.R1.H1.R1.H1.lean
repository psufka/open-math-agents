import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 140121294+74792972 := by decide +kernel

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
private def hit5Block0 (q : ℕ) : Bool := (if q < 29688067 then (if q < 29590389 then (if q < 29481912 then (if q < 29439078 then (if q < 29398569 then (q == 29388572) else (if q < 29423381 then (q == 29398569) else (q == 29423381))) else (if q < 29439419 then (q == 29439078) else (if q < 29474376 then (q == 29439419) else (q == 29474376)))) else (if q < 29507046 then (if q < 29482589 then (q == 29481912) else (if q < 29497049 then (q == 29482589) else (q == 29497049))) else (if q < 29521267 then (q == 29507046) else (if q < 29582853 then (q == 29521267) else (q == 29582853))))) else (if q < 29620449 then (if q < 29614399 then (if q < 29602194 then (q == 29590389) else (if q < 29606057 then (q == 29602194) else (q == 29606057))) else (if q < 29618262 then (q == 29614399) else (if q < 29619772 then (q == 29618262) else (q == 29619772)))) else (if q < 29634952 then (if q < 29626304 then (q == 29620449) else (if q < 29633900 then (q == 29626304) else (q == 29633900))) else (if q < 29640590 then (q == 29634952) else (if q < 29668453 then (q == 29640590) else (q == 29668453)))))) else (if q < 29826190 then (if q < 29773871 then (if q < 29725326 then (if q < 29688616 then (q == 29688067) else (if q < 29701842 then (q == 29688616) else (q == 29701842))) else (if q < 29754709 then (q == 29725326) else (if q < 29769889 then (q == 29754709) else (q == 29769889)))) else (if q < 29781407 then (if q < 29780042 then (q == 29773871) else (if q < 29781037 then (q == 29780042) else (q == 29781037))) else (if q < 29782663 then (q == 29781407) else (if q < 29824918 then (q == 29782663) else (q == 29824918))))) else (if q < 29900306 then (if q < 29857813 then (if q < 29836102 then (q == 29826190) else (if q < 29836187 then (q == 29836102) else (q == 29836187))) else (if q < 29863186 then (q == 29857813) else (if q < 29867277 then (q == 29863186) else (q == 29867277)))) else (if q < 29933552 then (if q < 29904169 then (q == 29900306) else (if q < 29928179 then (q == 29904169) else (q == 29928179))) else (if q < 29944869 then (q == 29933552) else (if q < 29948386 then (q == 29944869) else (q == 29948386)))))))
private def hit5Block1 (q : ℕ) : Bool := (if q < 30366780 then (if q < 30170916 then (if q < 30054204 then (if q < 29998533 then (if q < 29960617 then (q == 29957643) else (if q < 29994780 then (q == 29960617) else (q == 29994780))) else (if q < 30036656 then (q == 29998533) else (if q < 30039812 then (q == 30036656) else (q == 30039812)))) else (if q < 30095187 then (if q < 30058984 then (q == 30054204) else (if q < 30064546 then (q == 30058984) else (q == 30064546))) else (if q < 30107010 then (q == 30095187) else (if q < 30139460 then (q == 30107010) else (q == 30139460))))) else (if q < 30254581 then (if q < 30190377 then (if q < 30180380 then (q == 30170916) else (if q < 30189651 then (q == 30180380) else (q == 30189651))) else (if q < 30233047 then (q == 30190377) else (if q < 30244584 then (q == 30233047) else (q == 30244584)))) else (if q < 30274397 then (if q < 30258303 then (q == 30254581) else (if q < 30270534 then (q == 30258303) else (q == 30270534))) else (if q < 30337924 then (q == 30274397) else (if q < 30357951 then (q == 30337924) else (q == 30357951)))))) else (if q < 30523386 then (if q < 30436151 then (if q < 30377649 then (if q < 30367307 then (q == 30366780) else (if q < 30367984 then (q == 30367307) else (q == 30367984))) else (if q < 30381435 then (q == 30377649) else (if q < 30395261 then (q == 30381435) else (q == 30395261)))) else (if q < 30498349 then (if q < 30449377 then (q == 30436151) else (if q < 30492211 then (q == 30449377) else (q == 30492211))) else (if q < 30513922 then (q == 30498349) else (if q < 30519295 then (q == 30513922) else (q == 30519295))))) else (if q < 30610721 then (if q < 30600688 then (if q < 30530198 then (q == 30523386) else (if q < 30583637 then (q == 30530198) else (q == 30583637))) else (if q < 30608055 then (q == 30600688) else (if q < 30609190 then (q == 30608055) else (q == 30609190)))) else (if q < 30650889 then (if q < 30614812 then (q == 30610721) else (if q < 30616726 then (q == 30614812) else (q == 30616726))) else (if q < 30695921 then (q == 30650889) else (if q < 30698366 then (q == 30695921) else (q == 30698366)))))))
private def hit5Block2 (q : ℕ) : Bool := (if q < 30950384 then (if q < 30811452 then (if q < 30784170 then (if q < 30719987 then (if q < 30708152 then (q == 30705178) else (if q < 30710313 then (q == 30708152) else (q == 30710313))) else (if q < 30720655 then (q == 30719987) else (if q < 30742315 then (q == 30720655) else (q == 30742315)))) else (if q < 30793655 then (if q < 30790341 then (q == 30784170) else (if q < 30791706 then (q == 30790341) else (q == 30791706))) else (if q < 30795569 then (q == 30793655) else (if q < 30803652 then (q == 30795569) else (q == 30803652))))) else (if q < 30886995 then (if q < 30845760 then (if q < 30812081 then (q == 30811452) else (if q < 30836489 then (q == 30812081) else (q == 30836489))) else (if q < 30846486 then (q == 30845760) else (if q < 30854545 then (q == 30846486) else (q == 30854545)))) else (if q < 30930506 then (if q < 30926643 then (q == 30886995) else (if q < 30927915 then (q == 30926643) else (q == 30927915))) else (if q < 30937186 then (q == 30930506) else (if q < 30937912 then (q == 30937186) else (q == 30937912)))))) else (if q < 31179495 then (if q < 31085321 then (if q < 31062316 then (if q < 31035120 then (q == 30950384) else (if q < 31050111 then (q == 31035120) else (q == 31050111))) else (if q < 31062993 then (q == 31062316) else (if q < 31079683 then (q == 31062993) else (q == 31079683)))) else (if q < 31135984 then (if q < 31105486 then (q == 31085321) else (if q < 31114315 then (q == 31105486) else (q == 31114315))) else (if q < 31145981 then (q == 31135984) else (if q < 31154458 then (q == 31145981) else (q == 31154458))))) else (if q < 31239746 then (if q < 31213963 then (if q < 31196912 then (q == 31179495) else (if q < 31197253 then (q == 31196912) else (q == 31197253))) else (if q < 31221788 then (q == 31213963) else (if q < 31229324 then (q == 31221788) else (q == 31229324)))) else (if q < 31266830 then (if q < 31245884 then (q == 31239746) else (if q < 31264164 then (q == 31245884) else (q == 31264164))) else (if q < 31270921 then (q == 31266830) else (if q < 31272835 then (q == 31270921) else (q == 31272835)))))))
private def hit5Block3 (q : ℕ) : Bool := (if q < 31594021 then (if q < 31459761 then (if q < 31392786 then (if q < 31356725 then (if q < 31305730 then (q == 31280918) else (if q < 31348223 then (q == 31305730) else (q == 31348223))) else (if q < 31364261 then (q == 31356725) else (if q < 31376096 then (q == 31364261) else (q == 31376096)))) else (if q < 31445901 then (if q < 31398424 then (q == 31392786) else (if q < 31403616 then (q == 31398424) else (q == 31403616))) else (if q < 31446450 then (q == 31445901) else (if q < 31449764 then (q == 31446450) else (q == 31449764))))) else (if q < 31537876 then (if q < 31502121 then (if q < 31468190 then (q == 31459761) else (if q < 31496748 then (q == 31468190) else (q == 31496748))) else (if q < 31506901 then (q == 31502121) else (if q < 31531705 then (q == 31506901) else (q == 31531705)))) else (if q < 31582752 then (if q < 31539241 then (q == 31537876) else (if q < 31543104 then (q == 31539241) else (q == 31543104))) else (if q < 31584024 then (q == 31582752) else (if q < 31593295 then (q == 31584024) else (q == 31593295)))))) else (if q < 31797646 then (if q < 31702498 then (if q < 31691229 then (if q < 31663386 then (q == 31594021) else (if q < 31675591 then (q == 31663386) else (q == 31675591))) else (if q < 31692501 then (q == 31691229) else (if q < 31697919 then (q == 31692501) else (q == 31697919)))) else (if q < 31735792 then (if q < 31706220 then (q == 31702498) else (if q < 31718451 then (q == 31706220) else (q == 31718451))) else (if q < 31745945 then (q == 31735792) else (if q < 31782655 then (q == 31745945) else (q == 31782655))))) else (if q < 31839992 then (if q < 31812038 then (if q < 31809851 then (q == 31797646) else (if q < 31810528 then (q == 31809851) else (q == 31810528))) else (if q < 31815901 then (q == 31812038) else (if q < 31827218 then (q == 31815901) else (q == 31827218)))) else (if q < 31883519 then (if q < 31853021 then (q == 31839992) else (if q < 31880882 then (q == 31853021) else (q == 31880882))) else (if q < 31893516 then (q == 31883519) else (if q < 31897294 then (q == 31893516) else (q == 31897294)))))))
private def hit5Block4 (q : ℕ) : Bool := (if q < 32438764 then (if q < 32152857 then (if q < 32020370 then (if q < 31961839 then (if q < 31927030 then (q == 31901993) else (if q < 31961498 then (q == 31927030) else (q == 31961498))) else (if q < 31990881 then (q == 31961839) else (if q < 32005715 then (q == 31990881) else (q == 32005715)))) else (if q < 32062729 then (if q < 32053265 then (q == 32020370) else (if q < 32059725 then (q == 32053265) else (q == 32059725))) else (if q < 32095758 then (q == 32062729) else (if q < 32140652 then (q == 32095758) else (q == 32140652))))) else (if q < 32249656 then (if q < 32193985 then (if q < 32153095 then (q == 32152857) else (if q < 32158230 then (q == 32153095) else (q == 32158230))) else (if q < 32239623 then (q == 32193985) else (if q < 32240300 then (q == 32239623) else (q == 32240300)))) else (if q < 32319495 then (if q < 32259998 then (q == 32249656) else (if q < 32302462 then (q == 32259998) else (q == 32302462))) else (if q < 32331726 then (q == 32319495) else (if q < 32374560 then (q == 32331726) else (q == 32374560)))))) else (if q < 32576624 then (if q < 32493480 then (if q < 32468147 then (if q < 32453755 then (q == 32438764) else (if q < 32465986 then (q == 32453755) else (q == 32465986))) else (if q < 32483037 then (q == 32468147) else (if q < 32483327 then (q == 32483037) else (q == 32483327)))) else (if q < 32549540 then (if q < 32496101 then (q == 32493480) else (if q < 32533238 then (q == 32496101) else (q == 32533238))) else (if q < 32553403 then (q == 32549540) else (if q < 32562232 then (q == 32553403) else (q == 32562232))))) else (if q < 32693801 then (if q < 32644829 then (if q < 32580715 then (q == 32576624) else (if q < 32587527 then (q == 32580715) else (q == 32587527))) else (if q < 32666519 then (q == 32644829) else (if q < 32674055 then (q == 32666519) else (q == 32674055)))) else (if q < 32718838 then (if q < 32708218 then (q == 32693801) else (if q < 32709374 then (q == 32708218) else (q == 32709374))) else (if q < 32728835 then (q == 32718838) else (if q < 32753250 then (q == 32728835) else (q == 32753250)))))))
private def hit5Block5 (q : ℕ) : Bool := (if q < 33322628 then (if q < 33139146 then (if q < 32944665 then (if q < 32903815 then (if q < 32852898 then (q == 32808992) else (if q < 32893818 then (q == 32852898) else (q == 32893818))) else (if q < 32905765 then (q == 32903815) else (if q < 32916107 then (q == 32905765) else (q == 32916107)))) else (if q < 32987835 then (if q < 32979622 then (q == 32944665) else (if q < 32987158 then (q == 32979622) else (q == 32987158))) else (if q < 33030669 then (q == 32987835) else (if q < 33122095 then (q == 33030669) else (q == 33122095))))) else (if q < 33258445 then (if q < 33236824 then (if q < 33145836 then (q == 33139146) else (if q < 33230572 then (q == 33145836) else (q == 33230572))) else (if q < 33243636 then (q == 33236824) else (if q < 33254582 then (q == 33243636) else (q == 33254582)))) else (if q < 33280773 then (if q < 33259955 then (q == 33258445) else (if q < 33275135 then (q == 33259955) else (q == 33275135))) else (if q < 33297075 then (q == 33280773) else (if q < 33300938 then (q == 33297075) else (q == 33300938)))))) else (if q < 33455753 then (if q < 33341433 then (if q < 33328799 then (if q < 33324159 then (q == 33322628) else (if q < 33328250 then (q == 33324159) else (q == 33328250))) else (if q < 33330164 then (q == 33328799) else (if q < 33331436 then (q == 33330164) else (q == 33331436)))) else (if q < 33414054 then (if q < 33349910 then (q == 33341433) else (if q < 33374947 then (q == 33349910) else (q == 33374947))) else (if q < 33421590 then (q == 33414054) else (if q < 33433425 then (q == 33421590) else (q == 33433425))))) else (if q < 33600433 then (if q < 33476370 then (if q < 33465101 then (q == 33455753) else (if q < 33466373 then (q == 33465101) else (q == 33466373))) else (if q < 33503779 then (q == 33476370) else (if q < 33588569 then (q == 33503779) else (q == 33588569)))) else (if q < 33643944 then (if q < 33600774 then (q == 33600433) else (if q < 33641353 then (q == 33600774) else (q == 33641353))) else (if q < 33651350 then (q == 33643944) else (if q < 33692200 then (q == 33651350) else (q == 33692200)))))))
private def hit5Block6 (q : ℕ) : Bool := (if q < 34348309 then (if q < 34007490 then (if q < 33910691 then (if q < 33778204 then (if q < 33735370 then (q == 33734693) else (if q < 33763549 then (q == 33735370) else (q == 33763549))) else (if q < 33873230 then (q == 33778204) else (if q < 33886681 then (q == 33873230) else (q == 33886681)))) else (if q < 33941397 then (if q < 33916064 then (q == 33910691) else (if q < 33931244 then (q == 33916064) else (q == 33931244))) else (if q < 33978107 then (q == 33941397) else (if q < 33984359 then (q == 33978107) else (q == 33984359))))) else (if q < 34121972 then (if q < 34070163 then (if q < 34019168 then (q == 34007490) else (if q < 34035444 then (q == 34019168) else (q == 34035444))) else (if q < 34076334 then (q == 34070163) else (if q < 34077699 then (q == 34076334) else (q == 34077699)))) else (if q < 34251314 then (if q < 34201167 then (q == 34121972) else (if q < 34215559 then (q == 34201167) else (q == 34215559))) else (if q < 34256909 then (q == 34251314) else (if q < 34336104 then (q == 34256909) else (q == 34336104)))))) else (if q < 34744992 then (if q < 34590567 then (if q < 34435752 then (if q < 34350496 then (q == 34348309) else (if q < 34431889 then (q == 34350496) else (q == 34431889))) else (if q < 34511084 then (q == 34435752) else (if q < 34529339 then (q == 34511084) else (q == 34529339)))) else (if q < 34663599 then (if q < 34610732 then (q == 34590567) else (if q < 34634216 then (q == 34610732) else (q == 34634216))) else (if q < 34691553 then (q == 34663599) else (if q < 34702499 then (q == 34691553) else (q == 34702499))))) else (if q < 34861971 then (if q < 34776167 then (if q < 34766703 then (q == 34744992) else (if q < 34772076 then (q == 34766703) else (q == 34772076))) else (if q < 34778081 then (q == 34776167) else (if q < 34786164 then (q == 34778081) else (q == 34786164)))) else (if q < 34913018 then (if q < 34869507 then (q == 34861971) else (if q < 34903670 then (q == 34869507) else (q == 34903670))) else (if q < 34963094 then (q == 34913018) else (if q < 34973436 then (q == 34963094) else (q == 34973436)))))))
private def hit5Block7 (q : ℕ) : Bool := (if q < 35660553 then (if q < 35386128 then (if q < 35196475 then (if q < 35099267 then (if q < 35087998 then (q == 35004444) else (if q < 35089270 then (q == 35087998) else (q == 35089270))) else (if q < 35179424 then (q == 35099267) else (if q < 35183287 then (q == 35179424) else (q == 35183287)))) else (if q < 35338102 then (if q < 35246676 then (q == 35196475) else (if q < 35315774 then (q == 35246676) else (q == 35315774))) else (if q < 35358267 then (q == 35338102) else (if q < 35358608 then (q == 35358267) else (q == 35358608))))) else (if q < 35523702 then (if q < 35442273 then (if q < 35407239 then (q == 35386128) else (if q < 35432276 then (q == 35407239) else (q == 35432276))) else (if q < 35450034 then (q == 35442273) else (if q < 35518080 then (q == 35450034) else (q == 35518080)))) else (if q < 35617042 then (if q < 35525616 then (q == 35523702) else (if q < 35533699 then (q == 35525616) else (q == 35533699))) else (if q < 35645898 then (q == 35617042) else (if q < 35658103 then (q == 35645898) else (q == 35658103)))))) else (if q < 36042237 then (if q < 35944010 then (if q < 35798413 then (if q < 35699231 then (q == 35660553) else (if q < 35793040 then (q == 35699231) else (q == 35793040))) else (if q < 35835533 then (q == 35798413) else (if q < 35879806 then (q == 35835533) else (q == 35879806)))) else (if q < 35973393 then (if q < 35959001 then (q == 35944010) else (if q < 35971883 then (q == 35959001) else (q == 35971883))) else (if q < 35988573 then (q == 35973393) else (if q < 35994211 then (q == 35988573) else (q == 35994211))))) else (if q < 36273151 then (if q < 36179811 then (if q < 36106143 then (q == 36042237) else (if q < 36133663 then (q == 36106143) else (q == 36133663))) else (if q < 36189808 then (q == 36179811) else (if q < 36214620 then (q == 36189808) else (q == 36214620)))) else (if q < 36393433 then (if q < 36302007 then (q == 36273151) else (if q < 36314238 then (q == 36302007) else (q == 36314238))) else (if q < 36405638 then (q == 36393433) else (if q < 36411011 then (q == 36405638) else (q == 36411011)))))))
private def hit5Block8 (q : ℕ) : Bool := (if q < 37575409 then (if q < 36981616 then (if q < 36748882 then (if q < 36627341 then (if q < 36535915 then (q == 36493081) else (if q < 36545948 then (q == 36535915) else (q == 36545948))) else (if q < 36691545 then (q == 36627341) else (if q < 36720928 then (q == 36691545) else (q == 36720928)))) else (if q < 36835410 then (if q < 36786019 then (q == 36748882) else (if q < 36789772 then (q == 36786019) else (q == 36789772))) else (if q < 36970347 then (q == 36835410) else (if q < 36971619 then (q == 36970347) else (q == 36971619))))) else (if q < 37283450 then (if q < 37149190 then (if q < 37049542 then (q == 36981616) else (if q < 37061773 then (q == 37049542) else (q == 37061773))) else (if q < 37240616 then (q == 37149190) else (if q < 37240957 then (q == 37240616) else (q == 37240957)))) else (if q < 37415937 then (if q < 37374876 then (q == 37283450) else (if q < 37391927 then (q == 37374876) else (q == 37391927))) else (if q < 37442128 then (q == 37415937) else (if q < 37489605 then (q == 37442128) else (q == 37489605)))))) else (if q < 38030985 then (if q < 37717882 then (if q < 37626456 then (if q < 37581580 then (q == 37575409) else (if q < 37582945 then (q == 37581580) else (q == 37582945))) else (if q < 37627728 then (q == 37626456) else (if q < 37637725 then (q == 37627728) else (q == 37637725)))) else (if q < 37855742 then (if q < 37841350 then (q == 37717882) else (if q < 37853555 then (q == 37841350) else (q == 37853555))) else (if q < 37896725 then (q == 37855742) else (if q < 37988492 then (q == 37896725) else (q == 37988492))))) else (if q < 38373991 then (if q < 38168845 then (if q < 38139462 then (q == 38030985) else (if q < 38163472 then (q == 38139462) else (q == 38163472))) else (if q < 38237689 then (q == 38168845) else (if q < 38330480 then (q == 38237689) else (q == 38330480)))) else (if q < 38509690 then (if q < 38418264 then (q == 38373991) else (if q < 38497459 then (q == 38418264) else (q == 38497459))) else (if q < 38511851 then (q == 38509690) else (if q < 38593244 then (q == 38511851) else (q == 38593244)))))))
private def hit5Block9 (q : ℕ) : Bool := (if q < 40554788 then (if q < 39695054 then (if q < 39298286 then (if q < 39165799 then (if q < 39030862 then (q == 38603277) else (q == 39030862)) else (if q < 39259386 then (q == 39165799) else (q == 39259386))) else (if q < 39499457 then (if q < 39340779 then (q == 39298286) else (q == 39340779)) else (if q < 39611389 then (q == 39499457) else (if q < 39685057 then (q == 39611389) else (q == 39685057))))) else (if q < 40045821 then (if q < 39821908 then (if q < 39778397 then (q == 39695054) else (q == 39778397)) else (if q < 39913334 then (q == 39821908) else (if q < 39954395 then (q == 39913334) else (q == 39954395)))) else (if q < 40088314 then (if q < 40051194 then (q == 40045821) else (q == 40051194)) else (if q < 40295018 then (q == 40088314) else (if q < 40475593 then (q == 40295018) else (q == 40475593)))))) else (if q < 42149847 then (if q < 41223128 then (if q < 40707303 then (if q < 40701930 then (q == 40554788) else (q == 40701930)) else (if q < 40788696 then (q == 40707303) else (if q < 41131702 then (q == 40788696) else (q == 41131702)))) else (if q < 41536231 then (if q < 41493738 then (q == 41223128) else (q == 41493738)) else (if q < 41879237 then (q == 41536231) else (if q < 41970663 then (q == 41879237) else (q == 41970663))))) else (if q < 43418580 then (if q < 42671045 then (if q < 42626772 then (q == 42149847) else (q == 42626772)) else (if q < 42764632 then (q == 42671045) else (if q < 43327154 then (q == 42764632) else (q == 43327154)))) else (if q < 44207176 then (if q < 44074689 then (q == 43418580) else (q == 44074689)) else (if q < 45384483 then (q == 44207176) else (if q < 46132018 then (q == 45384483) else (q == 46132018)))))))
private def hit5 (q : ℕ) : Bool := (if q < 32808992 then (if q < 30705178 then (if q < 29957643 then hit5Block0 q else hit5Block1 q) else (if q < 31280918 then hit5Block2 q else (if q < 31901993 then hit5Block3 q else hit5Block4 q))) else (if q < 35004444 then (if q < 33734693 then hit5Block5 q else hit5Block6 q) else (if q < 36493081 then hit5Block7 q else (if q < 38603277 then hit5Block8 q else hit5Block9 q))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 140121294 29373438 hit5) (upCost.drop 0) 5 45419534 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan hit5 (downCost.drop 6) 4 46132018 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan hit5 (downCost.drop 7) 3 36548187 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan hit5 (downCost.drop 7) 2 26769950 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan hit5 (downCost.drop 6) 3 36548187 9583831 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 3 36548187 9583831 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 3 36548187 9583831
    (by decide) (by decide) down5Chunk1 down5Chunk2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan hit5 (downCost.drop 5) 4 46132018 0 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 4 46132018 0 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 4 46132018 0
    (by decide) (by decide) down5Chunk0 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan hit5 (downCost.drop 8) 3 37621438 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan hit5 (downCost.drop 8) 2 27297865 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan hit5 (downCost.drop 7) 3 37621438 8510580 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 3 37621438 8510580 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 3 37621438 8510580
    (by decide) (by decide) down5Chunk5 down5Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan hit5 (downCost.drop 7) 2 27843201 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan hit5 (downCost.drop 6) 3 37621438 8510580 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 3 37621438 8510580 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 3 37621438 8510580
    (by decide) (by decide) down5Chunk7 down5Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan hit5 (downCost.drop 7) 2 28037607 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan hit5 (downCost.drop 7) 1 18259370 27872648 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan hit5 (downCost.drop 6) 2 28037607 18094411 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 28037607 18094411 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 28037607 18094411
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan hit5 (downCost.drop 5) 3 37621438 8510580 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 3 37621438 8510580 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 3 37621438 8510580
    (by decide) (by decide) down5Chunk9 down5Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan hit5 (downCost.drop 4) 4 46132018 0 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 4 46132018 0 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 4 46132018 0
    (by decide) (by decide) down5Chunk4 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan hit5 (downCost.drop 8) 3 37857374 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan hit5 (downCost.drop 8) 2 27533801 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan hit5 (downCost.drop 7) 3 37857374 8274644 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 3 37857374 8274644 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 3 37857374 8274644
    (by decide) (by decide) down5Chunk15 down5Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan hit5 (downCost.drop 8) 2 28079137 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan hit5 (downCost.drop 8) 1 17755564 28376454 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan hit5 (downCost.drop 7) 2 28079137 18052881 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 28079137 18052881 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 28079137 18052881
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan hit5 (downCost.drop 6) 3 37857374 8274644 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 3 37857374 8274644 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 3 37857374 8274644
    (by decide) (by decide) down5Chunk17 down5Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan hit5 (downCost.drop 10) 2 28273543 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan hit5 (downCost.drop 10) 1 17158998 28973020 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan hit5 (downCost.drop 9) 2 28273543 17858475 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 28273543 17858475 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 28273543 17858475
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan hit5 (downCost.drop 9) 1 17458517 28673501 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan hit5 (downCost.drop 8) 2 28273543 17858475 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 28273543 17858475 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 28273543 17858475
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan hit5 (downCost.drop 8) 1 17949970 28182048 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan hit5 (downCost.drop 7) 2 28273543 17858475 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 28273543 17858475 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 28273543 17858475
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan hit5 (downCost.drop 7) 1 18495306 27636712 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan hit5 (downCost.drop 6) 2 28273543 17858475 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 28273543 17858475 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 28273543 17858475
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan hit5 (downCost.drop 5) 3 37857374 8274644 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 3 37857374 8274644 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 3 37857374 8274644
    (by decide) (by decide) down5Chunk21 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan hit5 (downCost.drop 10) 2 29346794 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan hit5 (downCost.drop 10) 1 18232249 27899769 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan hit5 (downCost.drop 9) 2 29346794 16785224 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 29346794 16785224 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 29346794 16785224
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan hit5 (downCost.drop 9) 1 18531768 27600250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan hit5 (downCost.drop 8) 2 29346794 16785224 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 29346794 16785224 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 29346794 16785224
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan hit5 (downCost.drop 8) 1 19023221 27108797 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan hit5 (downCost.drop 7) 2 29346794 16785224 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 29346794 16785224 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 29346794 16785224
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan hit5 (downCost.drop 7) 1 19568557 26563461 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan hit5 (downCost.drop 6) 2 29346794 16785224 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 29346794 16785224 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 29346794 16785224
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan hit5 (downCost.drop 6) 1 19762963 26369055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan hit5 (downCost.drop 5) 2 29346794 16785224 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 29346794 16785224 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 29346794 16785224
    (by decide) (by decide) down5Chunk40 down5Chunk41

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan hit5 (downCost.drop 4) 3 37857374 8274644 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 3 37857374 8274644 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 3 37857374 8274644
    (by decide) (by decide) down5Chunk31 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan hit5 (downCost.drop 3) 4 46132018 0 = false := by
  change scan hit5 (8274644 :: downCost.drop 4) 4 46132018 0 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 4) 4 46132018 0
    (by decide) (by decide) down5Chunk14 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan hit5 (downCost.drop 9) 3 38351751 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan hit5 (downCost.drop 9) 2 27536725 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan hit5 (downCost.drop 8) 3 38351751 7780267 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 3 38351751 7780267 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 3 38351751 7780267
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan hit5 (downCost.drop 8) 2 28028178 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan hit5 (downCost.drop 7) 3 38351751 7780267 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 3 38351751 7780267 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 3 38351751 7780267
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan hit5 (downCost.drop 10) 2 28573514 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan hit5 (downCost.drop 10) 1 17458969 28673049 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan hit5 (downCost.drop 9) 2 28573514 17558504 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 28573514 17558504 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 28573514 17558504
    (by decide) (by decide) down5Chunk50 down5Chunk51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan hit5 (downCost.drop 9) 1 17758488 28373530 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan hit5 (downCost.drop 8) 2 28573514 17558504 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 28573514 17558504 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 28573514 17558504
    (by decide) (by decide) down5Chunk52 down5Chunk53

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan hit5 (downCost.drop 8) 1 18249941 27882077 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan hit5 (downCost.drop 7) 2 28573514 17558504 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 28573514 17558504 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 28573514 17558504
    (by decide) (by decide) down5Chunk54 down5Chunk55

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan hit5 (downCost.drop 6) 3 38351751 7780267 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 3 38351751 7780267 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 3 38351751 7780267
    (by decide) (by decide) down5Chunk49 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan hit5 (downCost.drop 10) 2 28767920 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan hit5 (downCost.drop 10) 1 17653375 28478643 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan hit5 (downCost.drop 9) 2 28767920 17364098 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 28767920 17364098 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 28767920 17364098
    (by decide) (by decide) down5Chunk58 down5Chunk59

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan hit5 (downCost.drop 9) 1 17952894 28179124 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan hit5 (downCost.drop 8) 2 28767920 17364098 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 28767920 17364098 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 28767920 17364098
    (by decide) (by decide) down5Chunk60 down5Chunk61

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan hit5 (downCost.drop 8) 1 18444347 27687671 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan hit5 (downCost.drop 7) 2 28767920 17364098 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 28767920 17364098 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 28767920 17364098
    (by decide) (by decide) down5Chunk62 down5Chunk63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan hit5 (downCost.drop 7) 1 18989683 27142335 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan hit5 (downCost.drop 6) 2 28767920 17364098 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 28767920 17364098 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 28767920 17364098
    (by decide) (by decide) down5Chunk64 down5Chunk65

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan hit5 (downCost.drop 5) 3 38351751 7780267 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 3 38351751 7780267 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 3 38351751 7780267
    (by decide) (by decide) down5Chunk57 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan hit5 (downCost.drop 10) 2 29841171 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan hit5 (downCost.drop 10) 1 18726626 27405392 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan hit5 (downCost.drop 9) 2 29841171 16290847 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 29841171 16290847 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 29841171 16290847
    (by decide) (by decide) down5Chunk68 down5Chunk69

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan hit5 (downCost.drop 9) 1 19026145 27105873 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan hit5 (downCost.drop 8) 2 29841171 16290847 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 29841171 16290847 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 29841171 16290847
    (by decide) (by decide) down5Chunk70 down5Chunk71

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan hit5 (downCost.drop 8) 1 19517598 26614420 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan hit5 (downCost.drop 7) 2 29841171 16290847 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 29841171 16290847 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 29841171 16290847
    (by decide) (by decide) down5Chunk72 down5Chunk73

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan hit5 (downCost.drop 7) 1 20062934 26069084 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan hit5 (downCost.drop 6) 2 29841171 16290847 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 29841171 16290847 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 29841171 16290847
    (by decide) (by decide) down5Chunk74 down5Chunk75

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan hit5 (downCost.drop 6) 1 20257340 25874678 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan hit5 (downCost.drop 5) 2 29841171 16290847 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 29841171 16290847 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 29841171 16290847
    (by decide) (by decide) down5Chunk76 down5Chunk77

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan hit5 (downCost.drop 4) 3 38351751 7780267 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 3 38351751 7780267 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 3 38351751 7780267
    (by decide) (by decide) down5Chunk67 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan hit5 (downCost.drop 10) 2 30077107 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan hit5 (downCost.drop 10) 1 18962562 27169456 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan hit5 (downCost.drop 9) 2 30077107 16054911 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 30077107 16054911 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 30077107 16054911
    (by decide) (by decide) down5Chunk80 down5Chunk81

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan hit5 (downCost.drop 9) 1 19262081 26869937 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan hit5 (downCost.drop 8) 2 30077107 16054911 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 30077107 16054911 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 30077107 16054911
    (by decide) (by decide) down5Chunk82 down5Chunk83

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan hit5 (downCost.drop 8) 1 19753534 26378484 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan hit5 (downCost.drop 7) 2 30077107 16054911 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 30077107 16054911 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 30077107 16054911
    (by decide) (by decide) down5Chunk84 down5Chunk85

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan hit5 (downCost.drop 7) 1 20298870 25833148 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan hit5 (downCost.drop 6) 2 30077107 16054911 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 30077107 16054911 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 30077107 16054911
    (by decide) (by decide) down5Chunk86 down5Chunk87

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan hit5 (downCost.drop 6) 1 20493276 25638742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan hit5 (downCost.drop 5) 2 30077107 16054911 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 30077107 16054911 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 30077107 16054911
    (by decide) (by decide) down5Chunk88 down5Chunk89

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan hit5 (downCost.drop 5) 1 21566527 24565491 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan hit5 (downCost.drop 4) 2 30077107 16054911 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 2 30077107 16054911 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 2 30077107 16054911
    (by decide) (by decide) down5Chunk90 down5Chunk91

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan hit5 (downCost.drop 3) 3 38351751 7780267 = false := by
  change scan hit5 (8274644 :: downCost.drop 4) 3 38351751 7780267 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 4) 3 38351751 7780267
    (by decide) (by decide) down5Chunk79 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan hit5 (downCost.drop 2) 4 46132018 0 = false := by
  change scan hit5 (7780267 :: downCost.drop 3) 4 46132018 0 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 3) 4 46132018 0
    (by decide) (by decide) down5Chunk44 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan hit5 (downCost.drop 10) 3 38610504 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan hit5 (downCost.drop 10) 2 27495959 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan hit5 (downCost.drop 9) 3 38610504 7521514 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 3 38610504 7521514 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 3 38610504 7521514
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan hit5 (downCost.drop 9) 2 27795478 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan hit5 (downCost.drop 8) 3 38610504 7521514 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 3 38610504 7521514 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 3 38610504 7521514
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan hit5 (downCost.drop 10) 2 28286931 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan hit5 (downCost.drop 10) 1 17172386 28959632 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan hit5 (downCost.drop 9) 2 28286931 17845087 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 28286931 17845087 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 28286931 17845087
    (by decide) (by decide) down5Chunk100 down5Chunk101

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan hit5 (downCost.drop 9) 1 17471905 28660113 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan hit5 (downCost.drop 8) 2 28286931 17845087 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 28286931 17845087 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 28286931 17845087
    (by decide) (by decide) down5Chunk102 down5Chunk103

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan hit5 (downCost.drop 7) 3 38610504 7521514 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 3 38610504 7521514 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 3 38610504 7521514
    (by decide) (by decide) down5Chunk99 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan hit5 (downCost.drop 10) 2 28832267 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan hit5 (downCost.drop 10) 1 17717722 28414296 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan hit5 (downCost.drop 9) 2 28832267 17299751 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 28832267 17299751 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 28832267 17299751
    (by decide) (by decide) down5Chunk106 down5Chunk107

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan hit5 (downCost.drop 9) 1 18017241 28114777 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan hit5 (downCost.drop 8) 2 28832267 17299751 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 28832267 17299751 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 28832267 17299751
    (by decide) (by decide) down5Chunk108 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan hit5 (downCost.drop 8) 1 18508694 27623324 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan hit5 (downCost.drop 7) 2 28832267 17299751 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 28832267 17299751 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 28832267 17299751
    (by decide) (by decide) down5Chunk110 down5Chunk111

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan hit5 (downCost.drop 6) 3 38610504 7521514 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 3 38610504 7521514 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 3 38610504 7521514
    (by decide) (by decide) down5Chunk105 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan hit5 (downCost.drop 10) 2 29026673 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan hit5 (downCost.drop 10) 1 17912128 28219890 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan hit5 (downCost.drop 9) 2 29026673 17105345 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 29026673 17105345 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 29026673 17105345
    (by decide) (by decide) down5Chunk114 down5Chunk115

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan hit5 (downCost.drop 9) 1 18211647 27920371 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan hit5 (downCost.drop 8) 2 29026673 17105345 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 29026673 17105345 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 29026673 17105345
    (by decide) (by decide) down5Chunk116 down5Chunk117

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan hit5 (downCost.drop 8) 1 18703100 27428918 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan hit5 (downCost.drop 7) 2 29026673 17105345 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 29026673 17105345 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 29026673 17105345
    (by decide) (by decide) down5Chunk118 down5Chunk119

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan hit5 (downCost.drop 7) 1 19248436 26883582 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan hit5 (downCost.drop 6) 2 29026673 17105345 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 29026673 17105345 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 29026673 17105345
    (by decide) (by decide) down5Chunk120 down5Chunk121

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan hit5 (downCost.drop 5) 3 38610504 7521514 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 3 38610504 7521514 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 3 38610504 7521514
    (by decide) (by decide) down5Chunk113 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan hit5 (downCost.drop 10) 2 30099924 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan hit5 (downCost.drop 10) 1 18985379 27146639 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan hit5 (downCost.drop 9) 2 30099924 16032094 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 30099924 16032094 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 30099924 16032094
    (by decide) (by decide) down5Chunk124 down5Chunk125

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan hit5 (downCost.drop 9) 1 19284898 26847120 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan hit5 (downCost.drop 8) 2 30099924 16032094 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 30099924 16032094 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 30099924 16032094
    (by decide) (by decide) down5Chunk126 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan hit5 (downCost.drop 8) 1 19776351 26355667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan hit5 (downCost.drop 7) 2 30099924 16032094 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 30099924 16032094 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 30099924 16032094
    (by decide) (by decide) down5Chunk128 down5Chunk129

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan hit5 (downCost.drop 7) 1 20321687 25810331 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan hit5 (downCost.drop 6) 2 30099924 16032094 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 30099924 16032094 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 30099924 16032094
    (by decide) (by decide) down5Chunk130 down5Chunk131

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan hit5 (downCost.drop 6) 1 20516093 25615925 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan hit5 (downCost.drop 5) 2 30099924 16032094 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 30099924 16032094 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 30099924 16032094
    (by decide) (by decide) down5Chunk132 down5Chunk133

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan hit5 (downCost.drop 4) 3 38610504 7521514 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 3 38610504 7521514 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 3 38610504 7521514
    (by decide) (by decide) down5Chunk123 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan hit5 (downCost.drop 10) 2 30335860 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan hit5 (downCost.drop 10) 1 19221315 26910703 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan hit5 (downCost.drop 9) 2 30335860 15796158 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 30335860 15796158 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 30335860 15796158
    (by decide) (by decide) down5Chunk136 down5Chunk137

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan hit5 (downCost.drop 9) 1 19520834 26611184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan hit5 (downCost.drop 8) 2 30335860 15796158 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 30335860 15796158 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 30335860 15796158
    (by decide) (by decide) down5Chunk138 down5Chunk139

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan hit5 (downCost.drop 8) 1 20012287 26119731 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan hit5 (downCost.drop 7) 2 30335860 15796158 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 30335860 15796158 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 30335860 15796158
    (by decide) (by decide) down5Chunk140 down5Chunk141

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan hit5 (downCost.drop 7) 1 20557623 25574395 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan hit5 (downCost.drop 6) 2 30335860 15796158 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 30335860 15796158 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 30335860 15796158
    (by decide) (by decide) down5Chunk142 down5Chunk143

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan hit5 (downCost.drop 6) 1 20752029 25379989 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan hit5 (downCost.drop 5) 2 30335860 15796158 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 30335860 15796158 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 30335860 15796158
    (by decide) (by decide) down5Chunk144 down5Chunk145

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan hit5 (downCost.drop 5) 1 21825280 24306738 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan hit5 (downCost.drop 4) 2 30335860 15796158 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 2 30335860 15796158 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 2 30335860 15796158
    (by decide) (by decide) down5Chunk146 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan hit5 (downCost.drop 3) 3 38610504 7521514 = false := by
  change scan hit5 (8274644 :: downCost.drop 4) 3 38610504 7521514 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 4) 3 38610504 7521514
    (by decide) (by decide) down5Chunk135 down5Chunk148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan hit5 (downCost.drop 10) 2 30830237 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan hit5 (downCost.drop 10) 1 19715692 26416326 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan hit5 (downCost.drop 9) 2 30830237 15301781 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 30830237 15301781 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 30830237 15301781
    (by decide) (by decide) down5Chunk150 down5Chunk151

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan hit5 (downCost.drop 9) 1 20015211 26116807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan hit5 (downCost.drop 8) 2 30830237 15301781 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 30830237 15301781 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 30830237 15301781
    (by decide) (by decide) down5Chunk152 down5Chunk153

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan hit5 (downCost.drop 8) 1 20506664 25625354 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan hit5 (downCost.drop 7) 2 30830237 15301781 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 30830237 15301781 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 30830237 15301781
    (by decide) (by decide) down5Chunk154 down5Chunk155

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan hit5 (downCost.drop 7) 1 21052000 25080018 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan hit5 (downCost.drop 6) 2 30830237 15301781 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 30830237 15301781 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 30830237 15301781
    (by decide) (by decide) down5Chunk156 down5Chunk157

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan hit5 (downCost.drop 6) 1 21246406 24885612 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan hit5 (downCost.drop 5) 2 30830237 15301781 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 30830237 15301781 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 30830237 15301781
    (by decide) (by decide) down5Chunk158 down5Chunk159

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan hit5 (downCost.drop 5) 1 22319657 23812361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan hit5 (downCost.drop 4) 2 30830237 15301781 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 2 30830237 15301781 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 2 30830237 15301781
    (by decide) (by decide) down5Chunk160 down5Chunk161

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan hit5 (downCost.drop 4) 1 22555593 23576425 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan hit5 (downCost.drop 3) 2 30830237 15301781 = false := by
  change scan hit5 (8274644 :: downCost.drop 4) 2 30830237 15301781 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 4) 2 30830237 15301781
    (by decide) (by decide) down5Chunk162 down5Chunk163

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan hit5 (downCost.drop 2) 3 38610504 7521514 = false := by
  change scan hit5 (7780267 :: downCost.drop 3) 3 38610504 7521514 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 3) 3 38610504 7521514
    (by decide) (by decide) down5Chunk149 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan hit5 (downCost.drop 1) 4 46132018 0 = false := by
  change scan hit5 (7521514 :: downCost.drop 2) 4 46132018 0 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 2) 4 46132018 0
    (by decide) (by decide) down5Chunk94 down5Chunk165

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan hit5 (downCost.drop 13) 3 40335005 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan hit5 (downCost.drop 13) 2 28332846 17799172 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan hit5 (downCost.drop 12) 3 40335005 5797013 = false := by
  change scan hit5 (12002159 :: downCost.drop 13) 3 40335005 5797013 = false
  exact scan_reassemble hit5 12002159 (downCost.drop 13) 3 40335005 5797013
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan hit5 (downCost.drop 12) 2 28445351 17686667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan hit5 (downCost.drop 11) 3 40335005 5797013 = false := by
  change scan hit5 (11889654 :: downCost.drop 12) 3 40335005 5797013 = false
  exact scan_reassemble hit5 11889654 (downCost.drop 12) 3 40335005 5797013
    (by decide) (by decide) down5Chunk169 down5Chunk170

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan hit5 (downCost.drop 11) 2 28810716 17321302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan hit5 (downCost.drop 10) 3 40335005 5797013 = false := by
  change scan hit5 (11524289 :: downCost.drop 11) 3 40335005 5797013 = false
  exact scan_reassemble hit5 11524289 (downCost.drop 11) 3 40335005 5797013
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan hit5 (downCost.drop 10) 2 29220460 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan hit5 (downCost.drop 9) 3 40335005 5797013 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 3 40335005 5797013 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 3 40335005 5797013
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan hit5 (downCost.drop 10) 2 29519979 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan hit5 (downCost.drop 10) 1 18405434 27726584 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan hit5 (downCost.drop 9) 2 29519979 16612039 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 29519979 16612039 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 29519979 16612039
    (by decide) (by decide) down5Chunk176 down5Chunk177

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan hit5 (downCost.drop 8) 3 40335005 5797013 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 3 40335005 5797013 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 3 40335005 5797013
    (by decide) (by decide) down5Chunk175 down5Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan hit5 (downCost.drop 10) 2 30011432 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan hit5 (downCost.drop 10) 1 18896887 27235131 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan hit5 (downCost.drop 9) 2 30011432 16120586 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 30011432 16120586 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 30011432 16120586
    (by decide) (by decide) down5Chunk180 down5Chunk181

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan hit5 (downCost.drop 9) 1 19196406 26935612 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan hit5 (downCost.drop 8) 2 30011432 16120586 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 30011432 16120586 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 30011432 16120586
    (by decide) (by decide) down5Chunk182 down5Chunk183

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan hit5 (downCost.drop 7) 3 40335005 5797013 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 3 40335005 5797013 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 3 40335005 5797013
    (by decide) (by decide) down5Chunk179 down5Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan hit5 (downCost.drop 10) 2 30556768 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan hit5 (downCost.drop 10) 1 19442223 26689795 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk188 : scan hit5 (downCost.drop 9) 2 30556768 15575250 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 30556768 15575250 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 30556768 15575250
    (by decide) (by decide) down5Chunk186 down5Chunk187

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk189 : scan hit5 (downCost.drop 9) 1 19741742 26390276 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk190 : scan hit5 (downCost.drop 8) 2 30556768 15575250 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 30556768 15575250 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 30556768 15575250
    (by decide) (by decide) down5Chunk188 down5Chunk189

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk191 : scan hit5 (downCost.drop 8) 1 20233195 25898823 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk192 : scan hit5 (downCost.drop 7) 2 30556768 15575250 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 30556768 15575250 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 30556768 15575250
    (by decide) (by decide) down5Chunk190 down5Chunk191

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk193 : scan hit5 (downCost.drop 6) 3 40335005 5797013 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 3 40335005 5797013 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 3 40335005 5797013
    (by decide) (by decide) down5Chunk185 down5Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk194 : scan hit5 (downCost.drop 10) 2 30751174 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk195 : scan hit5 (downCost.drop 10) 1 19636629 26495389 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk196 : scan hit5 (downCost.drop 9) 2 30751174 15380844 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 30751174 15380844 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 30751174 15380844
    (by decide) (by decide) down5Chunk194 down5Chunk195

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk197 : scan hit5 (downCost.drop 9) 1 19936148 26195870 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk198 : scan hit5 (downCost.drop 8) 2 30751174 15380844 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 30751174 15380844 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 30751174 15380844
    (by decide) (by decide) down5Chunk196 down5Chunk197

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk199 : scan hit5 (downCost.drop 8) 1 20427601 25704417 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk200 : scan hit5 (downCost.drop 7) 2 30751174 15380844 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 30751174 15380844 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 30751174 15380844
    (by decide) (by decide) down5Chunk198 down5Chunk199

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk201 : scan hit5 (downCost.drop 7) 1 20972937 25159081 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk202 : scan hit5 (downCost.drop 6) 2 30751174 15380844 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 30751174 15380844 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 30751174 15380844
    (by decide) (by decide) down5Chunk200 down5Chunk201

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk203 : scan hit5 (downCost.drop 5) 3 40335005 5797013 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 3 40335005 5797013 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 3 40335005 5797013
    (by decide) (by decide) down5Chunk193 down5Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk204 : scan hit5 (downCost.drop 10) 2 31824425 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk205 : scan hit5 (downCost.drop 10) 1 20709880 25422138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk206 : scan hit5 (downCost.drop 9) 2 31824425 14307593 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 31824425 14307593 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 31824425 14307593
    (by decide) (by decide) down5Chunk204 down5Chunk205

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk207 : scan hit5 (downCost.drop 9) 1 21009399 25122619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk208 : scan hit5 (downCost.drop 8) 2 31824425 14307593 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 31824425 14307593 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 31824425 14307593
    (by decide) (by decide) down5Chunk206 down5Chunk207

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk209 : scan hit5 (downCost.drop 8) 1 21500852 24631166 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk210 : scan hit5 (downCost.drop 7) 2 31824425 14307593 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 31824425 14307593 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 31824425 14307593
    (by decide) (by decide) down5Chunk208 down5Chunk209

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk211 : scan hit5 (downCost.drop 7) 1 22046188 24085830 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk212 : scan hit5 (downCost.drop 6) 2 31824425 14307593 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 31824425 14307593 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 31824425 14307593
    (by decide) (by decide) down5Chunk210 down5Chunk211

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk213 : scan hit5 (downCost.drop 6) 1 22240594 23891424 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk214 : scan hit5 (downCost.drop 5) 2 31824425 14307593 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 31824425 14307593 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 31824425 14307593
    (by decide) (by decide) down5Chunk212 down5Chunk213

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk215 : scan hit5 (downCost.drop 4) 3 40335005 5797013 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 3 40335005 5797013 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 3 40335005 5797013
    (by decide) (by decide) down5Chunk203 down5Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk216 : scan hit5 (downCost.drop 10) 2 32060361 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk217 : scan hit5 (downCost.drop 10) 1 20945816 25186202 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk218 : scan hit5 (downCost.drop 9) 2 32060361 14071657 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 32060361 14071657 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 32060361 14071657
    (by decide) (by decide) down5Chunk216 down5Chunk217

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk219 : scan hit5 (downCost.drop 9) 1 21245335 24886683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk220 : scan hit5 (downCost.drop 8) 2 32060361 14071657 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 32060361 14071657 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 32060361 14071657
    (by decide) (by decide) down5Chunk218 down5Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk221 : scan hit5 (downCost.drop 8) 1 21736788 24395230 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk222 : scan hit5 (downCost.drop 7) 2 32060361 14071657 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 32060361 14071657 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 32060361 14071657
    (by decide) (by decide) down5Chunk220 down5Chunk221

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk223 : scan hit5 (downCost.drop 7) 1 22282124 23849894 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk224 : scan hit5 (downCost.drop 6) 2 32060361 14071657 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 32060361 14071657 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 32060361 14071657
    (by decide) (by decide) down5Chunk222 down5Chunk223

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk225 : scan hit5 (downCost.drop 6) 1 22476530 23655488 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk226 : scan hit5 (downCost.drop 5) 2 32060361 14071657 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 32060361 14071657 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 32060361 14071657
    (by decide) (by decide) down5Chunk224 down5Chunk225

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk227 : scan hit5 (downCost.drop 5) 1 23549781 22582237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk228 : scan hit5 (downCost.drop 4) 2 32060361 14071657 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 2 32060361 14071657 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 2 32060361 14071657
    (by decide) (by decide) down5Chunk226 down5Chunk227

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk229 : scan hit5 (downCost.drop 3) 3 40335005 5797013 = false := by
  change scan hit5 (8274644 :: downCost.drop 4) 3 40335005 5797013 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 4) 3 40335005 5797013
    (by decide) (by decide) down5Chunk215 down5Chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk230 : scan hit5 (downCost.drop 10) 2 32554738 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk231 : scan hit5 (downCost.drop 10) 1 21440193 24691825 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk232 : scan hit5 (downCost.drop 9) 2 32554738 13577280 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 32554738 13577280 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 32554738 13577280
    (by decide) (by decide) down5Chunk230 down5Chunk231

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk233 : scan hit5 (downCost.drop 9) 1 21739712 24392306 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk234 : scan hit5 (downCost.drop 8) 2 32554738 13577280 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 32554738 13577280 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 32554738 13577280
    (by decide) (by decide) down5Chunk232 down5Chunk233

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk235 : scan hit5 (downCost.drop 8) 1 22231165 23900853 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk236 : scan hit5 (downCost.drop 7) 2 32554738 13577280 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 32554738 13577280 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 32554738 13577280
    (by decide) (by decide) down5Chunk234 down5Chunk235

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk237 : scan hit5 (downCost.drop 7) 1 22776501 23355517 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk238 : scan hit5 (downCost.drop 6) 2 32554738 13577280 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 32554738 13577280 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 32554738 13577280
    (by decide) (by decide) down5Chunk236 down5Chunk237

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk239 : scan hit5 (downCost.drop 6) 1 22970907 23161111 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk240 : scan hit5 (downCost.drop 5) 2 32554738 13577280 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 32554738 13577280 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 32554738 13577280
    (by decide) (by decide) down5Chunk238 down5Chunk239

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk241 : scan hit5 (downCost.drop 5) 1 24044158 22087860 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk242 : scan hit5 (downCost.drop 4) 2 32554738 13577280 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 2 32554738 13577280 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 2 32554738 13577280
    (by decide) (by decide) down5Chunk240 down5Chunk241

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk243 : scan hit5 (downCost.drop 4) 1 24280094 21851924 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk244 : scan hit5 (downCost.drop 3) 2 32554738 13577280 = false := by
  change scan hit5 (8274644 :: downCost.drop 4) 2 32554738 13577280 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 4) 2 32554738 13577280
    (by decide) (by decide) down5Chunk242 down5Chunk243

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk245 : scan hit5 (downCost.drop 2) 3 40335005 5797013 = false := by
  change scan hit5 (7780267 :: downCost.drop 3) 3 40335005 5797013 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 3) 3 40335005 5797013
    (by decide) (by decide) down5Chunk229 down5Chunk244

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk246 : scan hit5 (downCost.drop 10) 2 32813491 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk247 : scan hit5 (downCost.drop 10) 1 21698946 24433072 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk248 : scan hit5 (downCost.drop 9) 2 32813491 13318527 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 32813491 13318527 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 32813491 13318527
    (by decide) (by decide) down5Chunk246 down5Chunk247

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk249 : scan hit5 (downCost.drop 9) 1 21998465 24133553 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk250 : scan hit5 (downCost.drop 8) 2 32813491 13318527 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 32813491 13318527 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 32813491 13318527
    (by decide) (by decide) down5Chunk248 down5Chunk249

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk251 : scan hit5 (downCost.drop 8) 1 22489918 23642100 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk252 : scan hit5 (downCost.drop 7) 2 32813491 13318527 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 32813491 13318527 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 32813491 13318527
    (by decide) (by decide) down5Chunk250 down5Chunk251

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk253 : scan hit5 (downCost.drop 7) 1 23035254 23096764 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk254 : scan hit5 (downCost.drop 6) 2 32813491 13318527 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 32813491 13318527 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 32813491 13318527
    (by decide) (by decide) down5Chunk252 down5Chunk253

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk255 : scan hit5 (downCost.drop 6) 1 23229660 22902358 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk256 : scan hit5 (downCost.drop 5) 2 32813491 13318527 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 32813491 13318527 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 32813491 13318527
    (by decide) (by decide) down5Chunk254 down5Chunk255

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk257 : scan hit5 (downCost.drop 5) 1 24302911 21829107 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk258 : scan hit5 (downCost.drop 4) 2 32813491 13318527 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 2 32813491 13318527 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 2 32813491 13318527
    (by decide) (by decide) down5Chunk256 down5Chunk257

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk259 : scan hit5 (downCost.drop 4) 1 24538847 21593171 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk260 : scan hit5 (downCost.drop 3) 2 32813491 13318527 = false := by
  change scan hit5 (8274644 :: downCost.drop 4) 2 32813491 13318527 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 4) 2 32813491 13318527
    (by decide) (by decide) down5Chunk258 down5Chunk259

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk261 : scan hit5 (downCost.drop 3) 1 25033224 21098794 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk262 : scan hit5 (downCost.drop 2) 2 32813491 13318527 = false := by
  change scan hit5 (7780267 :: downCost.drop 3) 2 32813491 13318527 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 3) 2 32813491 13318527
    (by decide) (by decide) down5Chunk260 down5Chunk261

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk263 : scan hit5 (downCost.drop 1) 3 40335005 5797013 = false := by
  change scan hit5 (7521514 :: downCost.drop 2) 3 40335005 5797013 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 2) 3 40335005 5797013
    (by decide) (by decide) down5Chunk245 down5Chunk262

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan hit5 (downCost.drop 0) 4 46132018 0 = false := by
  change scan hit5 (5797013 :: downCost.drop 1) 4 46132018 0 = false
  exact scan_reassemble hit5 5797013 (downCost.drop 1) 4 46132018 0
    (by decide) (by decide) down5Chunk166 down5Chunk263

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 140121294 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 140121294 74792972 4 5 29373438 28660954 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := SparseExchangePoints.answer
