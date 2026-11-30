import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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


private def downCost : List ℕ := [7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 145918307+74965017 := by decide +kernel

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
private def hit3 (q : ℕ) : Bool := (if q < 30480368 then (if q < 22531698 then (if q < 18574320 then (if q < 16889072 then (if q < 16141111 then (if q < 15672228 then (if q < 15557885 then (if q < 15505219 then (if q < 15393576 then (q == 15323931) else (q == 15393576)) else (if q < 15555410 then (q == 15505219) else (q == 15555410))) else (if q < 15595584 then (if q < 15572159 then (q == 15557885) else (q == 15572159)) else (if q < 15598639 then (q == 15595584) else (if q < 15654246 then (q == 15598639) else (q == 15654246))))) else (if q < 15860882 then (if q < 15800622 then (if q < 15688977 then (q == 15672228) else (q == 15688977)) else (if q < 15814126 then (q == 15800622) else (q == 15814126))) else (if q < 15936992 then (if q < 15881385 then (q == 15860882) else (q == 15881385)) else (if q < 15962218 then (q == 15936992) else (if q < 16072640 then (q == 15962218) else (q == 16072640)))))) else (if q < 16387392 then (if q < 16228268 then (if q < 16143628 then (if q < 16143626 then (q == 16141111) else (q == 16143626)) else (if q < 16144655 then (q == 16143628) else (q == 16144655))) else (if q < 16306757 then (if q < 16290008 then (q == 16228268) else (q == 16290008)) else (if q < 16345086 then (q == 16306757) else (if q < 16370643 then (q == 16345086) else (q == 16370643))))) else (if q < 16608417 then (if q < 16456731 then (if q < 16405964 then (q == 16387392) else (q == 16405964)) else (if q < 16474157 then (q == 16456731) else (if q < 16561661 then (q == 16474157) else (q == 16561661)))) else (if q < 16670138 then (if q < 16611027 then (q == 16608417) else (q == 16611027)) else (if q < 16728749 then (q == 16670138) else (if q < 16730398 then (q == 16728749) else (q == 16730398))))))) else (if q < 17720052 then (if q < 17326247 then (if q < 17043501 then (if q < 16893773 then (if q < 16891163 then (q == 16889072) else (q == 16891163)) else (if q < 16962866 then (q == 16893773) else (q == 16962866))) else (if q < 17194345 then (if q < 17153499 then (q == 17043501) else (q == 17153499)) else (if q < 17206280 then (q == 17194345) else (if q < 17311163 then (q == 17206280) else (q == 17311163))))) else (if q < 17622808 then (if q < 17562548 then (if q < 17477933 then (q == 17326247) else (q == 17477933)) else (if q < 17589028 then (q == 17562548) else (q == 17589028))) else (if q < 17655968 then (if q < 17639219 then (q == 17622808) else (q == 17639219)) else (if q < 17694826 then (q == 17655968) else (if q < 17711575 then (q == 17694826) else (q == 17711575)))))) else (if q < 18231991 then (if q < 18009578 then (if q < 17901462 then (if q < 17901460 then (q == 17720052) else (q == 17901460)) else (if q < 17918211 then (q == 17901462) else (q == 17918211))) else (if q < 18110617 then (if q < 18039814 then (q == 18009578) else (q == 18039814)) else (if q < 18218657 then (q == 18110617) else (if q < 18227435 then (q == 18218657) else (q == 18227435))))) else (if q < 18372955 then (if q < 18339080 then (if q < 18312077 then (q == 18231991) else (q == 18312077)) else (if q < 18367684 then (q == 18339080) else (if q < 18370343 then (q == 18367684) else (q == 18370343)))) else (if q < 18488232 then (if q < 18427972 then (q == 18372955) else (q == 18427972)) else (if q < 18514060 then (q == 18488232) else (if q < 18528007 then (q == 18514060) else (q == 18528007)))))))) else (if q < 20396409 then (if q < 19540397 then (if q < 19084081 then (if q < 18651607 then (if q < 18611098 then (if q < 18601416 then (q == 18574320) else (q == 18601416)) else (if q < 18648997 then (q == 18611098) else (q == 18648997))) else (if q < 18668356 then (if q < 18665746 then (q == 18651607) else (q == 18665746)) else (if q < 18845215 then (q == 18668356) else (if q < 18925850 then (q == 18845215) else (q == 18925850))))) else (if q < 19278154 then (if q < 19120490 then (if q < 19100830 then (q == 19084081) else (q == 19100830)) else (if q < 19235767 then (q == 19120490) else (q == 19235767))) else (if q < 19324465 then (if q < 19321855 then (q == 19278154) else (q == 19321855)) else (if q < 19487731 then (q == 19324465) else (if q < 19540395 then (q == 19487731) else (q == 19540395)))))) else (if q < 20101006 then (if q < 19868451 then (if q < 19706617 then (if q < 19646357 then (q == 19540397) else (q == 19646357)) else (if q < 19818260 then (q == 19706617) else (q == 19818260))) else (if q < 19985269 then (if q < 19870926 then (q == 19868451) else (q == 19870926)) else (if q < 20066907 then (q == 19985269) else (if q < 20096914 then (q == 20066907) else (q == 20096914))))) else (if q < 20235266 then (if q < 20123623 then (if q < 20113663 then (q == 20101006) else (q == 20113663)) else (if q < 20127167 then (q == 20123623) else (if q < 20194426 then (q == 20127167) else (q == 20194426)))) else (if q < 20287932 then (if q < 20250033 then (q == 20235266) else (q == 20250033)) else (if q < 20290542 then (q == 20287932) else (if q < 20302466 then (q == 20290542) else (q == 20302466))))))) else (if q < 21507386 then (if q < 20769772 then (if q < 20603049 then (if q < 20456669 then (if q < 20454152 then (q == 20396409) else (q == 20454152)) else (if q < 20568407 then (q == 20456669) else (q == 20568407))) else (if q < 20683684 then (if q < 20658745 then (q == 20603049) else (q == 20658745)) else (if q < 20719005 then (q == 20683684) else (if q < 20723016 then (q == 20719005) else (q == 20723016))))) else (if q < 21136011 then (if q < 20966430 then (if q < 20874702 then (q == 20769772) else (q == 20874702)) else (if q < 20983179 then (q == 20966430) else (if q < 21052518 then (q == 20983179) else (q == 21052518)))) else (if q < 21206814 then (if q < 21204204 then (q == 21136011) else (q == 21204204)) else (if q < 21314854 then (q == 21206814) else (if q < 21466540 then (q == 21314854) else (q == 21466540)))))) else (if q < 21952260 then (if q < 21639288 then (if q < 21571540 then (if q < 21545060 then (q == 21507386) else (q == 21545060)) else (if q < 21624204 then (q == 21571540) else (q == 21624204))) else (if q < 21858840 then (if q < 21735849 then (q == 21639288) else (q == 21735849)) else (if q < 21875589 then (q == 21858840) else (if q < 21902069 then (q == 21875589) else (q == 21902069))))) else (if q < 22214503 then (if q < 22154243 then (if q < 22007867 then (q == 21952260) else (q == 22007867)) else (if q < 22184815 then (q == 22154243) else (if q < 22201169 then (q == 22184815) else (q == 22201169)))) else (if q < 22319075 then (if q < 22292595 then (q == 22214503) else (q == 22292595)) else (if q < 22322619 then (q == 22319075) else (if q < 22352855 then (q == 22322619) else (q == 22352855))))))))) else (if q < 26514210 then (if q < 24449287 then (if q < 23433531 then (if q < 22914457 then (if q < 22652121 then (if q < 22605365 then (if q < 22583928 then (q == 22531698) else (q == 22583928)) else (if q < 22625736 then (q == 22605365) else (q == 22625736))) else (if q < 22741013 then (if q < 22685996 then (q == 22652121) else (q == 22685996)) else (if q < 22810352 then (q == 22741013) else (if q < 22827101 then (q == 22810352) else (q == 22827101))))) else (if q < 23103002 then (if q < 22962038 then (if q < 22948704 then (q == 22914457) else (q == 22948704)) else (if q < 22964648 then (q == 22962038) else (q == 22964648))) else (if q < 23281845 then (if q < 23197203 then (q == 23103002) else (q == 23197203)) else (if q < 23331463 then (q == 23281845) else (if q < 23397122 then (q == 23331463) else (q == 23397122)))))) else (if q < 23959398 then (if q < 23740512 then (if q < 23591195 then (if q < 23497775 then (q == 23433531) else (q == 23497775)) else (if q < 23628869 then (q == 23591195) else (q == 23628869))) else (if q < 23800772 then (if q < 23793178 then (q == 23740512) else (q == 23793178)) else (if q < 23853438 then (q == 23800772) else (if q < 23942649 then (q == 23853438) else (q == 23942649))))) else (if q < 24379948 then (if q < 24284978 then (if q < 24083518 then (q == 23959398) else (q == 24083518)) else (if q < 24363199 then (q == 24284978) else (if q < 24376404 then (q == 24363199) else (q == 24376404)))) else (if q < 24409955 then (if q < 24396621 then (q == 24379948) else (q == 24396621)) else (if q < 24414047 then (q == 24409955) else (if q < 24436664 then (q == 24414047) else (q == 24436664))))))) else (if q < 25365559 then (if q < 24831053 then (if q < 24603583 then (if q < 24550919 then (if q < 24548307 then (q == 24449287) else (q == 24548307)) else (if q < 24600973 then (q == 24550919) else (q == 24600973))) else (if q < 24641257 then (if q < 24615507 then (q == 24603583) else (q == 24615507)) else (if q < 24692701 then (q == 24641257) else (if q < 24709450 then (q == 24692701) else (q == 24709450))))) else (if q < 25036057 then (if q < 24955037 then (if q < 24881448 then (q == 24831053) else (q == 24881448)) else (if q < 24971786 then (q == 24955037) else (if q < 25032513 then (q == 24971786) else (q == 25032513)))) else (if q < 25279471 then (if q < 25164194 then (q == 25036057) else (q == 25164194)) else (if q < 25297366 then (q == 25279471) else (if q < 25298454 then (q == 25297366) else (q == 25298454)))))) else (if q < 26044901 then (if q < 25627895 then (if q < 25449052 then (if q < 25388792 then (q == 25365559) else (q == 25388792)) else (if q < 25581584 then (q == 25449052) else (q == 25581584))) else (if q < 25841352 then (if q < 25824321 then (q == 25627895) else (q == 25824321)) else (if q < 25858101 then (q == 25841352) else (if q < 25884581 then (q == 25858101) else (q == 25884581))))) else (if q < 26331636 then (if q < 26167327 then (if q < 26048890 then (q == 26044901) else (q == 26048890)) else (if q < 26171881 then (q == 26167327) else (if q < 26278970 then (q == 26171881) else (q == 26278970)))) else (if q < 26467284 then (if q < 26453950 then (q == 26331636) else (q == 26453950)) else (if q < 26480430 then (q == 26467284) else (if q < 26497856 then (q == 26480430) else (q == 26497856)))))))) else (if q < 28537759 then (if q < 27480287 then (if q < 26918406 then (if q < 26608248 then (if q < 26593972 then (if q < 26588887 then (q == 26514210) else (q == 26588887)) else (if q < 26605636 then (q == 26593972) else (q == 26605636))) else (if q < 26836709 then (if q < 26632116 then (q == 26608248) else (q == 26632116)) else (if q < 26896969 then (q == 26836709) else (if q < 26914862 then (q == 26896969) else (q == 26914862))))) else (if q < 27179715 then (if q < 26938777 then (if q < 26922028 then (q == 26918406) else (q == 26922028)) else (if q < 27123393 then (q == 26938777) else (q == 27123393))) else (if q < 27264357 then (if q < 27261745 then (q == 27179715) else (q == 27261745)) else (if q < 27355783 then (q == 27264357) else (if q < 27416043 then (q == 27355783) else (q == 27416043)))))) else (if q < 28011892 then (if q < 27644504 then (if q < 27510244 then (if q < 27492818 then (q == 27480287) else (q == 27492818)) else (if q < 27594886 then (q == 27510244) else (q == 27594886))) else (if q < 27925161 then (if q < 27810816 then (q == 27644504) else (q == 27810816)) else (if q < 27927250 then (q == 27925161) else (if q < 27941910 then (q == 27927250) else (q == 27941910))))) else (if q < 28227822 then (if q < 28053553 then (if q < 28036804 then (q == 28011892) else (q == 28036804)) else (if q < 28089470 then (q == 28053553) else (if q < 28106219 then (q == 28089470) else (q == 28106219)))) else (if q < 28336299 then (if q < 28255690 then (q == 28227822) else (q == 28255690)) else (if q < 28362779 then (q == 28336299) else (if q < 28396559 then (q == 28362779) else (q == 28396559))))))) else (if q < 29406432 then (if q < 28863960 then (if q < 28676240 then (if q < 28598019 then (if q < 28560963 then (q == 28537759) else (q == 28560963)) else (if q < 28672696 then (q == 28598019) else (q == 28672696))) else (if q < 28709662 then (if q < 28689445 then (q == 28676240) else (q == 28689445)) else (if q < 28762328 then (q == 28709662) else (if q < 28803700 then (q == 28762328) else (q == 28803700))))) else (if q < 29144094 then (if q < 28954298 then (if q < 28937549 then (q == 28863960) else (q == 28937549)) else (if q < 28992408 then (q == 28954298) else (if q < 29005742 then (q == 28992408) else (q == 29005742)))) else (if q < 29268078 then (if q < 29146706 then (q == 29144094) else (q == 29146706)) else (if q < 29345554 then (q == 29268078) else (if q < 29375167 then (q == 29345554) else (q == 29375167)))))) else (if q < 29701833 then (if q < 29564096 then (if q < 29477235 then (if q < 29459809 then (q == 29406432) else (q == 29459809)) else (if q < 29550147 then (q == 29477235) else (q == 29550147))) else (if q < 29611495 then (if q < 29610407 then (q == 29564096) else (q == 29610407)) else (if q < 29675739 then (q == 29611495) else (if q < 29685084 then (q == 29675739) else (q == 29685084))))) else (if q < 30137362 then (if q < 29894625 then (if q < 29894241 then (q == 29701833) else (q == 29894241)) else (if q < 30094133 then (q == 29894625) else (if q < 30120613 then (q == 30094133) else (q == 30120613)))) else (if q < 30311631 then (if q < 30154393 then (q == 30137362) else (q == 30154393)) else (if q < 30357942 then (q == 30311631) else (if q < 30420108 then (q == 30357942) else (q == 30420108)))))))))) else (if q < 39763177 then (if q < 34472986 then (if q < 32402511 then (if q < 31342158 then (if q < 30904540 then (if q < 30750242 then (if q < 30592011 then (if q < 30576484 then (q == 30480368) else (q == 30576484)) else (if q < 30644677 then (q == 30592011) else (q == 30644677))) else (if q < 30793471 then (if q < 30766991 then (q == 30750242) else (q == 30766991)) else (if q < 30854349 then (q == 30793471) else (if q < 30901928 then (q == 30854349) else (q == 30901928))))) else (if q < 31133001 then (if q < 30921289 then (if q < 30907013 then (q == 30904540) else (q == 30907013)) else (if q < 31076217 then (q == 30921289) else (q == 31076217))) else (if q < 31227903 then (if q < 31149750 then (q == 31133001) else (q == 31149750)) else (if q < 31235069 then (q == 31227903) else (if q < 31324019 then (q == 31235069) else (q == 31324019)))))) else (if q < 31759548 then (if q < 31577398 then (if q < 31492756 then (if q < 31432496 then (q == 31342158) else (q == 31432496)) else (if q < 31517138 then (q == 31492756) else (q == 31517138))) else (if q < 31652075 then (if q < 31601884 then (q == 31577398) else (q == 31601884)) else (if q < 31668824 then (q == 31652075) else (if q < 31733068 then (q == 31668824) else (q == 31733068))))) else (if q < 32238202 then (if q < 31805859 then (if q < 31793328 then (q == 31759548) else (q == 31793328)) else (if q < 32088605 then (q == 31805859) else (if q < 32177942 then (q == 32088605) else (q == 32177942)))) else (if q < 32324933 then (if q < 32240291 then (q == 32238202) else (q == 32240291)) else (if q < 32349845 then (q == 32324933) else (if q < 32389177 then (q == 32349845) else (q == 32389177))))))) else (if q < 33399487 then (if q < 32874004 then (if q < 32649340 then (if q < 32543475 then (if q < 32540863 then (q == 32402511) else (q == 32540863)) else (if q < 32632591 then (q == 32543475) else (q == 32632591))) else (if q < 32771936 then (if q < 32675820 then (q == 32649340) else (q == 32675820)) else (if q < 32834051 then (q == 32771936) else (if q < 32850800 then (q == 32834051) else (q == 32850800))))) else (if q < 33116741 then (if q < 32985737 then (if q < 32911678 then (q == 32874004) else (q == 32911678)) else (if q < 33099992 then (q == 32985737) else (q == 33099992))) else (if q < 33250590 then (if q < 33190330 then (q == 33116741) else (q == 33190330)) else (if q < 33291010 then (q == 33250590) else (if q < 33305449 then (q == 33291010) else (q == 33305449)))))) else (if q < 33863188 then (if q < 33688208 then (if q < 33567787 then (if q < 33459747 then (q == 33399487) else (q == 33459747)) else (if q < 33659213 then (q == 33567787) else (q == 33659213))) else (if q < 33772850 then (if q < 33719473 then (q == 33688208) else (q == 33719473)) else (if q < 33816877 then (q == 33772850) else (if q < 33846439 then (q == 33816877) else (q == 33846439))))) else (if q < 34207282 then (if q < 33988780 then (if q < 33877137 then (q == 33863188) else (q == 33877137)) else (if q < 33998125 then (q == 33988780) else (if q < 34055596 then (q == 33998125) else (q == 34055596)))) else (if q < 34315322 then (if q < 34271526 then (q == 34207282) else (q == 34271526)) else (if q < 34407174 then (q == 34315322) else (if q < 34433654 then (q == 34407174) else (q == 34433654)))))))) else (if q < 37084977 then (if q < 35655199 then (if q < 35157321 then (if q < 34738927 then (if q < 34716400 then (if q < 34624672 then (q == 34472986) else (q == 34624672)) else (if q < 34733149 then (q == 34716400) else (q == 34733149))) else (if q < 34889525 then (if q < 34829265 then (q == 34738927) else (q == 34829265)) else (if q < 35063283 then (q == 34889525) else (if q < 35107130 then (q == 35063283) else (q == 35107130))))) else (if q < 35446042 then (if q < 35217581 then (if q < 35167390 then (q == 35157321) else (q == 35167390)) else (if q < 35389258 then (q == 35217581) else (q == 35389258))) else (if q < 35485374 then (if q < 35450136 then (q == 35446042) else (q == 35450136)) else (if q < 35584396 then (q == 35485374) else (if q < 35637060 then (q == 35584396) else (q == 35637060)))))) else (if q < 36046109 then (if q < 35813430 then (if q < 35745537 then (if q < 35728788 then (q == 35655199) else (q == 35728788)) else (if q < 35763239 then (q == 35745537) else (q == 35763239))) else (if q < 35914925 then (if q < 35830179 then (q == 35813430) else (q == 35830179)) else (if q < 35965116 then (q == 35914925) else (if q < 36029360 then (q == 35965116) else (q == 36029360))))) else (if q < 36490983 then (if q < 36197671 then (if q < 36072589 then (q == 36046109) else (q == 36072589)) else (if q < 36355335 then (q == 36197671) else (if q < 36401646 then (q == 36355335) else (q == 36401646)))) else (if q < 36796256 then (if q < 36702218 then (q == 36490983) else (q == 36702218)) else (if q < 36856516 then (q == 36796256) else (if q < 36945632 then (q == 36856516) else (q == 36945632))))))) else (if q < 38159480 then (if q < 37641725 then (if q < 37367723 then (if q < 37207970 then (if q < 37147092 then (q == 37084977) else (q == 37147092)) else (if q < 37224719 then (q == 37207970) else (q == 37224719))) else (if q < 37452365 then (if q < 37413033 then (q == 37367723) else (q == 37413033)) else (if q < 37503371 then (q == 37452365) else (if q < 37604051 then (q == 37503371) else (q == 37604051))))) else (if q < 37880828 then (if q < 37695779 then (if q < 37645588 then (q == 37641725) else (q == 37645588)) else (if q < 37712528 then (q == 37695779) else (if q < 37820568 then (q == 37712528) else (q == 37820568)))) else (if q < 37972254 then (if q < 37955505 then (q == 37880828) else (q == 37955505)) else (if q < 38113169 then (q == 37972254) else (if q < 38129918 then (q == 38113169) else (q == 38129918)))))) else (if q < 39089642 then (if q < 38628363 then (if q < 38368637 then (if q < 38297834 then (q == 38159480) else (q == 38297834)) else (if q < 38584567 then (q == 38368637) else (q == 38584567))) else (if q < 38846905 then (if q < 38786027 then (q == 38628363) else (q == 38786027)) else (if q < 39029441 then (q == 38846905) else (if q < 39051968 then (q == 39029441) else (q == 39051968))))) else (if q < 39420171 then (if q < 39142306 then (if q < 39125557 then (q == 39089642) else (q == 39125557)) else (if q < 39334714 then (q == 39142306) else (if q < 39403422 then (q == 39334714) else (q == 39403422)))) else (if q < 39594440 then (if q < 39470362 then (q == 39420171) else (q == 39470362)) else (if q < 39702917 then (q == 39594440) else (if q < 39745751 then (q == 39702917) else (q == 39745751))))))))) else (if q < 47395978 then (if q < 43438598 then (if q < 41628100 then (if q < 40359026 then (if q < 40041829 then (if q < 39837177 then (if q < 39798415 then (q == 39763177) else (q == 39798415)) else (if q < 39897437 then (q == 39837177) else (q == 39897437))) else (if q < 40126471 then (if q < 40076280 then (q == 40041829) else (q == 40076280)) else (if q < 40180183 then (q == 40126471) else (if q < 40342401 then (q == 40180183) else (q == 40342401))))) else (if q < 41042357 then (if q < 40510712 then (if q < 40493286 then (q == 40359026) else (q == 40493286)) else (if q < 40668376 then (q == 40510712) else (q == 40668376))) else (if q < 41109297 then (if q < 41092548 then (q == 41042357) else (q == 41092548)) else (if q < 41460751 then (q == 41109297) else (if q < 41521011 then (q == 41460751) else (q == 41521011)))))) else (if q < 42133609 then (if q < 41938017 then (if q < 41765406 then (if q < 41680764 then (q == 41628100) else (q == 41680764)) else (if q < 41803080 then (q == 41765406) else (q == 41803080))) else (if q < 41958629 then (if q < 41954766 then (q == 41938017) else (q == 41954766)) else (if q < 42008820 then (q == 41958629) else (if q < 42116860 then (q == 42008820) else (q == 42116860))))) else (if q < 42610875 then (if q < 42375635 then (if q < 42268546 then (q == 42133609) else (q == 42268546)) else (if q < 42426210 then (q == 42375635) else (if q < 42550615 then (q == 42426210) else (q == 42550615)))) else (if q < 43159946 then (if q < 43099686 then (q == 42610875) else (q == 43099686)) else (if q < 43385934 then (q == 43159946) else (if q < 43402683 then (q == 43385934) else (q == 43402683))))))) else (if q < 45089073 then (if q < 44015958 then (if q < 43716463 then (if q < 43647755 then (if q < 43576952 then (q == 43438598) else (q == 43576952)) else (if q < 43685429 then (q == 43647755) else (q == 43685429))) else (if q < 43907481 then (if q < 43755795 then (q == 43716463) else (q == 43755795)) else (if q < 43998532 then (q == 43907481) else (if q < 43999209 then (q == 43998532) else (q == 43999209))))) else (if q < 44432964 then (if q < 44133469 then (if q < 44058792 then (q == 44015958) else (q == 44058792)) else (if q < 44150218 then (q == 44133469) else (if q < 44341538 then (q == 44150218) else (q == 44341538)))) else (if q < 44672067 then (if q < 44493224 then (q == 44432964) else (q == 44493224)) else (if q < 44806327 then (q == 44672067) else (if q < 45024869 then (q == 44806327) else (q == 45024869)))))) else (if q < 46099372 then (if q < 45638144 then (if q < 45405589 then (if q < 45355398 then (q == 45089073) else (q == 45355398)) else (if q < 45443263 then (q == 45405589) else (q == 45443263))) else (if q < 45773792 then (if q < 45772404 then (q == 45638144) else (q == 45772404)) else (if q < 45880881 then (q == 45773792) else (if q < 45941141 then (q == 45880881) else (q == 45941141))))) else (if q < 46536990 then (if q < 46190798 then (if q < 46116121 then (q == 46099372) else (q == 46116121)) else (if q < 46251058 then (q == 46190798) else (if q < 46429901 then (q == 46251058) else (q == 46429901)))) else (if q < 46846907 then (if q < 46688676 then (q == 46536990) else (q == 46688676)) else (if q < 46863656 then (q == 46846907) else (if q < 47082198 then (q == 46863656) else (q == 47082198)))))))) else (if q < 51709019 then (if q < 48746005 then (if q < 48068836 then (if q < 47738307 then (if q < 47638715 then (if q < 47412727 then (q == 47395978) else (q == 47412727)) else (if q < 47698975 then (q == 47638715) else (q == 47698975))) else (if q < 47889993 then (if q < 47829733 then (q == 47738307) else (q == 47829733)) else (if q < 47981721 then (q == 47889993) else (if q < 47998470 then (q == 47981721) else (q == 47998470))))) else (if q < 48446510 then (if q < 48311573 then (if q < 48294824 then (q == 48068836) else (q == 48294824)) else (if q < 48312250 then (q == 48311573) else (q == 48312250))) else (if q < 48594319 then (if q < 48485842 then (q == 48446510) else (q == 48485842)) else (if q < 48654579 then (q == 48594319) else (if q < 48729256 then (q == 48654579) else (q == 48729256)))))) else (if q < 50177173 then (if q < 49620656 then (if q < 49337910 then (if q < 49277650 then (q == 48746005) else (q == 49277650)) else (if q < 49402114 then (q == 49337910) else (q == 49402114))) else (if q < 49933759 then (if q < 49756304 then (q == 49620656) else (q == 49756304)) else (if q < 49951185 then (q == 49933759) else (if q < 50085445 then (q == 49951185) else (q == 50085445))))) else (if q < 50503839 then (if q < 50352153 then (if q < 50193922 then (q == 50177173) else (q == 50193922)) else (if q < 50368191 then (q == 50352153) else (if q < 50412413 then (q == 50368191) else (q == 50412413)))) else (if q < 51159948 then (if q < 50850031 then (q == 50503839) else (q == 50850031)) else (if q < 51378490 then (q == 51159948) else (if q < 51395239 then (q == 51378490) else (q == 51395239))))))) else (if q < 54490214 then (if q < 52607865 then (if q < 52051348 then (if q < 51951756 then (if q < 51816108 then (q == 51709019) else (q == 51816108)) else (if q < 51991088 then (q == 51951756) else (q == 51991088))) else (if q < 52142774 then (if q < 52126025 then (q == 52051348) else (q == 52126025)) else (if q < 52234502 then (q == 52142774) else (if q < 52294762 then (q == 52234502) else (q == 52294762))))) else (if q < 53573942 then (if q < 52890611 then (if q < 52798883 then (q == 52607865) else (q == 52798883)) else (if q < 52907360 then (q == 52890611) else (if q < 53042297 then (q == 52907360) else (q == 53042297)))) else (if q < 53873437 then (if q < 53590691 then (q == 53573942) else (q == 53590691)) else (if q < 53933697 then (q == 53873437) else (if q < 54246800 then (q == 53933697) else (q == 54246800)))))) else (if q < 56439066 then (if q < 55631271 then (if q < 54665194 then (if q < 54529546 then (q == 54490214) else (q == 54529546)) else (if q < 54681232 then (q == 54665194) else (q == 54681232))) else (if q < 56129149 then (if q < 55691531 then (q == 55631271) else (q == 55691531)) else (if q < 56287380 then (q == 56129149) else (if q < 56304129 then (q == 56287380) else (q == 56304129))))) else (if q < 58186478 then (if q < 57203652 then (if q < 56547543 then (q == 56439066) else (q == 56547543)) else (if q < 57886983 then (q == 57203652) else (if q < 58169729 then (q == 57886983) else (q == 58169729)))) else (if q < 59944312 then (if q < 58842587 then (q == 58186478) else (q == 58842587)) else (if q < 60600421 then (q == 59944312) else (if q < 62482770 then (q == 60600421) else (q == 62482770)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up3 : scan (rejectedDemand queries 145918307 15301781 hit3) (upCost.drop 0) 3 59663236 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk0 : scan hit3 (downCost.drop 9) 2 62482770 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk1 : scan hit3 (downCost.drop 9) 1 51368225 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk2 : scan hit3 (downCost.drop 8) 2 62482770 0 = false := by
  change scan hit3 (11114545 :: downCost.drop 9) 2 62482770 0 = false
  exact scan_reassemble hit3 11114545 (downCost.drop 9) 2 62482770 0
    (by decide) (by decide) down3Chunk0 down3Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk3 : scan hit3 (downCost.drop 8) 1 51667744 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk4 : scan hit3 (downCost.drop 7) 2 62482770 0 = false := by
  change scan hit3 (10815026 :: downCost.drop 8) 2 62482770 0 = false
  exact scan_reassemble hit3 10815026 (downCost.drop 8) 2 62482770 0
    (by decide) (by decide) down3Chunk2 down3Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk5 : scan hit3 (downCost.drop 7) 1 52159197 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk6 : scan hit3 (downCost.drop 6) 2 62482770 0 = false := by
  change scan hit3 (10323573 :: downCost.drop 7) 2 62482770 0 = false
  exact scan_reassemble hit3 10323573 (downCost.drop 7) 2 62482770 0
    (by decide) (by decide) down3Chunk4 down3Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk7 : scan hit3 (downCost.drop 6) 1 52704533 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk8 : scan hit3 (downCost.drop 5) 2 62482770 0 = false := by
  change scan hit3 (9778237 :: downCost.drop 6) 2 62482770 0 = false
  exact scan_reassemble hit3 9778237 (downCost.drop 6) 2 62482770 0
    (by decide) (by decide) down3Chunk6 down3Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk9 : scan hit3 (downCost.drop 5) 1 52898939 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk10 : scan hit3 (downCost.drop 4) 2 62482770 0 = false := by
  change scan hit3 (9583831 :: downCost.drop 5) 2 62482770 0 = false
  exact scan_reassemble hit3 9583831 (downCost.drop 5) 2 62482770 0
    (by decide) (by decide) down3Chunk8 down3Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk11 : scan hit3 (downCost.drop 4) 1 53972190 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk12 : scan hit3 (downCost.drop 3) 2 62482770 0 = false := by
  change scan hit3 (8510580 :: downCost.drop 4) 2 62482770 0 = false
  exact scan_reassemble hit3 8510580 (downCost.drop 4) 2 62482770 0
    (by decide) (by decide) down3Chunk10 down3Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk13 : scan hit3 (downCost.drop 3) 1 54208126 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk14 : scan hit3 (downCost.drop 2) 2 62482770 0 = false := by
  change scan hit3 (8274644 :: downCost.drop 3) 2 62482770 0 = false
  exact scan_reassemble hit3 8274644 (downCost.drop 3) 2 62482770 0
    (by decide) (by decide) down3Chunk12 down3Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk15 : scan hit3 (downCost.drop 2) 1 54702503 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk16 : scan hit3 (downCost.drop 1) 2 62482770 0 = false := by
  change scan hit3 (7780267 :: downCost.drop 2) 2 62482770 0 = false
  exact scan_reassemble hit3 7780267 (downCost.drop 2) 2 62482770 0
    (by decide) (by decide) down3Chunk14 down3Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk17 : scan hit3 (downCost.drop 1) 1 54961256 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3 : scan hit3 (downCost.drop 0) 2 62482770 0 = false := by
  change scan hit3 (7521514 :: downCost.drop 1) 2 62482770 0 = false
  exact scan_reassemble hit3 7521514 (downCost.drop 1) 2 62482770 0
    (by decide) (by decide) down3Chunk16 down3Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=3) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 145918307 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 145918307 74965017 2 3 15301781 12482247 downCost upCost queries hit3 downOrder upOrder qBound
  · exact floor ([7521514,7780267] : List ℕ).toFinset downCost.toFinset 2 7780267 15301781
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=3 := by omega
  exact row3 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := SparseExchangePoints.answer
