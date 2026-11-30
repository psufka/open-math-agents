import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 144333890+76549434 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 27069725 then (if q < 23690782 then (if q < 22397163 then (if q < 21721713 then (if q < 21370826 then (if q < 21235178 then (if q < 21165196 then (if q < 21148447 then (q == 21134498) else (q == 21148447)) else (if q < 21194758 then (q == 21165196) else (if q < 21195846 then (q == 21194758) else (q == 21195846)))) else (if q < 21286184 then (if q < 21260090 then (q == 21235178) else (if q < 21276839 then (q == 21260090) else (q == 21276839))) else (if q < 21303886 then (q == 21286184) else (if q < 21320635 then (q == 21303886) else (q == 21320635))))) else (if q < 21539177 then (if q < 21478299 then (if q < 21435070 then (q == 21370826) else (if q < 21461550 then (q == 21435070) else (q == 21461550))) else (if q < 21478976 then (q == 21478299) else (if q < 21495330 then (q == 21478976) else (q == 21495330)))) else (if q < 21603381 then (if q < 21586756 then (q == 21539177) else (if q < 21589368 then (q == 21586756) else (q == 21589368))) else (if q < 21613236 then (q == 21603381) else (if q < 21663641 then (q == 21613236) else (q == 21663641)))))) else (if q < 22087246 then (if q < 21895982 then (if q < 21817829 then (if q < 21761045 then (q == 21721713) else (q == 21761045)) else (if q < 21821305 then (q == 21817829) else (if q < 21878089 then (q == 21821305) else (q == 21878089)))) else (if q < 21932948 then (if q < 21912731 then (q == 21895982) else (if q < 21919897 then (q == 21912731) else (q == 21919897))) else (if q < 21942293 then (q == 21932948) else (if q < 22026986 then (q == 21942293) else (q == 22026986))))) else (if q < 22262226 then (if q < 22195286 then (if q < 22160835 then (q == 22087246) else (if q < 22177584 then (q == 22160835) else (q == 22177584))) else (if q < 22242865 then (q == 22195286) else (if q < 22245477 then (q == 22242865) else (q == 22245477)))) else (if q < 22346972 then (if q < 22286712 then (q == 22262226) else (if q < 22336903 then (q == 22286712) else (q == 22336903))) else (if q < 22351342 then (q == 22346972) else (if q < 22377822 then (q == 22351342) else (q == 22377822))))))) else (if q < 22942821 then (if q < 22629718 then (if q < 22491364 then (if q < 22455449 then (if q < 22438700 then (q == 22397163) else (q == 22438700)) else (if q < 22473938 then (q == 22455449) else (if q < 22490687 then (q == 22473938) else (q == 22490687)))) else (if q < 22576006 then (if q < 22505640 then (q == 22491364) else (if q < 22568840 then (q == 22505640) else (q == 22568840))) else (if q < 22613680 then (q == 22576006) else (if q < 22625624 then (q == 22613680) else (q == 22625624))))) else (if q < 22833693 then (if q < 22765366 then (if q < 22683095 then (q == 22629718) else (if q < 22734101 then (q == 22683095) else (q == 22734101))) else (if q < 22773433 then (q == 22765366) else (if q < 22818743 then (q == 22773433) else (q == 22818743)))) else (if q < 22908370 then (if q < 22834781 then (q == 22833693) else (if q < 22872455 then (q == 22834781) else (q == 22872455))) else (if q < 22923030 then (q == 22908370) else (if q < 22925119 then (q == 22923030) else (q == 22925119)))))) else (if q < 23317419 then (if q < 23101489 then (if q < 23009761 then (if q < 22993012 then (q == 22942821) else (q == 22993012)) else (if q < 23034673 then (q == 23009761) else (if q < 23051298 then (q == 23034673) else (q == 23051298)))) else (if q < 23186235 then (if q < 23111558 then (q == 23101489) else (if q < 23161749 then (q == 23111558) else (q == 23161749))) else (if q < 23202984 then (q == 23186235) else (if q < 23253175 then (q == 23202984) else (q == 23253175))))) else (if q < 23421475 then (if q < 23361215 then (if q < 23343899 then (q == 23317419) else (if q < 23360648 then (q == 23343899) else (q == 23360648))) else (if q < 23377679 then (q == 23361215) else (if q < 23390210 then (q == 23377679) else (q == 23390210)))) else (if q < 23579139 then (if q < 23518879 then (q == 23421475) else (if q < 23528564 then (q == 23518879) else (q == 23528564))) else (if q < 23581228 then (q == 23579139) else (if q < 23670565 then (q == 23581228) else (q == 23670565)))))))) else (if q < 25286398 then (if q < 24458355 then (if q < 24127826 then (if q < 23935418 then (if q < 23845080 then (if q < 23784820 then (q == 23690782) else (q == 23784820)) else (if q < 23859093 then (q == 23845080) else (if q < 23909284 then (q == 23859093) else (q == 23909284)))) else (if q < 24016757 then (if q < 23973528 then (q == 23935418) else (if q < 23990277 then (q == 23973528) else (q == 23990277))) else (if q < 24077635 then (q == 24016757) else (if q < 24125214 then (q == 24077635) else (q == 24125214))))) else (if q < 24373036 then (if q < 24252615 then (if q < 24144575 then (q == 24127826) else (if q < 24213283 then (q == 24144575) else (q == 24213283))) else (if q < 24326674 then (q == 24252615) else (if q < 24356287 then (q == 24326674) else (q == 24356287)))) else (if q < 24435151 then (if q < 24387552 then (q == 24373036) else (if q < 24404301 then (q == 24387552) else (q == 24404301))) else (if q < 24440929 then (q == 24435151) else (if q < 24457678 then (q == 24440929) else (q == 24457678)))))) else (if q < 24825170 then (if q < 24630289 then (if q < 24531267 then (if q < 24496029 then (q == 24458355) else (q == 24496029)) else (if q < 24591527 then (q == 24531267) else (if q < 24592615 then (q == 24591527) else (q == 24592615)))) else (if q < 24740424 then (if q < 24682953 then (q == 24630289) else (if q < 24701092 then (q == 24682953) else (q == 24701092))) else (if q < 24800684 then (q == 24740424) else (if q < 24809132 then (q == 24800684) else (q == 24809132))))) else (if q < 25029145 then (if q < 24892110 then (if q < 24869392 then (q == 24825170) else (if q < 24875361 then (q == 24869392) else (q == 24875361))) else (if q < 24960818 then (q == 24892110) else (if q < 25000150 then (q == 24960818) else (q == 25000150)))) else (if q < 25152138 then (if q < 25060410 then (q == 25029145) else (if q < 25118482 then (q == 25060410) else (q == 25118482))) else (if q < 25168887 then (q == 25152138) else (if q < 25243564 then (q == 25168887) else (q == 25243564))))))) else (if q < 26209023 then (if q < 25616927 then (if q < 25401228 then (if q < 25303824 then (if q < 25303147 then (q == 25286398) else (q == 25303147)) else (if q < 25339062 then (q == 25303824) else (if q < 25357201 then (q == 25339062) else (q == 25357201)))) else (if q < 25548219 then (if q < 25447539 then (q == 25401228) else (if q < 25461488 then (q == 25447539) else (q == 25461488))) else (if q < 25573131 then (q == 25548219) else (if q < 25585893 then (q == 25573131) else (q == 25585893))))) else (if q < 25902409 then (if q < 25835469 then (if q < 25748111 then (q == 25616927) else (if q < 25774591 then (q == 25748111) else (q == 25774591))) else (if q < 25852218 then (q == 25835469) else (if q < 25899673 then (q == 25852218) else (q == 25899673)))) else (if q < 26074086 then (if q < 25916422 then (q == 25902409) else (if q < 26057337 then (q == 25916422) else (q == 26057337))) else (if q < 26130870 then (q == 26074086) else (if q < 26134964 then (q == 26130870) else (q == 26134964)))))) else (if q < 26599753 then (if q < 26448067 then (if q < 26323278 then (if q < 26269224 then (q == 26209023) else (q == 26269224)) else (if q < 26340027 then (q == 26323278) else (if q < 26413616 then (q == 26340027) else (q == 26413616)))) else (if q < 26508327 then (if q < 26473876 then (q == 26448067) else (if q < 26498258 then (q == 26473876) else (q == 26498258))) else (if q < 26558518 then (q == 26508327) else (if q < 26583004 then (q == 26558518) else (q == 26583004))))) else (if q < 26882499 then (if q < 26751741 then (if q < 26649944 then (q == 26599753) else (if q < 26691481 then (q == 26649944) else (q == 26691481))) else (if q < 26786979 then (q == 26751741) else (if q < 26791073 then (q == 26786979) else (q == 26791073)))) else (if q < 26942759 then (if q < 26925333 then (q == 26882499) else (if q < 26926721 then (q == 26925333) else (q == 26926721))) else (if q < 26996136 then (q == 26942759) else (if q < 27033810 then (q == 26996136) else (q == 27033810))))))))) else (if q < 32622845 then (if q < 29313191 then (if q < 28380607 then (if q < 27499276 then (if q < 27255862 then (if q < 27168747 then (if q < 27086474 then (q == 27069725) else (q == 27086474)) else (if q < 27185496 then (q == 27168747) else (if q < 27221411 then (q == 27185496) else (q == 27221411)))) else (if q < 27347590 then (if q < 27306053 then (q == 27255862) else (if q < 27343727 then (q == 27306053) else (q == 27343727))) else (if q < 27364339 then (q == 27347590) else (if q < 27414530 then (q == 27364339) else (q == 27414530))))) else (if q < 27831920 then (if q < 27656940 then (if q < 27538608 then (q == 27499276) else (if q < 27630460 then (q == 27538608) else (q == 27630460))) else (if q < 27674256 then (q == 27656940) else (if q < 27781345 then (q == 27674256) else (q == 27781345)))) else (if q < 28097861 then (if q < 27841605 then (q == 27831920) else (if q < 27892798 then (q == 27841605) else (q == 27892798))) else (if q < 28286569 then (q == 28097861) else (if q < 28330416 then (q == 28286569) else (q == 28330416)))))) else (if q < 28809070 then (if q < 28640333 then (if q < 28440867 then (if q < 28390676 then (q == 28380607) else (q == 28390676)) else (if q < 28548907 then (q == 28440867) else (if q < 28565656 then (q == 28548907) else (q == 28565656)))) else (if q < 28753970 then (if q < 28669328 then (q == 28640333) else (if q < 28700593 then (q == 28669328) else (q == 28700593))) else (if q < 28791644 then (q == 28753970) else (if q < 28807682 then (q == 28791644) else (q == 28807682))))) else (if q < 29053465 then (if q < 28982662 then (if q < 28844308 then (q == 28809070) else (if q < 28943330 then (q == 28844308) else (q == 28943330))) else (if q < 28986525 then (q == 28982662) else (if q < 29036716 then (q == 28986525) else (q == 29036716)))) else (if q < 29188402 then (if q < 29122173 then (q == 29053465) else (if q < 29138211 then (q == 29122173) else (q == 29138211))) else (if q < 29226076 then (q == 29188402) else (if q < 29296442 then (q == 29226076) else (q == 29296442))))))) else (if q < 30811299 then (if q < 30212714 then (if q < 29599439 then (if q < 29465179 then (if q < 29404919 then (q == 29313191) else (q == 29404919)) else (if q < 29539179 then (q == 29465179) else (if q < 29556605 then (q == 29539179) else (q == 29556605)))) else (if q < 29898934 then (if q < 29714269 then (q == 29599439) else (if q < 29882185 then (q == 29714269) else (q == 29882185))) else (if q < 30088250 then (q == 29898934) else (if q < 30148510 then (q == 30088250) else (q == 30148510))))) else (if q < 30582265 then (if q < 30431256 then (if q < 30370378 then (q == 30212714) else (if q < 30430579 then (q == 30370378) else (q == 30430579))) else (if q < 30448005 then (q == 30431256) else (if q < 30565516 then (q == 30448005) else (q == 30565516)))) else (if q < 30726657 then (if q < 30636319 then (q == 30582265) else (if q < 30673993 then (q == 30636319) else (q == 30673993))) else (if q < 30744359 then (q == 30726657) else (if q < 30761108 then (q == 30744359) else (q == 30761108)))))) else (if q < 31346851 then (if q < 31104114 then (if q < 30896045 then (if q < 30865011 then (q == 30811299) else (q == 30865011)) else (if q < 31004522 then (q == 30896045) else (if q < 31043854 then (q == 31004522) else (q == 31043854)))) else (if q < 31195540 then (if q < 31178114 then (q == 31104114) else (if q < 31178791 then (q == 31178114) else (q == 31178791))) else (if q < 31238374 then (q == 31195540) else (if q < 31330102 then (q == 31238374) else (q == 31330102))))) else (if q < 31660631 then (if q < 31481788 then (if q < 31382766 then (q == 31346851) else (if q < 31421528 then (q == 31382766) else (q == 31421528))) else (if q < 31521120 then (q == 31481788) else (if q < 31656768 then (q == 31521120) else (q == 31656768)))) else (if q < 32094386 then (if q < 31851649 then (q == 31660631) else (if q < 32077637 then (q == 31851649) else (q == 32077637))) else (if q < 32205839 then (q == 32094386) else (if q < 32312928 then (q == 32205839) else (q == 32312928)))))))) else (if q < 36390678 then (if q < 34195226 then (if q < 33278954 then (if q < 32861948 then (if q < 32643457 then (if q < 32626708 then (q == 32622845) else (q == 32626708)) else (if q < 32693648 then (q == 32643457) else (if q < 32801688 then (q == 32693648) else (q == 32801688)))) else (if q < 33060463 then (if q < 32953374 then (q == 32861948) else (if q < 32969037 then (q == 32953374) else (q == 32969037))) else (if q < 33104685 then (q == 33060463) else (if q < 33120723 then (q == 33104685) else (q == 33120723))))) else (if q < 33609483 then (if q < 33349757 then (if q < 33295703 then (q == 33278954) else (if q < 33299566 then (q == 33295703) else (q == 33299566))) else (if q < 33387431 then (q == 33349757) else (if q < 33539117 then (q == 33387431) else (q == 33539117)))) else (if q < 33852220 then (if q < 33716572 then (q == 33609483) else (if q < 33717960 then (q == 33716572) else (q == 33717960))) else (if q < 34070762 then (q == 33852220) else (if q < 34134966 then (q == 34070762) else (q == 34134966)))))) else (if q < 35161303 then (if q < 34744297 then (if q < 34684037 then (if q < 34401291 then (q == 34195226) else (q == 34401291)) else (if q < 34726871 then (q == 34684037) else (if q < 34743620 then (q == 34726871) else (q == 34743620)))) else (if q < 34987034 then (if q < 34818297 then (q == 34744297) else (if q < 34878557 then (q == 34818297) else (q == 34878557))) else (if q < 35026366 then (q == 34987034) else (if q < 35057400 then (q == 35026366) else (q == 35057400))))) else (if q < 35491832 then (if q < 35356895 then (if q < 35178052 then (q == 35161303) else (if q < 35340146 then (q == 35178052) else (q == 35340146))) else (if q < 35474406 then (q == 35356895) else (if q < 35491155 then (q == 35474406) else (q == 35491155)))) else (if q < 35734569 then (if q < 35582883 then (q == 35491832) else (if q < 35643143 then (q == 35582883) else (q == 35643143))) else (if q < 35773901 then (q == 35734569) else (if q < 35834161 then (q == 35773901) else (q == 35834161))))))) else (if q < 39339407 then (if q < 37531735 then (if q < 36939749 then (if q < 36625969 then (if q < 36609220 then (q == 36390678) else (q == 36609220)) else (if q < 36784200 then (q == 36625969) else (if q < 36935886 then (q == 36784200) else (q == 36935886)))) else (if q < 37282078 then (if q < 37114729 then (q == 36939749) else (if q < 37221818 then (q == 37114729) else (q == 37221818))) else (if q < 37356755 then (q == 37282078) else (if q < 37373504 then (q == 37356755) else (q == 37373504))))) else (if q < 38666549 then (if q < 38029613 then (if q < 37591995 then (q == 37531735) else (if q < 37700472 then (q == 37591995) else (q == 37700472))) else (if q < 38383803 then (q == 38029613) else (if q < 38448007 then (q == 38383803) else (q == 38448007)))) else (if q < 39039912 then (if q < 38979652 then (q == 38666549) else (if q < 38997078 then (q == 38979652) else (q == 38997078))) else (if q < 39131338 then (q == 39039912) else (if q < 39322658 then (q == 39131338) else (q == 39322658)))))) else (if q < 41534859 then (if q < 40070193 then (if q < 39653187 then (if q < 39414084 then (q == 39339407) else (if q < 39474344 then (q == 39414084) else (q == 39474344))) else (if q < 39787447 then (q == 39653187) else (if q < 39895924 then (q == 39787447) else (q == 39895924)))) else (if q < 40922261 then (if q < 40086942 then (q == 40070193) else (if q < 40862001 then (q == 40086942) else (q == 40862001))) else (if q < 41097241 then (q == 40922261) else (if q < 41518110 then (q == 41097241) else (q == 41518110))))) else (if q < 43635699 then (if q < 42979590 then (if q < 41669796 then (q == 41534859) else (if q < 41844776 then (q == 41669796) else (q == 41844776))) else (if q < 43292693 then (q == 42979590) else (if q < 43575439 then (q == 43292693) else (q == 43575439)))) else (if q < 45175042 then (if q < 43727125 then (q == 43635699) else (if q < 44383234 then (q == 43727125) else (q == 44383234))) else (if q < 45831151 then (q == 45175042) else (if q < 47888480 then (q == 45831151) else (q == 47888480))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 144333890 21098794 hit5) (upCost.drop 0) 5 55450640 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 29) 3 47888480 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 29) 2 33916599 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 28) 3 47888480 0 = false := by
  change scan (hit5) (13971881 :: downCost.drop 29) 3 47888480 0 = false
  exact scan_reassemble (hit5) 13971881 (downCost.drop 29) 3 47888480 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 28) 2 33938518 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 27) 3 47888480 0 = false := by
  change scan (hit5) (13949962 :: downCost.drop 28) 3 47888480 0 = false
  exact scan_reassemble (hit5) 13949962 (downCost.drop 28) 3 47888480 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 27) 2 33950962 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 26) 3 47888480 0 = false := by
  change scan (hit5) (13937518 :: downCost.drop 27) 3 47888480 0 = false
  exact scan_reassemble (hit5) 13937518 (downCost.drop 27) 3 47888480 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 26) 2 33994928 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 25) 3 47888480 0 = false := by
  change scan (hit5) (13893552 :: downCost.drop 26) 3 47888480 0 = false
  exact scan_reassemble (hit5) 13893552 (downCost.drop 26) 3 47888480 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 25) 2 34030379 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 24) 3 47888480 0 = false := by
  change scan (hit5) (13858101 :: downCost.drop 25) 3 47888480 0 = false
  exact scan_reassemble (hit5) 13858101 (downCost.drop 25) 3 47888480 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 24) 2 34094062 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 23) 3 47888480 0 = false := by
  change scan (hit5) (13794418 :: downCost.drop 24) 3 47888480 0 = false
  exact scan_reassemble (hit5) 13794418 (downCost.drop 24) 3 47888480 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 23) 2 34201508 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 22) 3 47888480 0 = false := by
  change scan (hit5) (13686972 :: downCost.drop 23) 3 47888480 0 = false
  exact scan_reassemble (hit5) 13686972 (downCost.drop 23) 3 47888480 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 22) 2 34266221 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 21) 3 47888480 0 = false := by
  change scan (hit5) (13622259 :: downCost.drop 22) 3 47888480 0 = false
  exact scan_reassemble (hit5) 13622259 (downCost.drop 22) 3 47888480 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 21) 2 34301598 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 20) 3 47888480 0 = false := by
  change scan (hit5) (13586882 :: downCost.drop 21) 3 47888480 0 = false
  exact scan_reassemble (hit5) 13586882 (downCost.drop 21) 3 47888480 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 20) 2 34378801 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 19) 3 47888480 0 = false := by
  change scan (hit5) (13509679 :: downCost.drop 20) 3 47888480 0 = false
  exact scan_reassemble (hit5) 13509679 (downCost.drop 20) 3 47888480 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 19) 2 34420795 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 18) 3 47888480 0 = false := by
  change scan (hit5) (13467685 :: downCost.drop 19) 3 47888480 0 = false
  exact scan_reassemble (hit5) 13467685 (downCost.drop 19) 3 47888480 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 18) 2 34512000 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 17) 3 47888480 0 = false := by
  change scan (hit5) (13376480 :: downCost.drop 18) 3 47888480 0 = false
  exact scan_reassemble (hit5) 13376480 (downCost.drop 18) 3 47888480 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 17) 2 34916572 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 16) 3 47888480 0 = false := by
  change scan (hit5) (12971908 :: downCost.drop 17) 3 47888480 0 = false
  exact scan_reassemble (hit5) 12971908 (downCost.drop 17) 3 47888480 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 16) 2 35059719 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 15) 3 47888480 0 = false := by
  change scan (hit5) (12828761 :: downCost.drop 16) 3 47888480 0 = false
  exact scan_reassemble (hit5) 12828761 (downCost.drop 16) 3 47888480 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 15) 2 35300450 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 14) 3 47888480 0 = false := by
  change scan (hit5) (12588030 :: downCost.drop 15) 3 47888480 0 = false
  exact scan_reassemble (hit5) 12588030 (downCost.drop 15) 3 47888480 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 14) 2 35388057 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 13) 3 47888480 0 = false := by
  change scan (hit5) (12500423 :: downCost.drop 14) 3 47888480 0 = false
  exact scan_reassemble (hit5) 12500423 (downCost.drop 14) 3 47888480 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 13) 2 35886321 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 12) 3 47888480 0 = false := by
  change scan (hit5) (12002159 :: downCost.drop 13) 3 47888480 0 = false
  exact scan_reassemble (hit5) 12002159 (downCost.drop 13) 3 47888480 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 12) 2 35998826 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 11) 3 47888480 0 = false := by
  change scan (hit5) (11889654 :: downCost.drop 12) 3 47888480 0 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 12) 3 47888480 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 11) 2 36364191 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 10) 3 47888480 0 = false := by
  change scan (hit5) (11524289 :: downCost.drop 11) 3 47888480 0 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 11) 3 47888480 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 10) 2 36773935 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 9) 3 47888480 0 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 3 47888480 0 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 3 47888480 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 10) 2 37073454 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 10) 1 25958909 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 9) 2 37073454 10815026 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 37073454 10815026 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 37073454 10815026
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 8) 3 47888480 0 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 3 47888480 0 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 3 47888480 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 10) 2 37564907 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 10) 1 26450362 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 9) 2 37564907 10323573 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 37564907 10323573 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 37564907 10323573
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 9) 1 26749881 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 8) 2 37564907 10323573 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 37564907 10323573 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 37564907 10323573
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 7) 3 47888480 0 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 3 47888480 0 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 3 47888480 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 10) 2 38110243 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 10) 1 26995698 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 9) 2 38110243 9778237 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 38110243 9778237 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 38110243 9778237
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 9) 1 27295217 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 8) 2 38110243 9778237 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 38110243 9778237 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 38110243 9778237
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 8) 1 27786670 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 7) 2 38110243 9778237 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 38110243 9778237 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 38110243 9778237
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 6) 3 47888480 0 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 3 47888480 0 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 3 47888480 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 10) 2 38304649 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 10) 1 27190104 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 9) 2 38304649 9583831 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 38304649 9583831 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 38304649 9583831
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 9) 1 27489623 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 8) 2 38304649 9583831 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 38304649 9583831 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 38304649 9583831
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 8) 1 27981076 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 7) 2 38304649 9583831 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 38304649 9583831 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 38304649 9583831
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 7) 1 28526412 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 6) 2 38304649 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 2 38304649 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 2 38304649 9583831
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 5) 3 47888480 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 6) 3 47888480 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 6) 3 47888480 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 10) 2 39377900 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 10) 1 28263355 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 9) 2 39377900 8510580 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 39377900 8510580 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 39377900 8510580
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 9) 1 28562874 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 8) 2 39377900 8510580 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 39377900 8510580 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 39377900 8510580
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 8) 1 29054327 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 7) 2 39377900 8510580 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 39377900 8510580 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 39377900 8510580
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 7) 1 29599663 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 6) 2 39377900 8510580 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 2 39377900 8510580 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 2 39377900 8510580
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 6) 1 29794069 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 5) 2 39377900 8510580 = false := by
  change scan (hit5) (9583831 :: downCost.drop 6) 2 39377900 8510580 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 6) 2 39377900 8510580
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 4) 3 47888480 0 = false := by
  change scan (hit5) (8510580 :: downCost.drop 5) 3 47888480 0 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 5) 3 47888480 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 10) 2 39613836 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 10) 1 28499291 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 9) 2 39613836 8274644 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 39613836 8274644 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 39613836 8274644
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 9) 1 28798810 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 8) 2 39613836 8274644 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 39613836 8274644 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 39613836 8274644
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 8) 1 29290263 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 7) 2 39613836 8274644 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 39613836 8274644 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 39613836 8274644
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 7) 1 29835599 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 6) 2 39613836 8274644 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 2 39613836 8274644 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 2 39613836 8274644
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 6) 1 30030005 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 5) 2 39613836 8274644 = false := by
  change scan (hit5) (9583831 :: downCost.drop 6) 2 39613836 8274644 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 6) 2 39613836 8274644
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 5) 1 31103256 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 4) 2 39613836 8274644 = false := by
  change scan (hit5) (8510580 :: downCost.drop 5) 2 39613836 8274644 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 5) 2 39613836 8274644
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 3) 3 47888480 0 = false := by
  change scan (hit5) (8274644 :: downCost.drop 4) 3 47888480 0 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 4) 3 47888480 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 10) 2 40108213 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 10) 1 28993668 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 9) 2 40108213 7780267 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 40108213 7780267 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 40108213 7780267
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 9) 1 29293187 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 8) 2 40108213 7780267 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 40108213 7780267 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 40108213 7780267
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 8) 1 29784640 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 7) 2 40108213 7780267 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 40108213 7780267 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 40108213 7780267
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 7) 1 30329976 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 6) 2 40108213 7780267 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 2 40108213 7780267 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 2 40108213 7780267
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 6) 1 30524382 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 5) 2 40108213 7780267 = false := by
  change scan (hit5) (9583831 :: downCost.drop 6) 2 40108213 7780267 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 6) 2 40108213 7780267
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 5) 1 31597633 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 4) 2 40108213 7780267 = false := by
  change scan (hit5) (8510580 :: downCost.drop 5) 2 40108213 7780267 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 5) 2 40108213 7780267
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 4) 1 31833569 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 3) 2 40108213 7780267 = false := by
  change scan (hit5) (8274644 :: downCost.drop 4) 2 40108213 7780267 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 4) 2 40108213 7780267
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 2) 3 47888480 0 = false := by
  change scan (hit5) (7780267 :: downCost.drop 3) 3 47888480 0 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 3) 3 47888480 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 10) 2 40366966 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 10) 1 29252421 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 9) 2 40366966 7521514 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 40366966 7521514 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 40366966 7521514
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 9) 1 29551940 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 8) 2 40366966 7521514 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 40366966 7521514 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 40366966 7521514
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 8) 1 30043393 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 7) 2 40366966 7521514 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 40366966 7521514 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 40366966 7521514
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 7) 1 30588729 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 6) 2 40366966 7521514 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 2 40366966 7521514 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 2 40366966 7521514
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 6) 1 30783135 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 5) 2 40366966 7521514 = false := by
  change scan (hit5) (9583831 :: downCost.drop 6) 2 40366966 7521514 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 6) 2 40366966 7521514
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 5) 1 31856386 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 4) 2 40366966 7521514 = false := by
  change scan (hit5) (8510580 :: downCost.drop 5) 2 40366966 7521514 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 5) 2 40366966 7521514
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 4) 1 32092322 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 3) 2 40366966 7521514 = false := by
  change scan (hit5) (8274644 :: downCost.drop 4) 2 40366966 7521514 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 4) 2 40366966 7521514
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 3) 1 32586699 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 2) 2 40366966 7521514 = false := by
  change scan (hit5) (7780267 :: downCost.drop 3) 2 40366966 7521514 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 3) 2 40366966 7521514
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 1) 3 47888480 0 = false := by
  change scan (hit5) (7521514 :: downCost.drop 2) 3 47888480 0 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 2) 3 47888480 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 10) 2 42091467 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 10) 1 30976922 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 9) 2 42091467 5797013 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 42091467 5797013 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 42091467 5797013
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 9) 1 31276441 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 8) 2 42091467 5797013 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 42091467 5797013 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 42091467 5797013
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 8) 1 31767894 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 7) 2 42091467 5797013 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 42091467 5797013 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 42091467 5797013
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 7) 1 32313230 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 6) 2 42091467 5797013 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 2 42091467 5797013 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 2 42091467 5797013
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 6) 1 32507636 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 5) 2 42091467 5797013 = false := by
  change scan (hit5) (9583831 :: downCost.drop 6) 2 42091467 5797013 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 6) 2 42091467 5797013
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 5) 1 33580887 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 4) 2 42091467 5797013 = false := by
  change scan (hit5) (8510580 :: downCost.drop 5) 2 42091467 5797013 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 5) 2 42091467 5797013
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 4) 1 33816823 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 3) 2 42091467 5797013 = false := by
  change scan (hit5) (8274644 :: downCost.drop 4) 2 42091467 5797013 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 4) 2 42091467 5797013
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 3) 1 34311200 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 2) 2 42091467 5797013 = false := by
  change scan (hit5) (7780267 :: downCost.drop 3) 2 42091467 5797013 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 3) 2 42091467 5797013
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 2) 1 34569953 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 1) 2 42091467 5797013 = false := by
  change scan (hit5) (7521514 :: downCost.drop 2) 2 42091467 5797013 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 2) 2 42091467 5797013
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 47888480 0 = false := by
  change scan (hit5) (5797013 :: downCost.drop 1) 3 47888480 0 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 1) 3 47888480 0
    (by decide) (by decide) down5Chunk128 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 144333890 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 144333890 76549434 3 5 21098794 28660954 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 := SparseExchangePoints.answer
