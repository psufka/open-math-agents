import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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


private def downCost : List ℕ := [3751788,5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 143113647+77769677 := by decide +kernel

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
private def hit3 (q : ℕ) : Bool := (if q < 27253947 then (if q < 17127943 then (if q < 13159441 then (if q < 11293130 then (if q < 10545595 then (if q < 10039458 then (if q < 9670944 then (if q < 9658969 then (if q < 9634196 then (q == 9579518) else (if q < 9654195 then (q == 9634196) else (q == 9654195))) else (if q < 9666506 then (q == 9658969) else (if q < 9670033 then (q == 9666506) else (q == 9670033)))) else (if q < 9927815 then (if q < 9810997 then (q == 9670944) else (if q < 9858050 then (q == 9810997) else (q == 9858050))) else (if q < 9941715 then (q == 9927815) else (if q < 9996008 then (q == 9941715) else (q == 9996008))))) else (if q < 10311478 then (if q < 10141526 then (if q < 10077363 then (q == 10039458) else (if q < 10092124 then (q == 10077363) else (q == 10092124))) else (if q < 10258344 then (q == 10141526) else (if q < 10276444 then (q == 10258344) else (q == 10276444)))) else (if q < 10336704 then (if q < 10327053 then (q == 10311478) else (if q < 10328227 then (q == 10327053) else (q == 10328227))) else (if q < 10420180 then (if q < 10369989 then (q == 10336704) else (q == 10369989)) else (if q < 10436929 then (q == 10420180) else (q == 10436929)))))) else (if q < 10956759 then (if q < 10733472 then (if q < 10642007 then (if q < 10558532 then (q == 10545595) else (if q < 10626230 then (q == 10558532) else (q == 10626230))) else (if q < 10675350 then (q == 10642007) else (if q < 10678894 then (q == 10675350) else (q == 10678894)))) else (if q < 10876124 then (if q < 10749096 then (q == 10733472) else (if q < 10774322 then (q == 10749096) else (q == 10774322))) else (if q < 10932553 then (if q < 10924076 then (q == 10876124) else (q == 10924076)) else (if q < 10949302 then (q == 10932553) else (q == 10949302))))) else (if q < 11084239 then (if q < 11008396 then (if q < 10984336 then (q == 10956759) else (if q < 11006950 then (q == 10984336) else (q == 11006950))) else (if q < 11059013 then (q == 11008396) else (if q < 11075762 then (q == 11059013) else (q == 11075762)))) else (if q < 11102112 then (if q < 11084399 then (q == 11084239) else (if q < 11093038 then (q == 11084399) else (q == 11093038))) else (if q < 11144659 then (if q < 11118861 then (q == 11102112) else (q == 11118861)) else (if q < 11239505 then (q == 11144659) else (q == 11239505))))))) else (if q < 12427318 then (if q < 11915379 then (if q < 11716298 then (if q < 11401607 then (if q < 11308968 then (q == 11293130) else (if q < 11373765 then (q == 11308968) else (q == 11373765))) else (if q < 11461867 then (q == 11401607) else (if q < 11699549 then (q == 11461867) else (q == 11699549)))) else (if q < 11753842 then (if q < 11731871 then (q == 11716298) else (if q < 11740508 then (q == 11731871) else (q == 11740508))) else (if q < 11892194 then (if q < 11774970 then (q == 11753842) else (q == 11774970)) else (if q < 11894806 then (q == 11892194) else (q == 11894806))))) else (if q < 12096787 then (if q < 12006449 then (if q < 11950413 then (q == 11915379) else (if q < 11975639 then (q == 11950413) else (q == 11975639))) else (if q < 12057716 then (q == 12006449) else (if q < 12059115 then (q == 12057716) else (q == 12059115)))) else (if q < 12209402 then (if q < 12123267 then (q == 12096787) else (if q < 12157047 then (q == 12123267) else (q == 12157047))) else (if q < 12280942 then (if q < 12225335 then (q == 12209402) else (q == 12225335)) else (if q < 12372407 then (q == 12280942) else (q == 12372407)))))) else (if q < 12752896 then (if q < 12615821 then (if q < 12523679 then (if q < 12487578 then (q == 12427318) else (if q < 12506930 then (q == 12487578) else (q == 12506930))) else (if q < 12532156 then (q == 12523679) else (if q < 12571488 then (q == 12532156) else (q == 12571488)))) else (if q < 12683559 then (if q < 12642341 then (q == 12615821) else (if q < 12645885 then (q == 12642341) else (q == 12645885))) else (if q < 12723174 then (if q < 12697948 then (q == 12683559) else (q == 12697948)) else (if q < 12741047 then (q == 12723174) else (q == 12741047))))) else (if q < 12904582 then (if q < 12814902 then (if q < 12766230 then (q == 12752896) else (if q < 12806425 then (q == 12766230) else (q == 12806425))) else (if q < 12831651 then (q == 12814902) else (if q < 12866685 then (q == 12831651) else (q == 12866685)))) else (if q < 12975387 then (if q < 12904584 then (q == 12904582) else (if q < 12907194 then (q == 12904584) else (q == 12907194))) else (if q < 13014088 then (if q < 12997339 then (q == 12975387) else (q == 12997339)) else (if q < 13083427 then (q == 13014088) else (q == 13083427)))))))) else (if q < 15102646 then (if q < 14171091 then (if q < 13614220 then (if q < 13340111 then (if q < 13235113 then (if q < 13179788 then (q == 13159441) else (if q < 13219701 then (q == 13179788) else (q == 13219701))) else (if q < 13237723 then (q == 13235113) else (if q < 13339668 then (q == 13237723) else (q == 13339668)))) else (if q < 13462534 then (if q < 13392777 then (q == 13340111) else (if q < 13431094 then (q == 13392777) else (q == 13431094))) else (if q < 13487760 then (q == 13462534) else (if q < 13491354 then (q == 13487760) else (q == 13491354))))) else (if q < 13832299 then (if q < 13657319 then (if q < 13622857 then (q == 13614220) else (if q < 13654729 then (q == 13622857) else (q == 13654729))) else (if q < 13670197 then (q == 13657319) else (if q < 13815550 then (q == 13670197) else (q == 13815550)))) else (if q < 14087203 then (if q < 13967236 then (q == 13832299) else (if q < 14063778 then (q == 13967236) else (q == 14063778))) else (if q < 14124038 then (if q < 14090258 then (q == 14087203) else (q == 14090258)) else (if q < 14145865 then (q == 14124038) else (q == 14145865)))))) else (if q < 14683030 then (if q < 14405165 then (if q < 14254756 then (if q < 14180596 then (q == 14171091) else (if q < 14240856 then (q == 14180596) else (q == 14240856))) else (if q < 14352499 then (q == 14254756) else (if q < 14352501 then (q == 14352499) else (q == 14352501)))) else (if q < 14589485 then (if q < 14453837 then (q == 14405165) else (if q < 14564259 then (q == 14453837) else (q == 14564259))) else (if q < 14635245 then (if q < 14624519 then (q == 14589485) else (q == 14624519)) else (if q < 14636274 then (q == 14635245) else (q == 14636274))))) else (if q < 14871573 then (if q < 14798376 then (if q < 14719887 then (q == 14683030) else (if q < 14733221 then (q == 14719887) else (q == 14733221))) else (if q < 14836705 then (q == 14798376) else (if q < 14858636 then (q == 14836705) else (q == 14858636)))) else (if q < 14965776 then (if q < 14879011 then (q == 14871573) else (if q < 14939271 then (q == 14879011) else (q == 14939271))) else (if q < 15062137 then (if q < 14988391 then (q == 14965776) else (q == 14988391)) else (if q < 15100036 then (q == 15062137) else (q == 15100036))))))) else (if q < 16319490 then (if q < 15686806 then (if q < 15380691 then (if q < 15237117 then (if q < 15220368 then (q == 15102646) else (if q < 15222017 then (q == 15220368) else (q == 15222017))) else (if q < 15245594 then (q == 15237117) else (if q < 15372054 then (q == 15245594) else (q == 15372054)))) else (if q < 15454485 then (if q < 15397440 then (q == 15380691) else (if q < 15415153 then (q == 15397440) else (q == 15415153))) else (if q < 15552546 then (if q < 15535120 then (q == 15454485) else (q == 15535120)) else (if q < 15606171 then (q == 15552546) else (q == 15606171))))) else (if q < 16114427 then (if q < 15969552 then (if q < 15697899 then (q == 15686806) else (if q < 15714648 then (q == 15697899) else (q == 15714648))) else (if q < 16012590 then (q == 15969552) else (if q < 16053549 then (q == 16012590) else (q == 16053549)))) else (if q < 16207847 then (if q < 16147587 then (q == 16114427) else (if q < 16203194 then (q == 16147587) else (q == 16203194))) else (if q < 16228420 then (if q < 16211671 then (q == 16207847) else (q == 16211671)) else (if q < 16263454 then (q == 16228420) else (q == 16263454)))))) else (if q < 16859303 then (if q < 16436308 then (if q < 16393079 then (if q < 16370757 then (q == 16319490) else (if q < 16372156 then (q == 16370757) else (q == 16372156))) else (if q < 16409828 then (q == 16393079) else (if q < 16409830 then (q == 16409828) else (q == 16409830)))) else (if q < 16723610 then (if q < 16602236 then (q == 16436308) else (if q < 16719054 then (q == 16602236) else (q == 16719054))) else (if q < 16803696 then (if q < 16740359 then (q == 16723610) else (q == 16740359)) else (if q < 16819971 then (q == 16803696) else (q == 16819971))))) else (if q < 17010989 then (if q < 16955382 then (if q < 16861962 then (q == 16859303) else (if q < 16884529 then (q == 16861962) else (q == 16884529))) else (if q < 16979851 then (q == 16955382) else (if q < 16996600 then (q == 16979851) else (q == 16996600)))) else (if q < 17065937 then (if q < 17019626 then (q == 17010989) else (if q < 17054088 then (q == 17019626) else (q == 17054088))) else (if q < 17102717 then (if q < 17065939 then (q == 17065937) else (q == 17065939)) else (if q < 17119466 then (q == 17102717) else (q == 17119466))))))))) else (if q < 21888741 then (if q < 19366321 then (if q < 18376819 then (if q < 17727386 then (if q < 17336834 then (if q < 17217625 then (if q < 17157365 then (q == 17127943) else (if q < 17159975 then (q == 17157365) else (q == 17159975))) else (if q < 17220235 then (q == 17217625) else (if q < 17310380 then (q == 17220235) else (q == 17310380)))) else (if q < 17472482 then (if q < 17396468 then (q == 17336834) else (if q < 17417469 then (q == 17396468) else (q == 17417469))) else (if q < 17592449 then (q == 17472482) else (if q < 17652709 then (q == 17592449) else (q == 17652709))))) else (if q < 17967770 then (if q < 17813474 then (if q < 17744135 then (q == 17727386) else (if q < 17775575 then (q == 17744135) else (q == 17775575))) else (if q < 17816084 then (q == 17813474) else (if q < 17935898 then (q == 17816084) else (q == 17935898)))) else (if q < 18198236 then (if q < 18032014 then (q == 17967770) else (if q < 18128591 then (q == 18032014) else (q == 18128591))) else (if q < 18360070 then (if q < 18309879 then (q == 18198236) else (q == 18309879)) else (if q < 18362545 then (q == 18360070) else (q == 18362545)))))) else (if q < 18945771 then (if q < 18605282 then (if q < 18458906 then (if q < 18400244 then (q == 18376819) else (if q < 18403299 then (q == 18400244) else (q == 18403299))) else (if q < 18476888 then (q == 18458906) else (if q < 18493637 then (q == 18476888) else (q == 18493637)))) else (if q < 18686045 then (if q < 18618786 then (q == 18605282) else (if q < 18665542 then (q == 18618786) else (q == 18665542))) else (if q < 18766878 then (if q < 18741652 then (q == 18686045) else (q == 18741652)) else (if q < 18877300 then (q == 18766878) else (q == 18877300))))) else (if q < 19111417 then (if q < 18949315 then (if q < 18948286 then (q == 18945771) else (if q < 18948288 then (q == 18948286) else (q == 18948288))) else (if q < 19032928 then (q == 18949315) else (if q < 19094668 then (q == 19032928) else (q == 19094668)))) else (if q < 19192052 then (if q < 19149746 then (q == 19111417) else (if q < 19175303 then (q == 19149746) else (q == 19175303))) else (if q < 19261391 then (if q < 19210624 then (q == 19192052) else (q == 19210624)) else (if q < 19278817 then (q == 19261391) else (q == 19278817))))))) else (if q < 20706122 then (if q < 20010940 then (if q < 19693732 then (if q < 19474798 then (if q < 19413077 then (q == 19366321) else (if q < 19415687 then (q == 19413077) else (q == 19415687))) else (if q < 19533409 then (q == 19474798) else (if q < 19535058 then (q == 19533409) else (q == 19535058)))) else (if q < 19767526 then (if q < 19695823 then (q == 19693732) else (if q < 19698433 then (q == 19695823) else (q == 19698433))) else (if q < 19958159 then (if q < 19848161 then (q == 19767526) else (q == 19848161)) else (if q < 19999005 then (q == 19958159) else (q == 19999005))))) else (if q < 20427468 then (if q < 20282593 then (if q < 20115823 then (q == 20010940) else (if q < 20130907 then (q == 20115823) else (q == 20130907))) else (if q < 20367208 then (q == 20282593) else (if q < 20393688 then (q == 20367208) else (q == 20393688)))) else (if q < 20499486 then (if q < 20443879 then (q == 20427468) else (if q < 20460628 then (q == 20443879) else (q == 20460628))) else (if q < 20524712 then (if q < 20516235 then (q == 20499486) else (q == 20516235)) else (if q < 20706120 then (q == 20524712) else (q == 20706120)))))) else (if q < 21232632 then (if q < 21032095 then (if q < 20844474 then (if q < 20722871 then (q == 20706122) else (if q < 20814238 then (q == 20722871) else (q == 20814238))) else (if q < 20915277 then (q == 20844474) else (if q < 21023317 then (q == 20915277) else (q == 21023317)))) else (if q < 21143740 then (if q < 21036651 then (q == 21032095) else (if q < 21116737 then (q == 21036651) else (q == 21116737))) else (if q < 21175003 then (if q < 21172344 then (q == 21143740) else (q == 21172344)) else (if q < 21177615 then (q == 21175003) else (q == 21177615))))) else (if q < 21415758 then (if q < 21332667 then (if q < 21292892 then (q == 21232632) else (if q < 21318720 then (q == 21292892) else (q == 21318720))) else (if q < 21378980 then (q == 21332667) else (if q < 21406076 then (q == 21378980) else (q == 21406076)))) else (if q < 21470406 then (if q < 21453657 then (q == 21415758) else (if q < 21456267 then (q == 21453657) else (q == 21456267))) else (if q < 21649875 then (if q < 21473016 then (q == 21470406) else (q == 21473016)) else (if q < 21730510 then (q == 21649875) else (q == 21730510)))))))) else (if q < 24443948 then (if q < 23092592 then (if q < 22622920 then (if q < 22129125 then (if q < 22040427 then (if q < 21905490 then (q == 21888741) else (if q < 21925150 then (q == 21905490) else (q == 21925150))) else (if q < 22082814 then (q == 22040427) else (if q < 22126515 then (q == 22082814) else (q == 22126515)))) else (if q < 22345057 then (if q < 22292391 then (q == 22129125) else (if q < 22345055 then (q == 22292391) else (q == 22345055))) else (if q < 22451017 then (q == 22345057) else (if q < 22511277 then (q == 22451017) else (q == 22511277))))) else (if q < 22905666 then (if q < 22789929 then (if q < 22673111 then (q == 22622920) else (if q < 22675586 then (q == 22673111) else (q == 22675586))) else (if q < 22871567 then (q == 22789929) else (if q < 22901574 then (q == 22871567) else (q == 22901574)))) else (if q < 22931827 then (if q < 22918323 then (q == 22905666) else (if q < 22928283 then (q == 22918323) else (q == 22928283))) else (if q < 23039926 then (if q < 22999086 then (q == 22931827) else (q == 22999086)) else (if q < 23054693 then (q == 23039926) else (q == 23054693)))))) else (if q < 23679362 then (if q < 23373067 then (if q < 23201069 then (if q < 23095202 then (q == 23092592) else (if q < 23107126 then (q == 23095202) else (q == 23107126))) else (if q < 23258812 then (q == 23201069) else (if q < 23261329 then (q == 23258812) else (q == 23261329)))) else (if q < 23488344 then (if q < 23407709 then (q == 23373067) else (if q < 23463405 then (q == 23407709) else (q == 23463405))) else (if q < 23527676 then (if q < 23523665 then (q == 23488344) else (q == 23523665)) else (if q < 23574432 then (q == 23527676) else (q == 23574432))))) else (if q < 24011474 then (if q < 23857178 then (if q < 23771090 then (q == 23679362) else (if q < 23787839 then (q == 23771090) else (q == 23787839))) else (if q < 23940671 then (q == 23857178) else (if q < 24008864 then (q == 23940671) else (q == 24008864)))) else (if q < 24312046 then (if q < 24119514 then (q == 24011474) else (if q < 24271200 then (q == 24119514) else (q == 24271200))) else (if q < 24376200 then (if q < 24349720 then (q == 24312046) else (q == 24349720)) else (if q < 24428864 then (q == 24376200) else (q == 24428864))))))) else (if q < 25766698 then (if q < 25127279 then (if q < 24812527 then (if q < 24680249 then (if q < 24540509 then (q == 24443948) else (if q < 24663500 then (q == 24540509) else (q == 24663500))) else (if q < 24706729 then (q == 24680249) else (if q < 24756920 then (q == 24706729) else (q == 24756920)))) else (if q < 25005829 then (if q < 24958903 then (q == 24812527) else (if q < 24989475 then (q == 24958903) else (q == 24989475))) else (if q < 25097255 then (if q < 25019163 then (q == 25005829) else (q == 25019163)) else (if q < 25123735 then (q == 25097255) else (q == 25123735))))) else (if q < 25456781 then (if q < 25388588 then (if q < 25157515 then (q == 25127279) else (if q < 25336358 then (q == 25157515) else (q == 25336358))) else (if q < 25410025 then (q == 25388588) else (if q < 25430396 then (q == 25410025) else (q == 25430396)))) else (if q < 25615012 then (if q < 25490656 then (q == 25456781) else (if q < 25545673 then (q == 25490656) else (q == 25545673))) else (if q < 25719117 then (if q < 25631761 then (q == 25615012) else (q == 25631761)) else (if q < 25753364 then (q == 25719117) else (q == 25753364)))))) else (if q < 26605432 then (if q < 26201782 then (if q < 26001863 then (if q < 25769308 then (q == 25766698) else (if q < 25907662 then (q == 25769308) else (q == 25907662))) else (if q < 26086505 then (q == 26001863) else (if q < 26136123 then (q == 26086505) else (q == 26136123)))) else (if q < 26395855 then (if q < 26238191 then (q == 26201782) else (if q < 26302435 then (q == 26238191) else (q == 26302435))) else (if q < 26545172 then (if q < 26433529 then (q == 26395855) else (q == 26433529)) else (if q < 26597838 then (q == 26545172) else (q == 26597838))))) else (if q < 27167859 then (if q < 26764058 then (if q < 26658098 then (q == 26605432) else (if q < 26747309 then (q == 26658098) else (q == 26747309))) else (if q < 26888178 then (q == 26764058) else (if q < 27089638 then (q == 26888178) else (q == 27089638)))) else (if q < 27201281 then (if q < 27181064 then (q == 27167859) else (if q < 27184608 then (q == 27181064) else (q == 27184608))) else (if q < 27218707 then (if q < 27214615 then (q == 27201281) else (q == 27214615)) else (if q < 27241324 then (q == 27218707) else (q == 27241324)))))))))) else (if q < 38533448 then (if q < 32506493 then (if q < 29984375 then (if q < 28646012 then (if q < 27776446 then (if q < 27445917 then (if q < 27405633 then (if q < 27352967 then (q == 27253947) else (if q < 27355579 then (q == 27352967) else (q == 27355579))) else (if q < 27408243 then (q == 27405633) else (if q < 27420167 then (q == 27408243) else (q == 27420167)))) else (if q < 27635713 then (if q < 27497361 then (q == 27445917) else (if q < 27514110 then (q == 27497361) else (q == 27514110))) else (if q < 27686108 then (q == 27635713) else (if q < 27759697 then (q == 27686108) else (q == 27759697))))) else (if q < 28103114 then (if q < 27968854 then (if q < 27837173 then (q == 27776446) else (if q < 27840717 then (q == 27837173) else (q == 27840717))) else (if q < 28084131 then (q == 27968854) else (if q < 28102026 then (q == 28084131) else (q == 28102026)))) else (if q < 28253712 then (if q < 28170219 then (q == 28103114) else (if q < 28193452 then (q == 28170219) else (q == 28193452))) else (if q < 28432555 then (if q < 28386244 then (q == 28253712) else (q == 28386244)) else (if q < 28628981 then (q == 28432555) else (q == 28628981)))))) else (if q < 29318870 then (if q < 28976541 then (if q < 28849561 then (if q < 28662761 then (q == 28646012) else (if q < 28689241 then (q == 28662761) else (q == 28689241))) else (if q < 28853550 then (q == 28849561) else (if q < 28971987 then (q == 28853550) else (q == 28971987)))) else (if q < 29258610 then (if q < 29083630 then (q == 28976541) else (if q < 29136296 then (q == 29083630) else (q == 29136296))) else (if q < 29285090 then (if q < 29271944 then (q == 29258610) else (q == 29271944)) else (if q < 29302516 then (q == 29285090) else (q == 29302516))))) else (if q < 29641369 then (if q < 29410296 then (if q < 29393547 then (q == 29318870) else (if q < 29398632 then (q == 29393547) else (q == 29398632))) else (if q < 29412908 then (q == 29410296) else (if q < 29436776 then (q == 29412908) else (q == 29436776)))) else (if q < 29723066 then (if q < 29701629 then (q == 29641369) else (if q < 29719522 then (q == 29701629) else (q == 29719522))) else (if q < 29743437 then (if q < 29726688 then (q == 29723066) else (q == 29726688)) else (if q < 29928053 then (q == 29743437) else (q == 29928053))))))) else (if q < 31402679 then (if q < 30746570 then (if q < 30297478 then (if q < 30160443 then (if q < 30066405 then (q == 29984375) else (if q < 30069017 then (q == 30066405) else (q == 30069017))) else (if q < 30220703 then (q == 30160443) else (if q < 30284947 then (q == 30220703) else (q == 30284947)))) else (if q < 30449164 then (if q < 30314904 then (q == 30297478) else (if q < 30399546 then (q == 30314904) else (q == 30399546))) else (if q < 30729821 then (if q < 30615476 then (q == 30449164) else (q == 30615476)) else (if q < 30731910 then (q == 30729821) else (q == 30731910))))) else (if q < 31032482 then (if q < 30858213 then (if q < 30816552 then (q == 30746570) else (if q < 30841464 then (q == 30816552) else (q == 30841464))) else (if q < 30894130 then (q == 30858213) else (if q < 30910879 then (q == 30894130) else (q == 30910879)))) else (if q < 31167439 then (if q < 31060350 then (q == 31032482) else (if q < 31140959 then (q == 31060350) else (q == 31140959))) else (if q < 31342419 then (if q < 31201219 then (q == 31167439) else (q == 31201219)) else (if q < 31365623 then (q == 31342419) else (q == 31365623)))))) else (if q < 31951366 then (if q < 31608360 then (if q < 31494105 then (if q < 31477356 then (q == 31402679) else (if q < 31480900 then (q == 31477356) else (q == 31480900))) else (if q < 31514322 then (q == 31494105) else (if q < 31566988 then (q == 31514322) else (q == 31566988)))) else (if q < 31758958 then (if q < 31668620 then (q == 31608360) else (if q < 31742209 then (q == 31668620) else (q == 31742209))) else (if q < 31810402 then (if q < 31797068 then (q == 31758958) else (q == 31797068)) else (if q < 31948754 then (q == 31810402) else (q == 31948754))))) else (if q < 32281895 then (if q < 32179827 then (if q < 32072738 then (q == 31951366) else (if q < 32150214 then (q == 32072738) else (q == 32150214))) else (if q < 32211092 then (q == 32179827) else (if q < 32264469 then (q == 32211092) else (q == 32264469)))) else (if q < 32415067 then (if q < 32354807 then (q == 32281895) else (if q < 32368756 then (q == 32354807) else (q == 32368756))) else (if q < 32480399 then (if q < 32416155 then (q == 32415067) else (q == 32416155)) else (if q < 32489744 then (q == 32480399) else (q == 32489744)))))))) else (if q < 35454000 then (if q < 34032563 then (if q < 33396671 then (if q < 32959053 then (if q < 32898793 then (if q < 32698901 then (q == 32506493) else (if q < 32699285 then (q == 32698901) else (q == 32699285))) else (if q < 32925273 then (q == 32898793) else (if q < 32942022 then (q == 32925273) else (q == 32942022)))) else (if q < 33224768 then (if q < 33116291 then (q == 32959053) else (if q < 33162602 then (q == 33116291) else (q == 33162602))) else (if q < 33285028 then (q == 33224768) else (if q < 33381144 then (q == 33285028) else (q == 33381144))))) else (if q < 33706588 then (if q < 33571651 then (if q < 33449337 then (q == 33396671) else (if q < 33554902 then (q == 33449337) else (q == 33554902))) else (if q < 33598131 then (q == 33571651) else (if q < 33659009 then (q == 33598131) else (q == 33659009)))) else (if q < 33725949 then (if q < 33709200 then (q == 33706588) else (if q < 33711673 then (q == 33709200) else (q == 33711673))) else (if q < 33937661 then (if q < 33880877 then (q == 33725949) else (q == 33880877)) else (if q < 33954410 then (q == 33937661) else (q == 33954410)))))) else (if q < 34597988 then (if q < 34321798 then (if q < 34146818 then (if q < 34039729 then (q == 34032563) else (if q < 34128679 then (q == 34039729) else (q == 34128679))) else (if q < 34237156 then (q == 34146818) else (if q < 34297416 then (q == 34237156) else (q == 34297416)))) else (if q < 34456735 then (if q < 34382058 then (q == 34321798) else (if q < 34406544 then (q == 34382058) else (q == 34406544))) else (if q < 34537728 then (if q < 34473484 then (q == 34456735) else (q == 34473484)) else (if q < 34564208 then (q == 34537728) else (q == 34564208))))) else (if q < 35129593 then (if q < 34982602 then (if q < 34610519 then (q == 34597988) else (if q < 34893265 then (q == 34610519) else (q == 34893265))) else (if q < 35042862 then (q == 34982602) else (if q < 35044951 then (q == 35042862) else (q == 35044951)))) else (if q < 35207171 then (if q < 35154505 then (q == 35129593) else (if q < 35193837 then (q == 35154505) else (q == 35193837))) else (if q < 35348135 then (if q < 35345523 then (q == 35207171) else (q == 35345523)) else (if q < 35437251 then (q == 35348135) else (q == 35437251))))))) else (if q < 36802785 then (if q < 36110109 then (if q < 35716338 then (if q < 35638711 then (if q < 35480480 then (q == 35454000) else (if q < 35576596 then (q == 35480480) else (q == 35576596))) else (if q < 35655460 then (q == 35638711) else (if q < 35678664 then (q == 35655460) else (q == 35678664)))) else (if q < 35921401 then (if q < 35790397 then (q == 35716338) else (if q < 35904652 then (q == 35790397) else (q == 35904652))) else (if q < 36055250 then (if q < 35994990 then (q == 35921401) else (q == 35994990)) else (if q < 36095670 then (q == 36055250) else (q == 36095670))))) else (if q < 36524133 then (if q < 36372447 then (if q < 36204147 then (q == 36110109) else (if q < 36264407 then (q == 36204147) else (q == 36264407))) else (if q < 36463873 then (q == 36372447) else (if q < 36492868 then (q == 36463873) else (q == 36492868)))) else (if q < 36651099 then (if q < 36577510 then (q == 36524133) else (if q < 36621537 then (q == 36577510) else (q == 36621537))) else (if q < 36681797 then (if q < 36667848 then (q == 36651099) else (q == 36667848)) else (if q < 36793440 then (q == 36681797) else (q == 36793440)))))) else (if q < 37694185 then (if q < 37238314 then (if q < 37076186 then (if q < 36860256 then (q == 36802785) else (if q < 37011942 then (q == 36860256) else (q == 37011942))) else (if q < 37119982 then (q == 37076186) else (if q < 37211834 then (q == 37119982) else (q == 37211834)))) else (if q < 37521060 then (if q < 37277646 then (q == 37238314) else (if q < 37429332 then (q == 37277646) else (q == 37429332))) else (if q < 37543587 then (if q < 37537809 then (q == 37521060) else (q == 37537809)) else (if q < 37633925 then (q == 37543587) else (q == 37633925))))) else (if q < 38193918 then (if q < 37961981 then (if q < 37867943 then (q == 37694185) else (if q < 37911790 then (q == 37867943) else (q == 37911790))) else (if q < 37972050 then (q == 37961981) else (if q < 38022241 then (q == 37972050) else (q == 38022241)))) else (if q < 38290034 then (if q < 38250702 then (q == 38193918) else (if q < 38254796 then (q == 38250702) else (q == 38254796))) else (if q < 38441720 then (if q < 38389056 then (q == 38290034) else (q == 38389056)) else (if q < 38459859 then (q == 38441720) else (q == 38459859))))))))) else (if q < 46863452 then (if q < 42224831 then (if q < 40308031 then (if q < 39206306 then (if q < 38769776 then (if q < 38618090 then (if q < 38550197 then (q == 38533448) else (if q < 38567899 then (q == 38550197) else (q == 38567899))) else (if q < 38634839 then (q == 38618090) else (if q < 38719585 then (q == 38634839) else (q == 38719585)))) else (if q < 38877249 then (if q < 38834020 then (q == 38769776) else (if q < 38850769 then (q == 38834020) else (q == 38850769))) else (if q < 39002331 then (q == 38877249) else (if q < 39159995 then (q == 39002331) else (q == 39159995))))) else (if q < 39889637 then (if q < 39600916 then (if q < 39295643 then (q == 39206306) else (if q < 39506878 then (q == 39295643) else (q == 39506878))) else (if q < 39661176 then (q == 39600916) else (if q < 39750292 then (q == 39661176) else (q == 39750292)))) else (if q < 40029379 then (if q < 39951752 then (q == 39889637) else (if q < 40012630 then (q == 39951752) else (q == 40012630))) else (if q < 40217693 then (if q < 40172383 then (q == 40029379) else (q == 40172383)) else (if q < 40257025 then (q == 40217693) else (q == 40257025)))))) else (if q < 41102494 then (if q < 40625228 then (if q < 40450248 then (if q < 40408711 then (q == 40308031) else (if q < 40446385 then (q == 40408711) else (q == 40446385))) else (if q < 40500439 then (q == 40450248) else (if q < 40517188 then (q == 40500439) else (q == 40517188)))) else (if q < 40776914 then (if q < 40685488 then (q == 40625228) else (if q < 40760165 then (q == 40685488) else (q == 40760165))) else (if q < 40934578 then (if q < 40917829 then (q == 40776914) else (q == 40917829)) else (if q < 40964140 then (q == 40934578) else (q == 40964140))))) else (if q < 41834101 then (if q < 41433023 then (if q < 41173297 then (q == 41102494) else (if q < 41389227 then (q == 41173297) else (q == 41389227))) else (if q < 41590687 then (q == 41433023) else (if q < 41651565 then (q == 41590687) else (q == 41651565)))) else (if q < 41930217 then (if q < 41856628 then (q == 41834101) else (if q < 41894302 then (q == 41856628) else (q == 41894302))) else (if q < 42139374 then (if q < 41946966 then (q == 41930217) else (q == 41946966)) else (if q < 42208082 then (q == 42139374) else (q == 42208082))))))) else (if q < 44607740 then (if q < 43147061 then (if q < 42603075 then (if q < 42507577 then (if q < 42275022 then (q == 42224831) else (if q < 42399100 then (q == 42275022) else (q == 42399100))) else (if q < 42550411 then (q == 42507577) else (if q < 42567837 then (q == 42550411) else (q == 42567837)))) else (if q < 42846489 then (if q < 42641837 then (q == 42603075) else (if q < 42702097 then (q == 42641837) else (q == 42702097))) else (if q < 42931131 then (if q < 42880940 then (q == 42846489) else (q == 42880940)) else (if q < 42984843 then (q == 42931131) else (q == 42984843))))) else (if q < 43897208 then (if q < 43315372 then (if q < 43163686 then (q == 43147061) else (if q < 43297946 then (q == 43163686) else (q == 43297946))) else (if q < 43473036 then (q == 43315372) else (if q < 43847017 then (q == 43473036) else (q == 43847017)))) else (if q < 44325671 then (if q < 43913957 then (q == 43897208) else (if q < 44265411 then (q == 43913957) else (q == 44265411))) else (if q < 44485424 then (if q < 44432760 then (q == 44325671) else (q == 44432760)) else (if q < 44570066 then (q == 44485424) else (q == 44570066)))))) else (if q < 45964606 then (if q < 44938269 then (if q < 44763289 then (if q < 44742677 then (q == 44607740) else (if q < 44759426 then (q == 44742677) else (q == 44759426))) else (if q < 44813480 then (q == 44763289) else (if q < 44921520 then (q == 44813480) else (q == 44921520)))) else (if q < 45230870 then (if q < 45073206 then (q == 44938269) else (if q < 45180295 then (q == 45073206) else (q == 45180295))) else (if q < 45415535 then (if q < 45355275 then (q == 45230870) else (q == 45355275)) else (if q < 45904346 then (q == 45415535) else (q == 45904346))))) else (if q < 46490089 then (if q < 46243258 then (if q < 46190594 then (q == 45964606) else (if q < 46207343 then (q == 46190594) else (q == 46207343))) else (if q < 46381612 then (q == 46243258) else (if q < 46452415 then (q == 46381612) else (q == 46452415)))) else (if q < 46712141 then (if q < 46521123 then (q == 46490089) else (if q < 46560455 then (q == 46521123) else (q == 46560455))) else (if q < 46803869 then (if q < 46803192 then (q == 46712141) else (q == 46803192)) else (if q < 46820618 then (q == 46803869) else (q == 46820618)))))))) else (if q < 52560964 then (if q < 49651567 then (if q < 48247923 then (if q < 47476727 then (if q < 47146198 then (if q < 46938129 then (q == 46863452) else (if q < 46954878 then (q == 46938129) else (q == 46954878))) else (if q < 47237624 then (q == 47146198) else (if q < 47297884 then (q == 47237624) else (q == 47297884)))) else (if q < 47893733 then (if q < 47610987 then (q == 47476727) else (if q < 47829529 then (q == 47610987) else (q == 47829529))) else (if q < 48160058 then (q == 47893733) else (if q < 48210249 then (q == 48160058) else (q == 48210249))))) else (if q < 48904032 then (if q < 48578452 then (if q < 48442804 then (q == 48247923) else (if q < 48577064 then (q == 48442804) else (q == 48577064))) else (if q < 48685541 then (q == 48578452) else (if q < 48745801 then (q == 48685541) else (q == 48745801)))) else (if q < 49055718 then (if q < 48920781 then (q == 48904032) else (if q < 48995458 then (q == 48920781) else (q == 48995458))) else (if q < 49341650 then (if q < 49234561 then (q == 49055718) else (q == 49234561)) else (if q < 49493336 then (q == 49341650) else (q == 49493336)))))) else (if q < 51099484 then (if q < 50503635 then (if q < 50200638 then (if q < 49668316 then (q == 49651567) else (if q < 49886858 then (q == 49668316) else (q == 49886858))) else (if q < 50217387 then (q == 50200638) else (if q < 50443375 then (q == 50217387) else (q == 50443375)))) else (if q < 50694653 then (if q < 50542967 then (q == 50503635) else (if q < 50634393 then (q == 50542967) else (q == 50634393))) else (if q < 50803130 then (if q < 50786381 then (q == 50694653) else (q == 50786381)) else (if q < 50873496 then (q == 50803130) else (q == 50873496))))) else (if q < 51459239 then (if q < 51251170 then (if q < 51116233 then (q == 51099484) else (if q < 51116910 then (q == 51116233) else (q == 51116910))) else (if q < 51290502 then (q == 51251170) else (if q < 51398979 then (q == 51290502) else (q == 51398979)))) else (if q < 52082310 then (if q < 51533916 then (q == 51459239) else (if q < 51550665 then (q == 51533916) else (q == 51550665))) else (if q < 52206774 then (if q < 52142570 then (q == 52082310) else (q == 52142570)) else (if q < 52425316 then (q == 52206774) else (q == 52425316))))))) else (if q < 55712020 then (if q < 54199899 then (if q < 53156813 then (if q < 52890105 then (if q < 52738419 then (q == 52560964) else (if q < 52755845 then (q == 52738419) else (q == 52755845))) else (if q < 52981833 then (q == 52890105) else (if q < 52998582 then (q == 52981833) else (q == 52998582)))) else (if q < 53308499 then (if q < 53172851 then (q == 53156813) else (if q < 53217073 then (q == 53172851) else (q == 53217073))) else (if q < 53964608 then (if q < 53654691 then (q == 53308499) else (q == 53654691)) else (if q < 54183150 then (q == 53964608) else (q == 54183150))))) else (if q < 54930685 then (if q < 54756416 then (if q < 54513679 then (q == 54199899) else (if q < 54620768 then (q == 54513679) else (q == 54620768))) else (if q < 54795748 then (q == 54756416) else (if q < 54856008 then (q == 54795748) else (q == 54856008)))) else (if q < 55099422 then (if q < 54947434 then (q == 54930685) else (if q < 55039162 then (q == 54947434) else (q == 55039162))) else (if q < 55603543 then (if q < 55412525 then (q == 55099422) else (q == 55412525)) else (if q < 55695271 then (q == 55603543) else (q == 55695271)))))) else (if q < 58933809 then (if q < 57051460 then (if q < 56395351 then (if q < 55846957 then (q == 55712020) else (if q < 56378602 then (q == 55846957) else (q == 56378602))) else (if q < 56678097 then (q == 56395351) else (if q < 56738357 then (q == 56678097) else (q == 56738357)))) else (if q < 57469854 then (if q < 57294874 then (q == 57051460) else (if q < 57334206 then (q == 57294874) else (q == 57334206))) else (if q < 58435931 then (if q < 57485892 then (q == 57469854) else (q == 57485892)) else (if q < 58496191 then (q == 58435931) else (q == 58496191))))) else (if q < 60691643 then (if q < 59243726 then (if q < 59092040 then (q == 58933809) else (if q < 59108789 then (q == 59092040) else (q == 59108789))) else (if q < 59352203 then (q == 59243726) else (if q < 60008312 then (q == 59352203) else (q == 60008312)))) else (if q < 61647247 then (if q < 60974389 then (q == 60691643) else (if q < 60991138 then (q == 60974389) else (q == 60991138))) else (if q < 63405081 then (if q < 62748972 then (q == 61647247) else (q == 62748972)) else (if q < 65287430 then (q == 63405081) else (q == 65287430)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up3 : scan (rejectedDemand queries 143113647 9548801 hit3) (upCost.drop 0) 3 68220876 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk0 : scan hit3 (downCost.drop 11) 2 65287430 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk1 : scan hit3 (downCost.drop 11) 1 54172885 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk2 : scan hit3 (downCost.drop 10) 2 65287430 0 = false := by
  change scan hit3 (11114545 :: downCost.drop 11) 2 65287430 0 = false
  exact scan_reassemble hit3 11114545 (downCost.drop 11) 2 65287430 0
    (by decide) (by decide) down3Chunk0 down3Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk3 : scan hit3 (downCost.drop 10) 1 54472404 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk4 : scan hit3 (downCost.drop 9) 2 65287430 0 = false := by
  change scan hit3 (10815026 :: downCost.drop 10) 2 65287430 0 = false
  exact scan_reassemble hit3 10815026 (downCost.drop 10) 2 65287430 0
    (by decide) (by decide) down3Chunk2 down3Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk5 : scan hit3 (downCost.drop 9) 1 54963857 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk6 : scan hit3 (downCost.drop 8) 2 65287430 0 = false := by
  change scan hit3 (10323573 :: downCost.drop 9) 2 65287430 0 = false
  exact scan_reassemble hit3 10323573 (downCost.drop 9) 2 65287430 0
    (by decide) (by decide) down3Chunk4 down3Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk7 : scan hit3 (downCost.drop 8) 1 55509193 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk8 : scan hit3 (downCost.drop 7) 2 65287430 0 = false := by
  change scan hit3 (9778237 :: downCost.drop 8) 2 65287430 0 = false
  exact scan_reassemble hit3 9778237 (downCost.drop 8) 2 65287430 0
    (by decide) (by decide) down3Chunk6 down3Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk9 : scan hit3 (downCost.drop 7) 1 55703599 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk10 : scan hit3 (downCost.drop 6) 2 65287430 0 = false := by
  change scan hit3 (9583831 :: downCost.drop 7) 2 65287430 0 = false
  exact scan_reassemble hit3 9583831 (downCost.drop 7) 2 65287430 0
    (by decide) (by decide) down3Chunk8 down3Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk11 : scan hit3 (downCost.drop 6) 1 56776850 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk12 : scan hit3 (downCost.drop 5) 2 65287430 0 = false := by
  change scan hit3 (8510580 :: downCost.drop 6) 2 65287430 0 = false
  exact scan_reassemble hit3 8510580 (downCost.drop 6) 2 65287430 0
    (by decide) (by decide) down3Chunk10 down3Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk13 : scan hit3 (downCost.drop 5) 1 57012786 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk14 : scan hit3 (downCost.drop 4) 2 65287430 0 = false := by
  change scan hit3 (8274644 :: downCost.drop 5) 2 65287430 0 = false
  exact scan_reassemble hit3 8274644 (downCost.drop 5) 2 65287430 0
    (by decide) (by decide) down3Chunk12 down3Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk15 : scan hit3 (downCost.drop 4) 1 57507163 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk16 : scan hit3 (downCost.drop 3) 2 65287430 0 = false := by
  change scan hit3 (7780267 :: downCost.drop 4) 2 65287430 0 = false
  exact scan_reassemble hit3 7780267 (downCost.drop 4) 2 65287430 0
    (by decide) (by decide) down3Chunk14 down3Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk17 : scan hit3 (downCost.drop 3) 1 57765916 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk18 : scan hit3 (downCost.drop 2) 2 65287430 0 = false := by
  change scan hit3 (7521514 :: downCost.drop 3) 2 65287430 0 = false
  exact scan_reassemble hit3 7521514 (downCost.drop 3) 2 65287430 0
    (by decide) (by decide) down3Chunk16 down3Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk19 : scan hit3 (downCost.drop 2) 1 59490417 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk20 : scan hit3 (downCost.drop 1) 2 65287430 0 = false := by
  change scan hit3 (5797013 :: downCost.drop 2) 2 65287430 0 = false
  exact scan_reassemble hit3 5797013 (downCost.drop 2) 2 65287430 0
    (by decide) (by decide) down3Chunk18 down3Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk21 : scan hit3 (downCost.drop 1) 1 61535642 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3 : scan hit3 (downCost.drop 0) 2 65287430 0 = false := by
  change scan hit3 (3751788 :: downCost.drop 1) 2 65287430 0 = false
  exact scan_reassemble hit3 3751788 (downCost.drop 1) 2 65287430 0
    (by decide) (by decide) down3Chunk20 down3Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=3) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 143113647 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 143113647 77769677 2 3 9548801 12482247 downCost upCost queries hit3 downOrder upOrder qBound
  · exact floor ([3751788,5797013] : List ℕ).toFinset downCost.toFinset 2 5797013 9548801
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=3 := by omega
  exact row3 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := SparseExchangePoints.answer
