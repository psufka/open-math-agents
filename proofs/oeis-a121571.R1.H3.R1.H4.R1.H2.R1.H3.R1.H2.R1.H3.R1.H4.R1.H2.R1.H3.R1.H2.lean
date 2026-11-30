import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def hit4 (q : ℕ) : Bool := (if q < 21081459 then (if q < 13324761 then (if q < 10302623 then (if q < 8834024 then (if q < 8081373 then (if q < 7674830 then (if q < 7528719 then (if q < 7454248 then (if q < 7428862 then (if q < 7412587 then (q == 7386067) else (if q < 7416131 then (q == 7412587) else (q == 7416131))) else (if q < 7437499 then (q == 7428862) else (if q < 7453805 then (q == 7437499) else (q == 7453805)))) else (if q < 7493420 then (if q < 7468194 then (q == 7454248) else (if q < 7490165 then (q == 7468194) else (q == 7490165))) else (if q < 7506914 then (q == 7493420) else (if q < 7511293 then (q == 7506914) else (q == 7511293))))) else (if q < 7605491 then (if q < 7585148 then (if q < 7536476 then (q == 7528719) else (if q < 7576671 then (q == 7536476) else (q == 7576671))) else (if q < 7588742 then (q == 7585148) else (if q < 7601897 then (q == 7588742) else (q == 7601897)))) else (if q < 7636931 then (if q < 7609354 then (q == 7605491) else (if q < 7628517 then (q == 7609354) else (q == 7628517))) else (if q < 7662979 then (if q < 7659545 then (q == 7636931) else (q == 7659545)) else (if q < 7674828 then (q == 7662979) else (q == 7674828)))))) else (if q < 7829126 then (if q < 7745633 then (if q < 7728357 then (if q < 7677440 then (q == 7674830) else (if q < 7711608 then (q == 7677440) else (q == 7711608))) else (if q < 7736834 then (q == 7728357) else (if q < 7736994 then (q == 7736834) else (q == 7736994)))) else (if q < 7768866 then (if q < 7754707 then (q == 7745633) else (if q < 7767585 then (q == 7754707) else (q == 7767585))) else (if q < 7784334 then (if q < 7771456 then (q == 7768866) else (q == 7771456)) else (if q < 7797254 then (q == 7784334) else (q == 7797254))))) else (if q < 7961658 then (if q < 7929687 then (if q < 7893370 then (q == 7829126) else (if q < 7919271 then (q == 7893370) else (q == 7919271))) else (if q < 7945725 then (q == 7929687) else (if q < 7961563 then (q == 7945725) else (q == 7961563)))) else (if q < 8007969 then (if q < 7989947 then (q == 7961658) else (if q < 8005359 then (q == 7989947) else (q == 8005359))) else (if q < 8069398 then (if q < 8026360 then (q == 8007969) else (q == 8026360)) else (if q < 8076935 then (q == 8069398) else (q == 8076935))))))) else (if q < 8428964 then (if q < 8264655 then (if q < 8221426 then (if q < 8171235 then (if q < 8110357 then (q == 8081373) else (if q < 8163023 then (q == 8110357) else (q == 8163023))) else (if q < 8201340 then (q == 8171235) else (if q < 8204395 then (q == 8201340) else (q == 8204395)))) else (if q < 8238175 then (if q < 8223899 then (q == 8221426) else (if q < 8223901 then (q == 8223899) else (q == 8223901))) else (if q < 8260002 then (q == 8238175) else (if q < 8261600 then (q == 8260002) else (q == 8261600))))) else (if q < 8354993 then (if q < 8320262 then (if q < 8268479 then (q == 8264655) else (if q < 8285228 then (q == 8268479) else (q == 8285228))) else (if q < 8338244 then (q == 8320262) else (if q < 8352144 then (q == 8338244) else (q == 8352144)))) else (if q < 8393103 then (if q < 8368893 then (q == 8354993) else (if q < 8384466 then (q == 8368893) else (q == 8384466))) else (if q < 8424975 then (if q < 8406437 then (q == 8393103) else (q == 8406437)) else (if q < 8427565 then (q == 8424975) else (q == 8427565)))))) else (if q < 8659044 then (if q < 8544789 then (if q < 8466638 then (if q < 8449887 then (q == 8428964) else (if q < 8466636 then (q == 8449887) else (q == 8466636))) else (if q < 8502553 then (q == 8466638) else (if q < 8519302 then (q == 8502553) else (q == 8519302)))) else (if q < 8567974 then (if q < 8547401 then (q == 8544789) else (if q < 8551955 then (q == 8547401) else (q == 8551955))) else (if q < 8628234 then (if q < 8603008 then (q == 8567974) else (q == 8603008)) else (if q < 8640905 then (q == 8628234) else (q == 8640905))))) else (if q < 8750411 then (if q < 8737482 then (if q < 8668773 then (q == 8659044) else (if q < 8711710 then (q == 8668773) else (q == 8711710))) else (if q < 8738656 then (q == 8737482) else (if q < 8749382 then (q == 8738656) else (q == 8749382)))) else (if q < 8797167 then (if q < 8775862 then (q == 8750411) else (if q < 8780418 then (q == 8775862) else (q == 8780418))) else (if q < 8809642 then (if q < 8807127 then (q == 8797167) else (q == 8807127)) else (if q < 8810671 then (q == 8809642) else (q == 8810671)))))))) else (if q < 9405491 then (if q < 9089323 then (if q < 8971436 then (if q < 8918770 then (if q < 8877930 then (if q < 8847358 then (q == 8834024) else (if q < 8860504 then (q == 8847358) else (q == 8860504))) else (if q < 8894284 then (q == 8877930) else (if q < 8916111 then (q == 8894284) else (q == 8916111)))) else (if q < 8950842 then (if q < 8933537 then (q == 8918770) else (if q < 8941337 then (q == 8933537) else (q == 8941337))) else (if q < 8956024 then (q == 8950842) else (if q < 8968961 then (q == 8956024) else (q == 8968961))))) else (if q < 9025002 then (if q < 8985710 then (if q < 8972773 then (q == 8971436) else (if q < 8974046 then (q == 8972773) else (q == 8974046))) else (if q < 9011102 then (q == 8985710) else (if q < 9012190 then (q == 9011102) else (q == 9012190)))) else (if q < 9067797 then (if q < 9036659 then (q == 9025002) else (if q < 9053408 then (q == 9036659) else (q == 9053408))) else (if q < 9079913 then (if q < 9076434 then (q == 9067797) else (q == 9076434)) else (if q < 9085779 then (q == 9079913) else (q == 9085779)))))) else (if q < 9274433 then (if q < 9175411 then (if q < 9122747 then (if q < 9102528 then (q == 9089323) else (if q < 9122745 then (q == 9102528) else (q == 9122745))) else (if q < 9140173 then (q == 9122747) else (if q < 9159525 then (q == 9140173) else (q == 9159525)))) else (if q < 9214173 then (if q < 9176274 then (q == 9175411) else (if q < 9184751 then (q == 9176274) else (q == 9184751))) else (if q < 9224083 then (if q < 9216783 then (q == 9214173) else (q == 9216783)) else (if q < 9227677 then (q == 9224083) else (q == 9227677))))) else (if q < 9336154 then (if q < 9294936 then (if q < 9277043 then (q == 9274433) else (if q < 9286553 then (q == 9277043) else (q == 9286553))) else (if q < 9298480 then (q == 9294936) else (if q < 9334505 then (q == 9298480) else (q == 9334505)))) else (if q < 9367188 then (if q < 9350543 then (q == 9336154) else (if q < 9359731 then (q == 9350543) else (q == 9359731))) else (if q < 9393642 then (if q < 9375769 then (q == 9367188) else (q == 9375769)) else (if q < 9394765 then (q == 9393642) else (q == 9394765))))))) else (if q < 9800943 then (if q < 9568622 then (if q < 9503467 then (if q < 9453276 then (if q < 9406520 then (q == 9405491) else (if q < 9418825 then (q == 9406520) else (q == 9418825))) else (if q < 9486191 then (q == 9453276) else (if q < 9494828 then (q == 9486191) else (q == 9494828)))) else (if q < 9557177 then (if q < 9529290 then (q == 9503467) else (if q < 9555088 then (q == 9529290) else (q == 9555088))) else (if q < 9558206 then (if q < 9557179 then (q == 9557177) else (q == 9557179)) else (if q < 9559789 then (q == 9558206) else (q == 9559789))))) else (if q < 9703559 then (if q < 9649257 then (if q < 9628882 then (q == 9568622) else (if q < 9641819 then (q == 9628882) else (q == 9641819))) else (if q < 9649934 then (q == 9649257) else (if q < 9666683 then (q == 9649934) else (q == 9666683)))) else (if q < 9720308 then (if q < 9709517 then (q == 9703559) else (if q < 9719397 then (q == 9709517) else (q == 9719397))) else (if q < 9758637 then (if q < 9736022 then (q == 9720308) else (q == 9736022)) else (if q < 9784194 then (q == 9758637) else (q == 9784194)))))) else (if q < 10024578 then (if q < 9872296 then (if q < 9832383 then (if q < 9812036 then (q == 9800943) else (if q < 9819515 then (q == 9812036) else (q == 9819515))) else (if q < 9860361 then (q == 9832383) else (if q < 9870282 then (q == 9860361) else (q == 9870282)))) else (if q < 9890318 then (if q < 9872892 then (q == 9872296) else (if q < 9887708 then (q == 9872892) else (q == 9887708))) else (if q < 9992263 then (if q < 9977179 then (q == 9890318) else (q == 9977179)) else (if q < 9992706 then (q == 9992263) else (q == 9992706))))) else (if q < 10143949 then (if q < 10088822 then (if q < 10045372 then (q == 10024578) else (if q < 10083689 then (q == 10045372) else (q == 10083689))) else (if q < 10126727 then (q == 10088822) else (if q < 10142300 then (q == 10126727) else (q == 10142300)))) else (if q < 10185399 then (if q < 10150937 then (q == 10143949) else (if q < 10167686 then (q == 10150937) else (q == 10167686))) else (if q < 10228564 then (if q < 10190890 then (q == 10185399) else (q == 10190890)) else (if q < 10255044 then (q == 10228564) else (q == 10255044))))))))) else (if q < 11750540 then (if q < 11006123 then (if q < 10635764 then (if q < 10419353 then (if q < 10325808 then (if q < 10307708 then (if q < 10305235 then (q == 10302623) else (if q < 10307324 then (q == 10305235) else (q == 10307324))) else (if q < 10321984 then (q == 10307708) else (if q < 10322792 then (q == 10321984) else (q == 10322792)))) else (if q < 10377591 then (if q < 10360842 then (q == 10325808) else (if q < 10376417 then (q == 10360842) else (q == 10376417))) else (if q < 10386068 then (q == 10377591) else (if q < 10416878 then (q == 10386068) else (q == 10416878))))) else (if q < 10486293 then (if q < 10468145 then (if q < 10433627 then (q == 10419353) else (if q < 10457052 then (q == 10433627) else (q == 10457052))) else (if q < 10469544 then (q == 10468145) else (if q < 10484894 then (q == 10469544) else (q == 10484894)))) else (if q < 10550445 then (if q < 10507216 then (q == 10486293) else (if q < 10533696 then (q == 10507216) else (q == 10533696))) else (if q < 10607896 then (if q < 10567476 then (q == 10550445) else (q == 10567476)) else (if q < 10619831 then (q == 10607896) else (q == 10619831)))))) else (if q < 10884673 then (if q < 10742853 then (if q < 10716373 then (if q < 10675594 then (q == 10635764) else (if q < 10691371 then (q == 10675594) else (q == 10691371))) else (if q < 10724714 then (q == 10716373) else (if q < 10739798 then (q == 10724714) else (q == 10739798)))) else (if q < 10798460 then (if q < 10776633 then (q == 10742853) else (if q < 10782836 then (q == 10776633) else (q == 10782836))) else (if q < 10833191 then (if q < 10823686 then (q == 10798460) else (q == 10823686)) else (if q < 10837747 then (q == 10833191) else (q == 10837747))))) else (if q < 10976099 then (if q < 10917833 then (if q < 10893451 then (q == 10884673) else (if q < 10898007 then (q == 10893451) else (q == 10898007))) else (if q < 10934108 then (q == 10917833) else (if q < 10973440 then (q == 10934108) else (q == 10973440)))) else (if q < 10998666 then (if q < 10978093 then (q == 10976099) else (if q < 10981917 then (q == 10978093) else (q == 10981917))) else (if q < 11005094 then (if q < 11002579 then (q == 10998666) else (q == 11002579)) else (if q < 11005096 then (q == 11005094) else (q == 11005096))))))) else (if q < 11288869 then (if q < 11133763 then (if q < 11069519 then (if q < 11052770 then (if q < 11033700 then (q == 11006123) else (if q < 11036359 then (q == 11033700) else (q == 11036359))) else (if q < 11056314 then (q == 11052770) else (if q < 11057760 then (q == 11056314) else (q == 11057760)))) else (if q < 11108377 then (if q < 11089736 then (q == 11069519) else (if q < 11093988 then (q == 11089736) else (q == 11093988))) else (if q < 11125126 then (q == 11108377) else (if q < 11133603 then (q == 11125126) else (q == 11133603))))) else (if q < 11180076 then (if q < 11163325 then (if q < 11142402 then (q == 11133763) else (if q < 11151476 then (q == 11142402) else (q == 11151476))) else (if q < 11168225 then (q == 11163325) else (if q < 11180074 then (q == 11168225) else (q == 11180074)))) else (if q < 11216854 then (if q < 11194023 then (q == 11180076) else (if q < 11206554 then (q == 11194023) else (q == 11206554))) else (if q < 11267432 then (if q < 11242080 then (q == 11216854) else (q == 11242080)) else (if q < 11277114 then (q == 11267432) else (q == 11277114)))))) else (if q < 11493856 then (if q < 11335625 then (if q < 11317623 then (if q < 11315011 then (q == 11288869) else (if q < 11315013 then (q == 11315011) else (q == 11315013))) else (if q < 11331762 then (q == 11317623) else (if q < 11334372 then (q == 11331762) else (q == 11334372)))) else (if q < 11423129 then (if q < 11372482 then (q == 11335625) else (if q < 11385816 then (q == 11372482) else (q == 11385816))) else (if q < 11450971 then (if q < 11424517 then (q == 11423129) else (q == 11424517)) else (if q < 11489300 then (q == 11450971) else (q == 11489300))))) else (if q < 11591866 then (if q < 11524168 then (if q < 11510605 then (q == 11493856) else (if q < 11511231 then (q == 11510605) else (q == 11511231))) else (if q < 11531606 then (q == 11524168) else (if q < 11590217 then (q == 11531606) else (q == 11590217)))) else (if q < 11645542 then (if q < 11632208 then (q == 11591866) else (if q < 11640986 then (q == 11632208) else (q == 11640986))) else (if q < 11725628 then (if q < 11648152 then (q == 11645542) else (q == 11648152)) else (if q < 11750097 then (q == 11725628) else (q == 11750097)))))))) else (if q < 12581520 then (if q < 12065158 then (if q < 11898189 then (if q < 11789872 then (if q < 11766846 then (if q < 11752631 then (q == 11750540) else (if q < 11755241 then (q == 11752631) else (q == 11755241))) else (if q < 11781235 then (q == 11766846) else (if q < 11786506 then (q == 11781235) else (q == 11786506)))) else (if q < 11841523 then (if q < 11803206 then (q == 11789872) else (if q < 11824334 then (q == 11803206) else (q == 11824334))) else (if q < 11872963 then (q == 11841523) else (if q < 11889712 then (q == 11872963) else (q == 11889712))))) else (if q < 11987871 then (if q < 11930221 then (if q < 11901783 then (q == 11898189) else (if q < 11927611 then (q == 11901783) else (q == 11927611))) else (if q < 11941558 then (q == 11930221) else (if q < 11944170 then (q == 11941558) else (q == 11944170)))) else (if q < 12024649 then (if q < 11990481 then (q == 11987871) else (if q < 12014967 then (q == 11990481) else (q == 12014967))) else (if q < 12050035 then (if q < 12033286 then (q == 12024649) else (q == 12033286)) else (if q < 12055813 then (q == 12050035) else (q == 12055813)))))) else (if q < 12339401 then (if q < 12172631 then (if q < 12081907 then (if q < 12067748 then (q == 12065158) else (if q < 12080626 then (q == 12067748) else (q == 12080626))) else (if q < 12107080 then (q == 12081907) else (if q < 12146151 then (q == 12107080) else (q == 12146151)))) else (if q < 12242728 then (if q < 12187715 then (q == 12172631) else (if q < 12206411 then (q == 12187715) else (q == 12206411))) else (if q < 12274699 then (if q < 12258766 then (q == 12242728) else (q == 12258766)) else (if q < 12312373 then (q == 12274699) else (q == 12312373))))) else (if q < 12500687 then (if q < 12476682 then (if q < 12424016 then (q == 12339401) else (if q < 12474207 then (q == 12424016) else (q == 12474207))) else (if q < 12484276 then (q == 12476682) else (if q < 12497632 then (q == 12484276) else (q == 12497632)))) else (if q < 12534467 then (if q < 12514381 then (q == 12500687) else (if q < 12517436 then (q == 12514381) else (q == 12517436))) else (if q < 12556294 then (if q < 12536942 then (q == 12534467) else (q == 12536942)) else (if q < 12573043 then (q == 12556294) else (q == 12573043))))))) else (if q < 13024751 then (if q < 12802260 then (if q < 12732923 then (if q < 12665185 then (if q < 12591025 then (q == 12581520) else (if q < 12651285 then (q == 12591025) else (q == 12651285))) else (if q < 12691705 then (q == 12665185) else (if q < 12706144 then (q == 12691705) else (q == 12706144)))) else (if q < 12762930 then (if q < 12738016 then (q == 12732923) else (if q < 12762928 then (q == 12738016) else (q == 12762928))) else (if q < 12779679 then (if q < 12767022 then (q == 12762930) else (q == 12767022)) else (if q < 12800182 then (q == 12779679) else (q == 12800182))))) else (if q < 12901282 then (if q < 12860442 then (if q < 12815594 then (q == 12802260) else (if q < 12855789 then (q == 12815594) else (q == 12855789))) else (if q < 12864266 then (q == 12860442) else (if q < 12881015 then (q == 12864266) else (q == 12881015)))) else (if q < 12953948 then (if q < 12916049 then (q == 12901282) else (if q < 12953946 then (q == 12916049) else (q == 12953946))) else (if q < 12968482 then (if q < 12956558 then (q == 12953948) else (q == 12956558)) else (if q < 12972085 then (q == 12968482) else (q == 12972085)))))) else (if q < 13147065 then (if q < 13063452 then (if q < 13059908 then (if q < 13045674 then (q == 13024751) else (if q < 13046703 then (q == 13045674) else (q == 13046703))) else (if q < 13062423 then (q == 13059908) else (if q < 13062425 then (q == 13062423) else (q == 13062425)))) else (if q < 13093459 then (if q < 13080125 then (q == 13063452) else (if q < 13088903 then (q == 13080125) else (q == 13088903))) else (if q < 13130316 then (if q < 13120168 then (q == 13093459) else (q == 13120168)) else (if q < 13132791 then (q == 13130316) else (q == 13132791))))) else (if q < 13247134 then (if q < 13229152 then (if q < 13173545 then (q == 13147065) else (if q < 13208805 then (q == 13173545) else (q == 13208805))) else (if q < 13231811 then (q == 13229152) else (if q < 13234423 then (q == 13231811) else (q == 13234423)))) else (if q < 13282002 then (if q < 13263883 then (q == 13247134) else (if q < 13269065 then (q == 13263883) else (q == 13269065))) else (if q < 13287087 then (if q < 13284477 then (q == 13282002) else (q == 13284477)) else (if q < 13289440 then (q == 13287087) else (q == 13289440)))))))))) else (if q < 17042420 then (if q < 15129483 then (if q < 14136567 then (if q < 13672221 then (if q < 13510465 then (if q < 13392954 then (if q < 13376205 then (if q < 13349700 then (q == 13324761) else (if q < 13375528 then (q == 13349700) else (q == 13375528))) else (if q < 13389032 then (q == 13376205) else (if q < 13389475 then (q == 13389032) else (q == 13389475)))) else (if q < 13456291 then (if q < 13398820 then (q == 13392954) else (if q < 13435788 then (q == 13398820) else (q == 13435788))) else (if q < 13472566 then (q == 13456291) else (if q < 13480458 then (q == 13472566) else (q == 13480458))))) else (if q < 13537124 then (if q < 13514557 then (if q < 13511898 then (q == 13510465) else (if q < 13513075 then (q == 13511898) else (q == 13513075))) else (if q < 13527214 then (q == 13514557) else (if q < 13529824 then (q == 13527214) else (q == 13529824)))) else (if q < 13632446 then (if q < 13540718 then (q == 13537124) else (if q < 13607977 then (q == 13540718) else (q == 13607977))) else (if q < 13649195 then (if q < 13647546 then (q == 13632446) else (q == 13647546)) else (if q < 13663584 then (q == 13649195) else (q == 13663584)))))) else (if q < 13881663 then (if q < 13719561 then (if q < 13716017 then (if q < 13704093 then (q == 13672221) else (if q < 13706683 then (q == 13704093) else (q == 13706683))) else (if q < 13718532 then (q == 13716017) else (if q < 13718534 then (q == 13718532) else (q == 13718534)))) else (if q < 13812570 then (if q < 13807869 then (q == 13719561) else (if q < 13809960 then (q == 13807869) else (q == 13809960))) else (if q < 13870220 then (if q < 13864914 then (q == 13812570) else (q == 13864914)) else (if q < 13872830 then (q == 13870220) else (q == 13872830))))) else (if q < 14016600 then (if q < 13962975 then (if q < 13945549 then (q == 13881663) else (if q < 13962298 then (q == 13945549) else (q == 13962298))) else (if q < 13980870 then (q == 13962975) else (if q < 13981958 then (q == 13980870) else (q == 13981958)))) else (if q < 14097235 then (if q < 14049063 then (q == 14016600) else (if q < 14072296 then (q == 14049063) else (q == 14072296))) else (if q < 14125077 then (if q < 14113142 then (q == 14097235) else (q == 14113142)) else (if q < 14132556 then (q == 14125077) else (q == 14132556))))))) else (if q < 14673883 then (if q < 14401865 then (if q < 14245044 then (if q < 14183323 then (if q < 14139622 then (q == 14136567) else (if q < 14173402 then (q == 14139622) else (q == 14173402))) else (if q < 14185933 then (q == 14183323) else (if q < 14229960 then (q == 14185933) else (q == 14229960)))) else (if q < 14379981 then (if q < 14290220 then (q == 14245044) else (if q < 14305304 then (q == 14290220) else (q == 14305304))) else (if q < 14396730 then (q == 14379981) else (if q < 14401863 then (q == 14396730) else (q == 14401863))))) else (if q < 14541605 then (if q < 14468679 then (if q < 14463978 then (q == 14401865) else (if q < 14466069 then (q == 14463978) else (q == 14466069))) else (if q < 14507825 then (q == 14468679) else (if q < 14524856 then (q == 14507825) else (q == 14524856)))) else (if q < 14613623 then (if q < 14558016 then (q == 14541605) else (if q < 14568085 then (q == 14558016) else (q == 14568085))) else (if q < 14620365 then (if q < 14618276 then (q == 14613623) else (q == 14618276)) else (if q < 14638849 then (q == 14620365) else (q == 14638849)))))) else (if q < 14920937 then (if q < 14781186 then (if q < 14729919 then (if q < 14684609 then (q == 14673883) else (if q < 14728405 then (q == 14684609) else (q == 14728405))) else (if q < 14732394 then (q == 14729919) else (if q < 14769251 then (q == 14732394) else (q == 14769251)))) else (if q < 14820259 then (if q < 14782585 then (q == 14781186) else (if q < 14820257 then (q == 14782585) else (q == 14820257))) else (if q < 14850831 then (if q < 14846737 then (q == 14820259) else (q == 14846737)) else (if q < 14886069 then (q == 14850831) else (q == 14886069))))) else (if q < 15012665 then (if q < 14962474 then (if q < 14928375 then (q == 14920937) else (if q < 14958611 then (q == 14928375) else (q == 14958611))) else (if q < 14985091 then (q == 14962474) else (if q < 14988635 then (q == 14985091) else (q == 14988635)))) else (if q < 15037755 then (if q < 15015140 then (q == 15012665) else (if q < 15029414 then (q == 15015140) else (q == 15029414))) else (if q < 15055894 then (if q < 15052839 then (q == 15037755) else (q == 15052839)) else (if q < 15111501 then (q == 15055894) else (q == 15111501)))))))) else (if q < 15947861 then (if q < 15464517 then (if q < 15271381 then (if q < 15163934 then (if q < 15149400 then (if q < 15137454 then (q == 15129483) else (if q < 15146232 then (q == 15137454) else (q == 15146232))) else (if q < 15150788 then (q == 15149400) else (if q < 15152010 then (q == 15150788) else (q == 15152010)))) else (if q < 15230874 then (if q < 15197714 then (q == 15163934) else (if q < 15214125 then (q == 15197714) else (q == 15214125))) else (if q < 15257877 then (q == 15230874) else (if q < 15269732 then (q == 15257877) else (q == 15269732))))) else (if q < 15315620 then (if q < 15289140 then (if q < 15272391 then (q == 15271381) else (if q < 15286481 then (q == 15272391) else (q == 15286481))) else (if q < 15291752 then (q == 15289140) else (if q < 15294958 then (q == 15291752) else (q == 15294958)))) else (if q < 15407029 then (if q < 15318137 then (q == 15315620) else (if q < 15365811 then (q == 15318137) else (q == 15365811))) else (if q < 15430055 then (if q < 15421418 then (q == 15407029) else (q == 15421418)) else (if q < 15446804 then (q == 15430055) else (q == 15446804)))))) else (if q < 15628054 then (if q < 15567794 then (if q < 15493117 then (if q < 15476366 then (q == 15464517) else (if q < 15476368 then (q == 15476366) else (q == 15476368))) else (if q < 15520213 then (q == 15493117) else (if q < 15529895 then (q == 15520213) else (q == 15529895)))) else (if q < 15584484 then (if q < 15570404 then (q == 15567794) else (if q < 15580473 then (q == 15570404) else (q == 15580473))) else (if q < 15601910 then (if q < 15598366 then (q == 15584484) else (q == 15598366)) else (if q < 15614720 then (q == 15601910) else (q == 15614720))))) else (if q < 15802341 then (if q < 15736170 then (if q < 15630664 then (q == 15628054) else (if q < 15685523 then (q == 15630664) else (q == 15685523))) else (if q < 15747263 then (q == 15736170) else (if q < 15764012 then (q == 15747263) else (q == 15764012)))) else (if q < 15844647 then (if q < 15806897 then (q == 15802341) else (if q < 15827898 then (q == 15806897) else (q == 15827898))) else (if q < 15913986 then (if q < 15863219 then (q == 15844647) else (q == 15863219)) else (if q < 15945249 then (q == 15913986) else (q == 15945249))))))) else (if q < 16442443 then (if q < 16186004 then (if q < 16065672 then (if q < 16018916 then (if q < 15997479 then (q == 15947861) else (if q < 16002878 then (q == 15997479) else (q == 16002878))) else (if q < 16039287 then (q == 16018916) else (if q < 16063138 then (q == 16039287) else (q == 16063138)))) else (if q < 16102913 then (if q < 16068282 then (q == 16065672) else (if q < 16099547 then (q == 16068282) else (q == 16099547))) else (if q < 16163791 then (if q < 16154564 then (q == 16102913) else (q == 16154564)) else (if q < 16176322 then (q == 16163791) else (q == 16176322))))) else (if q < 16257211 then (if q < 16226513 then (if q < 16196951 then (q == 16186004) else (if q < 16223903 then (q == 16196951) else (q == 16223903))) else (if q < 16240652 then (q == 16226513) else (if q < 16243262 then (q == 16240652) else (q == 16243262)))) else (if q < 16368854 then (if q < 16328008 then (q == 16257211) else (if q < 16346327 then (q == 16328008) else (q == 16346327))) else (if q < 16406528 then (if q < 16378199 then (q == 16368854) else (q == 16378199)) else (if q < 16420121 then (q == 16406528) else (q == 16420121)))))) else (if q < 16772974 then (if q < 16610754 then (if q < 16485672 then (if q < 16459192 then (q == 16442443) else (if q < 16459194 then (q == 16459192) else (q == 16459194))) else (if q < 16500756 then (q == 16485672) else (if q < 16608665 then (q == 16500756) else (q == 16608665)))) else (if q < 16695396 then (if q < 16625414 then (q == 16610754) else (if q < 16651600 then (q == 16625414) else (q == 16651600))) else (if q < 16737057 then (if q < 16720308 then (q == 16695396) else (q == 16720308)) else (if q < 16768418 then (q == 16737057) else (q == 16768418))))) else (if q < 16869335 then (if q < 16810673 then (if q < 16787248 then (q == 16772974) else (if q < 16789723 then (q == 16787248) else (q == 16789723))) else (if q < 16813728 then (q == 16810673) else (if q < 16853060 then (q == 16813728) else (q == 16853060)))) else (if q < 17004746 then (if q < 16904066 then (q == 16869335) else (if q < 16911326 then (q == 16904066) else (q == 16911326))) else (if q < 17019803 then (if q < 17015711 then (q == 17004746) else (q == 17015711)) else (if q < 17029215 then (q == 17019803) else (q == 17029215))))))))) else (if q < 18871057 then (if q < 17824939 then (if q < 17372949 then (if q < 17168830 then (if q < 17096474 then (if q < 17062637 then (if q < 17045964 then (q == 17042420) else (if q < 17046283 then (q == 17045964) else (q == 17046283))) else (if q < 17075971 then (q == 17062637) else (if q < 17080063 then (q == 17075971) else (q == 17080063)))) else (if q < 17115303 then (if q < 17113223 then (q == 17096474) else (if q < 17115301 then (q == 17113223) else (q == 17115301))) else (if q < 17152081 then (q == 17115303) else (if q < 17154063 then (q == 17152081) else (q == 17154063))))) else (if q < 17266989 then (if q < 17209339 then (if q < 17177307 then (q == 17168830) else (if q < 17206729 then (q == 17177307) else (q == 17206729))) else (if q < 17214323 then (q == 17209339) else (if q < 17221263 then (q == 17214323) else (q == 17221263)))) else (if q < 17356200 then (if q < 17269599 then (q == 17266989) else (if q < 17281523 then (q == 17269599) else (q == 17281523))) else (if q < 17358717 then (if q < 17358715 then (q == 17356200) else (q == 17358715)) else (if q < 17359744 then (q == 17358717) else (q == 17359744)))))) else (if q < 17637802 then (if q < 17487204 then (if q < 17443357 then (if q < 17375466 then (q == 17372949) else (if q < 17393166 then (q == 17375466) else (q == 17393166))) else (if q < 17445832 then (q == 17443357) else (if q < 17466833 then (q == 17445832) else (q == 17466833)))) else (if q < 17547464 then (if q < 17497069 then (q == 17487204) else (if q < 17521846 then (q == 17497069) else (q == 17521846))) else (if q < 17602481 then (if q < 17560175 then (q == 17547464) else (q == 17560175)) else (if q < 17621053 then (q == 17602481) else (q == 17621053))))) else (if q < 17698529 then (if q < 17675912 then (if q < 17641813 then (q == 17637802) else (if q < 17671820 then (q == 17641813) else (q == 17671820))) else (if q < 17688569 then (q == 17675912) else (if q < 17689246 then (q == 17688569) else (q == 17689246)))) else (if q < 17776750 then (if q < 17702073 then (q == 17698529) else (if q < 17769332 then (q == 17702073) else (q == 17769332))) else (if q < 17810172 then (if q < 17793499 then (q == 17776750) else (q == 17793499)) else (if q < 17823506 then (q == 17810172) else (q == 17823506))))))) else (if q < 18293911 then (if q < 18029058 then (if q < 17885227 then (if q < 17830210 then (if q < 17826116 then (q == 17824939) else (if q < 17827598 then (q == 17826116) else (q == 17827598))) else (if q < 17862838 then (q == 17830210) else (if q < 17865448 then (q == 17862838) else (q == 17865448)))) else (if q < 17971315 then (if q < 17945487 then (q == 17885227) else (if q < 17964470 then (q == 17945487) else (q == 17964470))) else (if q < 17985262 then (q == 17971315) else (if q < 18017134 then (q == 17985262) else (q == 18017134))))) else (if q < 18123001 then (if q < 18058671 then (if q < 18031575 then (q == 18029058) else (if q < 18054808 then (q == 18031575) else (q == 18054808))) else (if q < 18106252 then (q == 18058671) else (if q < 18108862 then (q == 18106252) else (q == 18108862)))) else (if q < 18177955 then (if q < 18125611 then (q == 18123001) else (if q < 18143313 then (q == 18125611) else (q == 18143313))) else (if q < 18247600 then (if q < 18233651 then (q == 18177955) else (q == 18233651)) else (if q < 18258590 then (q == 18247600) else (q == 18258590)))))) else (if q < 18558085 then (if q < 18426183 then (if q < 18368588 then (if q < 18294999 then (q == 18293911) else (if q < 18359243 then (q == 18294999) else (q == 18359243))) else (if q < 18385337 then (q == 18368588) else (if q < 18409434 then (q == 18385337) else (q == 18409434)))) else (if q < 18490337 then (if q < 18449608 then (q == 18426183) else (if q < 18452663 then (q == 18449608) else (q == 18452663))) else (if q < 18541336 then (if q < 18526252 then (q == 18490337) else (q == 18526252)) else (if q < 18543001 then (q == 18541336) else (q == 18543001))))) else (if q < 18735409 then (if q < 18693022 then (if q < 18577745 then (q == 18558085) else (if q < 18654646 then (q == 18577745) else (q == 18654646))) else (if q < 18710917 then (q == 18693022) else (if q < 18714906 then (q == 18710917) else (q == 18714906)))) else (if q < 18781720 then (if q < 18777637 then (q == 18735409) else (if q < 18779110 then (q == 18777637) else (q == 18779110))) else (if q < 18820866 then (if q < 18804117 then (q == 18781720) else (q == 18804117)) else (if q < 18837897 then (q == 18820866) else (q == 18837897)))))))) else (if q < 19867501 then (if q < 19433746 then (if q < 19163872 then (if q < 19041446 then (if q < 18995135 then (if q < 18926664 then (q == 18871057) else (if q < 18944986 then (q == 18926664) else (q == 18944986))) else (if q < 18997650 then (q == 18995135) else (if q < 18997652 then (q == 18997650) else (q == 18997652)))) else (if q < 19119966 then (if q < 19082292 then (q == 19041446) else (if q < 19103612 then (q == 19082292) else (q == 19103612))) else (if q < 19133300 then (q == 19119966) else (if q < 19146446 then (q == 19133300) else (q == 19146446))))) else (if q < 19259988 then (if q < 19237872 then (if q < 19199110 then (q == 19163872) else (if q < 19224667 then (q == 19199110) else (q == 19224667))) else (if q < 19241416 then (q == 19237872) else (if q < 19254903 then (q == 19241416) else (q == 19254903)))) else (if q < 19298132 then (if q < 19271652 then (q == 19259988) else (if q < 19275515 then (q == 19271652) else (q == 19275515))) else (if q < 19325706 then (if q < 19310755 then (q == 19298132) else (q == 19310755)) else (if q < 19328181 then (q == 19325706) else (q == 19328181)))))) else (if q < 19584422 then (if q < 19502725 then (if q < 19462441 then (if q < 19442524 then (q == 19433746) else (if q < 19450495 then (q == 19442524) else (q == 19450495))) else (if q < 19465051 then (q == 19462441) else (if q < 19476975 then (q == 19465051) else (q == 19476975)))) else (if q < 19554169 then (if q < 19524162 then (q == 19502725) else (if q < 19527166 then (q == 19524162) else (q == 19527166))) else (if q < 19580878 then (if q < 19570918 then (q == 19554169) else (q == 19570918)) else (if q < 19582773 then (q == 19580878) else (q == 19582773))))) else (if q < 19743096 then (if q < 19604793 then (if q < 19585432 then (q == 19584422) else (if q < 19588044 then (q == 19585432) else (q == 19588044))) else (if q < 19692521 then (q == 19604793) else (if q < 19729149 then (q == 19692521) else (q == 19729149)))) else (if q < 19759721 then (if q < 19745187 then (q == 19743096) else (if q < 19747797 then (q == 19745187) else (q == 19747797))) else (if q < 19816505 then (if q < 19789409 then (q == 19759721) else (q == 19789409)) else (if q < 19833254 then (q == 19816505) else (q == 19833254))))))) else (if q < 20443052 then (if q < 20158834 then (if q < 19927761 then (if q < 19893981 then (if q < 19880835 then (q == 19867501) else (if q < 19883445 then (q == 19880835) else (q == 19883445))) else (if q < 19897525 then (q == 19893981) else (if q < 19911407 then (q == 19897525) else (q == 19911407)))) else (if q < 20025662 then (if q < 20007523 then (q == 19927761) else (if q < 20021799 then (q == 20007523) else (q == 20021799))) else (if q < 20116000 then (if q < 20060304 then (q == 20025662) else (q == 20060304)) else (if q < 20140939 then (q == 20116000) else (q == 20140939))))) else (if q < 20260902 then (if q < 20200642 then (if q < 20176260 then (q == 20158834) else (if q < 20180271 then (q == 20176260) else (q == 20180271))) else (if q < 20227027 then (q == 20200642) else (if q < 20250260 then (q == 20227027) else (q == 20250260)))) else (if q < 20331957 then (if q < 20310520 then (q == 20260902) else (if q < 20315919 then (q == 20310520) else (q == 20315919))) else (if q < 20352328 then (if q < 20335579 then (q == 20331957) else (q == 20335579)) else (if q < 20416572 then (q == 20352328) else (q == 20416572)))))) else (if q < 20772109 then (if q < 20539554 then (if q < 20493243 then (if q < 20476832 then (q == 20443052) else (if q < 20489363 then (q == 20476832) else (q == 20489363))) else (if q < 20509992 then (q == 20493243) else (if q < 20536944 then (q == 20509992) else (q == 20536944)))) else (if q < 20702820 then (if q < 20593266 then (q == 20539554) else (if q < 20677908 then (q == 20593266) else (q == 20677908))) else (if q < 20755484 then (if q < 20719569 then (q == 20702820) else (q == 20719569)) else (if q < 20755486 then (q == 20755484) else (q == 20755486))))) else (if q < 20923795 then (if q < 20893838 then (if q < 20772235 then (q == 20772109) else (if q < 20861446 then (q == 20772235) else (q == 20861446))) else (if q < 20906369 then (q == 20893838) else (if q < 20921706 then (q == 20906369) else (q == 20921706)))) else (if q < 21008437 then (if q < 20964641 then (q == 20923795) else (if q < 21002315 then (q == 20964641) else (q == 21002315))) else (if q < 21033349 then (if q < 21028795 then (q == 21008437) else (q == 21028795)) else (if q < 21072681 then (q == 21033349) else (q == 21072681))))))))))) else (if q < 30781274 then (if q < 25629136 then (if q < 23250433 then (if q < 22082991 then (if q < 21503021 then (if q < 21338712 then (if q < 21226979 then (if q < 21193104 then (if q < 21086015 then (q == 21081459) else (if q < 21166101 then (q == 21086015) else (q == 21166101))) else (if q < 21203775 then (q == 21193104) else (if q < 21224367 then (q == 21203775) else (q == 21224367)))) else (if q < 21316095 then (if q < 21281996 then (q == 21226979) else (if q < 21315418 then (q == 21281996) else (q == 21315418))) else (if q < 21328752 then (q == 21316095) else (if q < 21332844 then (q == 21328752) else (q == 21332844))))) else (if q < 21409515 then (if q < 21359324 then (if q < 21342256 then (q == 21338712) else (if q < 21355461 then (q == 21342256) else (q == 21355461))) else (if q < 21368084 then (q == 21359324) else (if q < 21375678 then (q == 21368084) else (q == 21375678)))) else (if q < 21455440 then (if q < 21428344 then (q == 21409515) else (if q < 21450355 then (q == 21428344) else (q == 21450355))) else (if q < 21467104 then (if q < 21465122 then (q == 21455440) else (q == 21465122)) else (if q < 21469716 then (q == 21467104) else (q == 21469716)))))) else (if q < 21783496 then (if q < 21611498 then (if q < 21519770 then (if q < 21505631 then (q == 21503021) else (if q < 21517555 then (q == 21505631) else (q == 21517555))) else (if q < 21522380 then (q == 21519770) else (if q < 21534304 then (q == 21522380) else (q == 21534304)))) else (if q < 21671758 then (if q < 21658424 then (q == 21611498) else (if q < 21669241 then (q == 21658424) else (q == 21669241))) else (if q < 21776330 then (if q < 21749850 then (q == 21671758) else (q == 21749850)) else (if q < 21779874 then (q == 21776330) else (q == 21779874))))) else (if q < 21951310 then (if q < 21873834 then (if q < 21800245 then (q == 21783496) else (if q < 21810110 then (q == 21800245) else (q == 21810110))) else (if q < 21934094 then (q == 21873834) else (if q < 21938105 then (q == 21934094) else (q == 21938105)))) else (if q < 21984861 then (if q < 21954854 then (q == 21951310) else (if q < 21974514 then (q == 21954854) else (q == 21974514))) else (if q < 22011570 then (if q < 21988953 then (q == 21984861) else (q == 21988953)) else (if q < 22041183 then (q == 22011570) else (q == 22041183))))))) else (if q < 22560641 then (if q < 22284356 then (if q < 22178489 then (if q < 22125825 then (if q < 22089791 then (q == 22082991) else (if q < 22123213 then (q == 22089791) else (q == 22123213))) else (if q < 22143251 then (q == 22125825) else (if q < 22175879 then (q == 22143251) else (q == 22175879)))) else (if q < 22217251 then (if q < 22198268 then (q == 22178489) else (if q < 22216163 then (q == 22198268) else (q == 22216163))) else (if q < 22267607 then (q == 22217251) else (if q < 22277511 then (q == 22267607) else (q == 22277511))))) else (if q < 22419293 then (if q < 22367849 then (if q < 22341755 then (q == 22284356) else (if q < 22351100 then (q == 22341755) else (q == 22351100))) else (if q < 22371712 then (q == 22367849) else (if q < 22405959 then (q == 22371712) else (q == 22405959)))) else (if q < 22500381 then (if q < 22421903 then (q == 22419293) else (if q < 22456354 then (q == 22421903) else (q == 22456354))) else (if q < 22546692 then (if q < 22529943 then (q == 22500381) else (q == 22529943)) else (if q < 22560257 then (q == 22546692) else (q == 22560257)))))) else (if q < 22950938 then (if q < 22786629 then (if q < 22722475 then (if q < 22672284 then (q == 22560641) else (if q < 22681629 then (q == 22672284) else (q == 22681629))) else (if q < 22739100 then (q == 22722475) else (if q < 22760149 then (q == 22739100) else (q == 22760149)))) else (if q < 22839293 then (if q < 22788718 then (q == 22786629) else (if q < 22803378 then (q == 22788718) else (q == 22803378))) else (if q < 22873360 then (if q < 22854377 then (q == 22839293) else (q == 22854377)) else (if q < 22890786 then (q == 22873360) else (q == 22890786))))) else (if q < 23048450 then (if q < 22967687 then (if q < 22955030 then (q == 22950938) else (if q < 22963698 then (q == 22955030) else (q == 22963698))) else (if q < 22977647 then (q == 22967687) else (if q < 23023958 then (q == 22977647) else (q == 23023958)))) else (if q < 23090678 then (if q < 23086124 then (q == 23048450) else (if q < 23089290 then (q == 23086124) else (q == 23089290))) else (if q < 23156490 then (if q < 23117158 then (q == 23090678) else (q == 23117158)) else (if q < 23197767 then (q == 23156490) else (q == 23197767)))))))) else (if q < 24399084 then (if q < 23837203 then (if q < 23512769 then (if q < 23416258 then (if q < 23310693 then (if q < 23258027 then (q == 23250433) else (if q < 23308176 then (q == 23258027) else (q == 23308176))) else (if q < 23399227 then (q == 23310693) else (if q < 23399904 then (q == 23399227) else (q == 23399904)))) else (if q < 23433007 then (if q < 23416653 then (q == 23416258) else (if q < 23422431 then (q == 23416653) else (q == 23422431))) else (if q < 23459487 then (q == 23433007) else (if q < 23507684 then (q == 23459487) else (q == 23507684))))) else (if q < 23623796 then (if q < 23550913 then (if q < 23534164 then (q == 23512769) else (if q < 23537708 then (q == 23534164) else (q == 23537708))) else (if q < 23567944 then (q == 23550913) else (if q < 23573029 then (q == 23567944) else (q == 23573029)))) else (if q < 23799017 then (if q < 23742233 then (q == 23623796) else (if q < 23746787 then (q == 23742233) else (q == 23746787))) else (if q < 23820454 then (if q < 23815766 then (q == 23799017) else (q == 23815766)) else (if q < 23833659 then (q == 23820454) else (q == 23833659)))))) else (if q < 24072762 then (if q < 23906542 then (if q < 23867210 then (if q < 23840825 then (q == 23837203) else (if q < 23853876 then (q == 23840825) else (q == 23853876))) else (if q < 23893919 then (q == 23867210) else (if q < 23901085 then (q == 23893919) else (q == 23901085)))) else (if q < 24008174 then (if q < 23990035 then (q == 23906542) else (if q < 24005562 then (q == 23990035) else (q == 24005562))) else (if q < 24058228 then (if q < 24042190 then (q == 24008174) else (q == 24042190)) else (if q < 24060838 then (q == 24058228) else (q == 24060838))))) else (if q < 24183154 then (if q < 24163793 then (if q < 24098512 then (q == 24072762) else (if q < 24129546 then (q == 24098512) else (q == 24129546))) else (if q < 24168878 then (q == 24163793) else (if q < 24180542 then (q == 24168878) else (q == 24180542)))) else (if q < 24318091 then (if q < 24207022 then (q == 24183154) else (if q < 24267900 then (q == 24207022) else (q == 24267900))) else (if q < 24334840 then (if q < 24320564 then (q == 24318091) else (q == 24320564)) else (if q < 24338703 then (q == 24334840) else (q == 24338703))))))) else (if q < 25015861 then (if q < 24712864 then (if q < 24489768 then (if q < 24425564 then (if q < 24411615 then (q == 24399084) else (if q < 24412292 then (q == 24411615) else (q == 24412292))) else (if q < 24429041 then (q == 24425564) else (if q < 24471875 then (q == 24429041) else (q == 24471875)))) else (if q < 24513683 then (if q < 24493312 then (q == 24489768) else (if q < 24496934 then (q == 24493312) else (q == 24496934))) else (if q < 24563301 then (if q < 24546552 then (q == 24513683) else (q == 24546552)) else (if q < 24648620 then (q == 24563301) else (q == 24648620))))) else (if q < 24843958 then (if q < 24755709 then (if q < 24729613 then (q == 24712864) else (if q < 24754621 then (q == 24729613) else (q == 24754621))) else (if q < 24756093 then (q == 24755709) else (if q < 24806284 then (q == 24756093) else (q == 24806284)))) else (if q < 24930689 then (if q < 24846047 then (q == 24843958) else (if q < 24906307 then (q == 24846047) else (q == 24906307))) else (if q < 24990949 then (if q < 24955601 then (q == 24930689) else (q == 24955601)) else (if q < 25008267 then (q == 24990949) else (q == 25008267)))))) else (if q < 25341836 then (if q < 25173099 then (if q < 25068527 then (if q < 25038839 then (q == 25015861) else (if q < 25055193 then (q == 25038839) else (q == 25055193))) else (if q < 25085150 then (q == 25068527) else (if q < 25146619 then (q == 25085150) else (q == 25146619)))) else (if q < 25219410 then (if q < 25174487 then (q == 25173099) else (if q < 25206879 then (q == 25174487) else (q == 25206879))) else (if q < 25298607 then (if q < 25281576 then (q == 25219410) else (q == 25281576)) else (if q < 25315356 then (q == 25298607) else (q == 25315356))))) else (if q < 25506145 then (if q < 25479760 then (if q < 25385722 then (q == 25341836) else (if q < 25437952 then (q == 25385722) else (q == 25437952))) else (if q < 25500067 then (q == 25479760) else (if q < 25502156 then (q == 25500067) else (q == 25502156)))) else (if q < 25591493 then (if q < 25516816 then (q == 25506145) else (if q < 25540020 then (q == 25516816) else (q == 25540020))) else (if q < 25611710 then (if q < 25595037 then (q == 25591493) else (q == 25595037)) else (if q < 25628459 then (q == 25611710) else (q == 25628459))))))))) else (if q < 28129951 then (if q < 26813038 then (if q < 26185487 then (if q < 25856346 then (if q < 25768481 then (if q < 25681125 then (if q < 25651753 then (q == 25629136) else (if q < 25664376 then (q == 25651753) else (q == 25664376))) else (if q < 25763396 then (q == 25681125) else (if q < 25766008 then (q == 25763396) else (q == 25766008)))) else (if q < 25816062 then (if q < 25782757 then (q == 25768481) else (if q < 25802728 then (q == 25782757) else (q == 25802728))) else (if q < 25818672 then (q == 25816062) else (if q < 25830596 then (q == 25818672) else (q == 25830596))))) else (if q < 26046142 then (if q < 25937685 then (if q < 25911205 then (q == 25856346) else (if q < 25924539 then (q == 25911205) else (q == 25924539))) else (if q < 25957026 then (q == 25937685) else (if q < 25971465 then (q == 25957026) else (q == 25971465)))) else (if q < 26065503 then (if q < 26051227 then (q == 26046142) else (if q < 26062891 then (q == 26051227) else (q == 26062891))) else (if q < 26096537 then (if q < 26089371 then (q == 26065503) else (q == 26089371)) else (if q < 26135869 then (q == 26096537) else (q == 26135869)))))) else (if q < 26482893 then (if q < 26293964 then (if q < 26251146 then (if q < 26186875 then (q == 26185487) else (if q < 26247602 then (q == 26186875) else (q == 26247602))) else (if q < 26264351 then (q == 26251146) else (if q < 26287555 then (q == 26264351) else (q == 26287555)))) else (if q < 26378606 then (if q < 26325229 then (q == 26293964) else (if q < 26354224 then (q == 26325229) else (q == 26354224))) else (if q < 26396032 then (if q < 26379283 then (q == 26378606) else (q == 26379283)) else (if q < 26438866 then (q == 26396032) else (q == 26438866))))) else (if q < 26594536 then (if q < 26529204 then (if q < 26512455 then (q == 26482893) else (if q < 26513543 then (q == 26512455) else (q == 26513543))) else (if q < 26530292 then (q == 26529204) else (if q < 26580648 then (q == 26530292) else (q == 26580648)))) else (if q < 26664141 then (if q < 26603881 then (q == 26594536) else (if q < 26654796 then (q == 26603881) else (q == 26654796))) else (if q < 26721612 then (if q < 26719000 then (q == 26664141) else (q == 26719000)) else (if q < 26796673 then (q == 26721612) else (q == 26796673))))))) else (if q < 27469147 then (if q < 27139002 then (if q < 26981338 then (if q < 26873298 then (if q < 26813422 then (q == 26813038) else (if q < 26842984 then (q == 26813422) else (q == 26842984))) else (if q < 26937542 then (q == 26873298) else (if q < 26950073 then (q == 26937542) else (q == 26950073)))) else (if q < 27073190 then (if q < 27039410 then (q == 26981338) else (if q < 27052141 then (q == 27039410) else (q == 27052141))) else (if q < 27099670 then (q == 27073190) else (if q < 27101759 then (q == 27099670) else (q == 27101759))))) else (if q < 27268071 then (if q < 27250645 then (if q < 27186401 then (q == 27139002) else (if q < 27230428 then (q == 27186401) else (q == 27230428))) else (if q < 27259990 then (q == 27250645) else (if q < 27263979 then (q == 27259990) else (q == 27263979)))) else (if q < 27382416 then (if q < 27276739 then (q == 27268071) else (if q < 27290688 then (q == 27276739) else (q == 27290688))) else (if q < 27402331 then (if q < 27399165 then (q == 27382416) else (q == 27399165)) else (if q < 27404943 then (q == 27402331) else (q == 27404943)))))) else (if q < 27735472 then (if q < 27563474 then (if q < 27495281 then (if q < 27469531 then (q == 27469147) else (if q < 27494059 then (q == 27469531) else (q == 27494059))) else (if q < 27510808 then (q == 27495281) else (if q < 27546725 then (q == 27510808) else (q == 27546725)))) else (if q < 27695519 then (if q < 27669039 then (q == 27563474) else (if q < 27685077 then (q == 27669039) else (q == 27685077))) else (if q < 27712945 then (if q < 27712268 then (q == 27695519) else (q == 27712268)) else (if q < 27729299 then (q == 27712945) else (q == 27729299))))) else (if q < 27847205 then (if q < 27820725 then (if q < 27773146 then (q == 27735472) else (if q < 27809061 then (q == 27773146) else (q == 27809061))) else (if q < 27823337 then (q == 27820725) else (if q < 27825810 then (q == 27823337) else (q == 27825810)))) else (if q < 28018218 then (if q < 27886537 then (q == 27847205) else (if q < 27995014 then (q == 27886537) else (q == 27995014))) else (if q < 28055274 then (if q < 28051798 then (q == 28018218) else (q == 28051798)) else (if q < 28112058 then (q == 28055274) else (q == 28112058)))))))) else (if q < 29334454 then (if q < 28707907 then (if q < 28394804 then (if q < 28166917 then (if q < 28151390 then (if q < 28133495 then (q == 28129951) else (if q < 28146700 then (q == 28133495) else (q == 28146700))) else (if q < 28152478 then (q == 28151390) else (if q < 28153866 then (q == 28152478) else (q == 28153866)))) else (if q < 28260955 then (if q < 28219583 then (q == 28166917) else (if q < 28242816 then (q == 28219583) else (q == 28242816))) else (if q < 28303076 then (q == 28260955) else (if q < 28321215 then (q == 28303076) else (q == 28321215))))) else (if q < 28496195 then (if q < 28476834 then (if q < 28411553 then (q == 28394804) else (if q < 28429255 then (q == 28411553) else (q == 28429255))) else (if q < 28479446 then (q == 28476834) else (if q < 28481919 then (q == 28479446) else (q == 28481919)))) else (if q < 28580941 then (if q < 28520681 then (q == 28496195) else (if q < 28570872 then (q == 28520681) else (q == 28570872))) else (if q < 28678345 then (if q < 28631132 then (q == 28580941) else (q == 28631132)) else (if q < 28695376 then (q == 28678345) else (q == 28695376)))))) else (if q < 29025905 then (if q < 28809975 then (if q < 28725333 then (if q < 28712125 then (q == 28707907) else (if q < 28724656 then (q == 28712125) else (q == 28724656))) else (if q < 28738605 then (q == 28725333) else (if q < 28802809 then (q == 28738605) else (q == 28802809)))) else (if q < 28898925 then (if q < 28859593 then (q == 28809975) else (if q < 28863687 then (q == 28859593) else (q == 28863687))) else (if q < 29007402 then (if q < 28917064 then (q == 28898925) else (q == 28917064)) else (if q < 29021351 then (q == 29007402) else (q == 29021351))))) else (if q < 29159088 then (if q < 29132994 then (if q < 29067662 then (q == 29025905) else (if q < 29068750 then (q == 29067662) else (q == 29068750))) else (if q < 29142339 then (q == 29132994) else (if q < 29156999 then (q == 29142339) else (q == 29156999)))) else (if q < 29243730 then (if q < 29176790 then (q == 29159088) else (if q < 29226981 then (q == 29176790) else (q == 29226981))) else (if q < 29307974 then (if q < 29268642 then (q == 29243730) else (q == 29268642)) else (if q < 29321308 then (q == 29307974) else (q == 29321308))))))) else (if q < 30118381 then (if q < 29752848 then (if q < 29486140 then (if q < 29442911 then (if q < 29351880 then (q == 29334454) else (if q < 29368234 then (q == 29351880) else (q == 29368234))) else (if q < 29459660 then (q == 29442911) else (if q < 29462272 then (q == 29459660) else (q == 29462272)))) else (if q < 29594617 then (if q < 29551388 then (q == 29486140) else (if q < 29577868 then (q == 29551388) else (q == 29577868))) else (if q < 29690733 then (if q < 29611648 then (q == 29594617) else (q == 29611648)) else (if q < 29750993 then (q == 29690733) else (q == 29750993))))) else (if q < 29904534 then (if q < 29792801 then (if q < 29768886 then (q == 29752848) else (if q < 29776052 then (q == 29768886) else (q == 29776052))) else (if q < 29813108 then (q == 29792801) else (if q < 29815197 then (q == 29813108) else (q == 29815197)))) else (if q < 30018789 then (if q < 29924751 then (q == 29904534) else (if q < 29977417 then (q == 29924751) else (q == 29977417))) else (if q < 30079049 then (if q < 30033739 then (q == 30018789) else (q == 30033739)) else (if q < 30115769 then (q == 30079049) else (q == 30115769)))))) else (if q < 30448910 then (if q < 30270067 then (if q < 30209807 then (if q < 30169387 then (q == 30118381) else (if q < 30207497 then (q == 30169387) else (q == 30207497))) else (if q < 30224246 then (q == 30209807) else (if q < 30250726 then (q == 30224246) else (q == 30250726)))) else (if q < 30359183 then (if q < 30311604 then (q == 30270067) else (if q < 30346842 then (q == 30311604) else (q == 30346842))) else (if q < 30364268 then (if q < 30361795 then (q == 30359183) else (q == 30361795)) else (if q < 30378544 then (q == 30364268) else (q == 30378544))))) else (if q < 30621521 then (if q < 30560643 then (if q < 30486584 then (q == 30448910) else (if q < 30498528 then (q == 30486584) else (q == 30498528))) else (if q < 30590256 then (q == 30560643) else (if q < 30607005 then (q == 30590256) else (q == 30607005)))) else (if q < 30691647 then (if q < 30638270 then (q == 30621521) else (if q < 30674898 then (q == 30638270) else (q == 30674898))) else (if q < 30765236 then (if q < 30692324 then (q == 30691647) else (q == 30692324)) else (if q < 30779185 then (q == 30765236) else (q == 30779185)))))))))) else (if q < 38243282 then (if q < 33930241 then (if q < 32331259 then (if q < 31563686 then (if q < 31109714 then (if q < 30907577 then (if q < 30826584 then (if q < 30795934 then (q == 30781274) else (if q < 30825496 then (q == 30795934) else (q == 30825496))) else (if q < 30865916 then (q == 30826584) else (if q < 30890828 then (q == 30865916) else (q == 30890828)))) else (if q < 31034653 then (if q < 30916922 then (q == 30907577) else (if q < 30974393 then (q == 30916922) else (q == 30974393))) else (if q < 31059139 then (q == 31034653) else (if q < 31109330 then (q == 31059139) else (q == 31109330))))) else (if q < 31263114 then (if q < 31216803 then (if q < 31126079 then (q == 31109714) else (if q < 31190323 then (q == 31126079) else (q == 31190323))) else (if q < 31234119 then (q == 31216803) else (if q < 31250583 then (q == 31234119) else (q == 31250583)))) else (if q < 31391783 then (if q < 31294379 then (q == 31263114) else (if q < 31352451 then (q == 31294379) else (q == 31352451))) else (if q < 31526720 then (if q < 31452043 then (q == 31391783) else (q == 31452043)) else (if q < 31543469 then (q == 31526720) else (q == 31543469)))))) else (if q < 31998118 then (if q < 31782188 then (if q < 31657724 then (if q < 31573031 then (q == 31563686) else (if q < 31635197 then (q == 31573031) else (q == 31635197))) else (if q < 31695457 then (q == 31657724) else (if q < 31717984 then (q == 31695457) else (q == 31717984)))) else (if q < 31808322 then (if q < 31791573 then (q == 31782188) else (if q < 31807100 then (q == 31791573) else (q == 31807100))) else (if q < 31859766 then (if q < 31846432 then (q == 31808322) else (q == 31846432)) else (if q < 31982080 then (q == 31859766) else (q == 31982080))))) else (if q < 32136378 then (if q < 32069438 then (if q < 32000730 then (q == 31998118) else (if q < 32008560 then (q == 32000730) else (q == 32008560))) else (if q < 32086187 then (q == 32069438) else (if q < 32122102 then (q == 32086187) else (q == 32122102)))) else (if q < 32260456 then (if q < 32199578 then (q == 32136378) else (if q < 32229191 then (q == 32199578) else (q == 32229191))) else (if q < 32308055 then (if q < 32291306 then (q == 32260456) else (q == 32291306)) else (if q < 32313833 then (q == 32308055) else (q == 32313833))))))) else (if q < 33008417 then (if q < 32647585 then (if q < 32465519 then (if q < 32404171 then (if q < 32364839 then (q == 32331259) else (if q < 32368933 then (q == 32364839) else (q == 32368933))) else (if q < 32442992 then (q == 32404171) else (if q < 32464431 then (q == 32442992) else (q == 32464431)))) else (if q < 32555857 then (if q < 32503193 then (q == 32465519) else (if q < 32539108 then (q == 32503193) else (q == 32539108))) else (if q < 32557247 then (q == 32555857) else (if q < 32573996 then (q == 32557247) else (q == 32573996))))) else (if q < 32792487 then (if q < 32732227 then (if q < 32682036 then (q == 32647585) else (if q < 32707845 then (q == 32682036) else (q == 32707845))) else (if q < 32742296 then (q == 32732227) else (if q < 32748265 then (q == 32742296) else (q == 32748265)))) else (if q < 32883913 then (if q < 32816973 then (q == 32792487) else (if q < 32833722 then (q == 32816973) else (q == 32833722))) else (if q < 32974637 then (if q < 32948157 then (q == 32883913) else (q == 32948157)) else (if q < 32991386 then (q == 32974637) else (q == 32991386)))))) else (if q < 33455380 then (if q < 33211966 then (if q < 33116468 then (if q < 33020948 then (q == 33008417) else (if q < 33025042 then (q == 33020948) else (q == 33025042))) else (if q < 33159302 then (q == 33116468) else (if q < 33176728 then (q == 33159302) else (q == 33176728)))) else (if q < 33303694 then (if q < 33230105 then (q == 33211966) else (if q < 33274132 then (q == 33230105) else (q == 33274132))) else (if q < 33334392 then (if q < 33320443 then (q == 33303694) else (q == 33320443)) else (if q < 33446035 then (q == 33334392) else (q == 33446035))))) else (if q < 33708373 then (if q < 33604266 then (if q < 33489831 then (q == 33455380) else (if q < 33540022 then (q == 33489831) else (q == 33540022))) else (if q < 33621015 then (q == 33604266) else (if q < 33647495 then (q == 33621015) else (q == 33647495)))) else (if q < 33772577 then (if q < 33755952 then (q == 33708373) else (if q < 33758564 then (q == 33755952) else (q == 33758564))) else (if q < 33864429 then (if q < 33775313 then (q == 33772577) else (q == 33775313)) else (if q < 33890909 then (q == 33864429) else (q == 33890909)))))))) else (if q < 35948238 then (if q < 34903297 then (if q < 34431422 then (if q < 34126767 then (if q < 34065889 then (if q < 33987025 then (q == 33930241) else (if q < 34003774 then (q == 33987025) else (q == 34003774))) else (if q < 34081927 then (q == 34065889) else (if q < 34089093 then (q == 34081927) else (q == 34089093)))) else (if q < 34331830 then (if q < 34196182 then (q == 34126767) else (if q < 34286520 then (q == 34196182) else (q == 34286520))) else (if q < 34346780 then (q == 34331830) else (if q < 34371162 then (q == 34346780) else (q == 34371162))))) else (if q < 34614576 then (if q < 34520538 then (if q < 34455908 then (q == 34431422) else (if q < 34506099 then (q == 34455908) else (q == 34506099))) else (if q < 34522848 then (q == 34520538) else (if q < 34564385 then (q == 34522848) else (q == 34564385)))) else (if q < 34674836 then (if q < 34624645 then (q == 34614576) else (if q < 34659883 then (q == 34624645) else (q == 34659883))) else (if q < 34799625 then (if q < 34782876 then (q == 34674836) else (q == 34782876)) else (if q < 34874302 then (q == 34799625) else (q == 34874302)))))) else (if q < 35270685 then (if q < 35078277 then (if q < 34987939 then (if q < 34934562 then (q == 34903297) else (if q < 34942629 then (q == 34934562) else (q == 34942629))) else (if q < 35031966 then (q == 34987939) else (if q < 35041651 then (q == 35031966) else (q == 35041651)))) else (if q < 35178957 then (if q < 35092226 then (q == 35078277) else (if q < 35094315 then (q == 35092226) else (q == 35094315))) else (if q < 35216631 then (if q < 35203869 then (q == 35178957) else (q == 35203869)) else (if q < 35220494 then (q == 35216631) else (q == 35220494))))) else (if q < 35529844 then (if q < 35422371 then (if q < 35287434 then (q == 35270685) else (if q < 35372180 then (q == 35287434) else (q == 35372180))) else (if q < 35486615 then (q == 35422371) else (if q < 35503364 then (q == 35486615) else (q == 35503364)))) else (if q < 35688075 then (if q < 35530411 then (q == 35529844) else (if q < 35547160 then (q == 35530411) else (q == 35547160))) else (if q < 35765702 then (if q < 35704824 then (q == 35688075) else (q == 35704824)) else (if q < 35839761 then (q == 35765702) else (q == 35839761))))))) else (if q < 36960626 then (if q < 36573497 then (if q < 36253511 then (if q < 36044354 then (if q < 35954016 then (q == 35948238) else (if q < 35970765 then (q == 35954016) else (q == 35970765))) else (if q < 36104614 then (q == 36044354) else (if q < 36159473 then (q == 36104614) else (q == 36159473)))) else (if q < 36382479 then (if q < 36313771 then (q == 36253511) else (if q < 36322219 then (q == 36313771) else (q == 36322219))) else (if q < 36513237 then (if q < 36421811 then (q == 36382479) else (q == 36421811)) else (if q < 36542232 then (q == 36513237) else (q == 36542232))))) else (if q < 36700463 then (if q < 36664548 then (if q < 36604347 then (q == 36573497) else (if q < 36626874 then (q == 36604347) else (q == 36626874))) else (if q < 36665225 then (q == 36664548) else (if q < 36681974 then (q == 36665225) else (q == 36681974)))) else (if q < 36816234 then (if q < 36717212 then (q == 36700463) else (if q < 36799485 then (q == 36717212) else (q == 36799485))) else (if q < 36870288 then (if q < 36852149 then (q == 36816234) else (q == 36852149)) else (if q < 36909620 then (q == 36870288) else (q == 36909620)))))) else (if q < 37412760 then (if q < 37130014 then (if q < 37045268 then (if q < 36978328 then (q == 36960626) else (if q < 36995077 then (q == 36978328) else (q == 36995077))) else (if q < 37061306 then (q == 37045268) else (if q < 37098980 then (q == 37061306) else (q == 37098980)))) else (if q < 37277823 then (if q < 37169346 then (q == 37130014) else (if q < 37261198 then (q == 37169346) else (q == 37261198))) else (if q < 37338083 then (if q < 37287678 then (q == 37277823) else (q == 37287678)) else (if q < 37412083 then (q == 37338083) else (q == 37412083))))) else (if q < 37755089 then (if q < 37570424 then (if q < 37429509 then (q == 37412760) else (if q < 37472343 then (q == 37429509) else (q == 37472343))) else (if q < 37587173 then (q == 37570424) else (if q < 37616735 then (q == 37587173) else (q == 37616735)))) else (if q < 38011345 then (if q < 37917307 then (q == 37755089) else (if q < 37961154 then (q == 37917307) else (q == 37961154))) else (if q < 38071605 then (if q < 38021414 then (q == 38011345) else (q == 38021414)) else (if q < 38085618 then (q == 38071605) else (q == 38085618))))))))) else (if q < 44482124 then (if q < 40977589 then (if q < 39345007 then (if q < 38768949 then (if q < 38546897 then (if q < 38438420 then (if q < 38300066 then (q == 38243282) else (if q < 38304160 then (q == 38300066) else (q == 38304160))) else (if q < 38439808 then (q == 38438420) else (if q < 38509223 then (q == 38439808) else (q == 38509223)))) else (if q < 38617263 then (if q < 38582812 then (q == 38546897) else (if q < 38599561 then (q == 38582812) else (q == 38599561))) else (if q < 38667454 then (q == 38617263) else (if q < 38684203 then (q == 38667454) else (q == 38684203))))) else (if q < 39035657 then (if q < 38860677 then (if q < 38819140 then (q == 38768949) else (if q < 38856814 then (q == 38819140) else (q == 38856814))) else (if q < 38877426 then (q == 38860677) else (if q < 38927617 then (q == 38877426) else (q == 38927617)))) else (if q < 39187343 then (if q < 39051695 then (q == 39035657) else (if q < 39095917 then (q == 39051695) else (q == 39095917))) else (if q < 39255670 then (if q < 39203006 then (q == 39187343) else (q == 39203006)) else (if q < 39294432 then (q == 39255670) else (q == 39294432)))))) else (if q < 40304731 then (if q < 39799656 then (if q < 39529672 then (if q < 39354692 then (q == 39345007) else (if q < 39512923 then (q == 39354692) else (q == 39512923))) else (if q < 39533535 then (q == 39529672) else (if q < 39583726 then (q == 39533535) else (q == 39583726)))) else (if q < 40001116 then (if q < 39843452 then (q == 39799656) else (if q < 39950541 then (q == 39843452) else (q == 39950541))) else (if q < 40078743 then (if q < 40061994 then (q == 40001116) else (q == 40061994)) else (if q < 40267057 then (q == 40078743) else (q == 40267057))))) else (if q < 40635260 then (if q < 40499612 then (if q < 40357395 then (q == 40304731) else (if q < 40495749 then (q == 40357395) else (q == 40495749))) else (if q < 40549803 then (q == 40499612) else (if q < 40566552 then (q == 40549803) else (q == 40566552)))) else (if q < 40809529 then (if q < 40674592 then (q == 40635260) else (if q < 40734852 then (q == 40674592) else (q == 40734852))) else (if q < 40918006 then (if q < 40826278 then (q == 40809529) else (q == 40826278)) else (if q < 40960840 then (q == 40918006) else (q == 40960840))))))) else (if q < 42599775 then (if q < 41574115 then (if q < 41222661 then (if q < 41052266 then (if q < 40978266 then (q == 40977589) else (if q < 41013504 then (q == 40978266) else (q == 41013504))) else (if q < 41112526 then (q == 41052266) else (if q < 41151858 then (q == 41112526) else (q == 41151858)))) else (if q < 41395272 then (if q < 41260335 then (q == 41222661) else (if q < 41291369 then (q == 41260335) else (q == 41291369))) else (if q < 41412021 then (q == 41395272) else (if q < 41482387 then (q == 41412021) else (q == 41482387))))) else (if q < 41943666 then (if q < 41725124 then (if q < 41590864 then (q == 41574115) else (if q < 41708375 then (q == 41590864) else (q == 41708375))) else (if q < 41725801 then (q == 41725124) else (if q < 41883465 then (q == 41725801) else (q == 41883465)))) else (if q < 42257446 then (if q < 42007870 then (q == 41943666) else (if q < 42068130 then (q == 42007870) else (q == 42068130))) else (if q < 42324386 then (if q < 42274195 then (q == 42257446) else (q == 42274195)) else (if q < 42556941 then (q == 42324386) else (q == 42556941)))))) else (if q < 43213050 then (if q < 42895853 then (if q < 42751461 then (if q < 42617201 then (q == 42599775) else (if q < 42691201 then (q == 42617201) else (q == 42691201))) else (if q < 42843189 then (q == 42751461) else (if q < 42859938 then (q == 42843189) else (q == 42859938)))) else (if q < 43018169 then (if q < 42930304 then (q == 42895853) else (if q < 42980495 then (q == 42930304) else (q == 42980495))) else (if q < 43169855 then (if q < 43034207 then (q == 43018169) else (q == 43034207)) else (if q < 43173718 then (q == 43169855) else (q == 43173718))))) else (if q < 43590724 then (if q < 43364736 then (if q < 43347310 then (q == 43213050) else (if q < 43348698 then (q == 43347310) else (q == 43348698))) else (if q < 43455787 then (q == 43364736) else (if q < 43516047 then (q == 43455787) else (q == 43516047)))) else (if q < 43825964 then (if q < 43607473 then (q == 43590724) else (if q < 43765704 then (q == 43607473) else (q == 43765704))) else (if q < 44314775 then (if q < 44263582 then (q == 43825964) else (q == 44263582)) else (if q < 44375035 then (q == 44314775) else (q == 44375035)))))))) else (if q < 48734905 then (if q < 46256707 then (if q < 45229659 then (if q < 44862844 then (if q < 44792041 then (if q < 44617772 then (q == 44482124) else (if q < 44657104 then (q == 44617772) else (q == 44657104))) else (if q < 44808790 then (q == 44792041) else (if q < 44812653 then (q == 44808790) else (q == 44812653)))) else (if q < 44987633 then (if q < 44900518 then (q == 44862844) else (if q < 44970884 then (q == 44900518) else (q == 44970884))) else (if q < 45122570 then (q == 44987633) else (if q < 45213621 then (q == 45122570) else (q == 45213621))))) else (if q < 45556627 then (if q < 45365307 then (if q < 45231047 then (q == 45229659) else (if q < 45273881 then (q == 45231047) else (q == 45273881))) else (if q < 45404639 then (q == 45365307) else (if q < 45464899 then (q == 45404639) else (q == 45464899)))) else (if q < 45708313 then (if q < 45573376 then (q == 45556627) else (if q < 45648053 then (q == 45573376) else (q == 45648053))) else (if q < 46021416 then (if q < 45887156 then (q == 45708313) else (q == 45887156)) else (if q < 46239958 then (q == 46021416) else (q == 46239958)))))) else (if q < 47195562 then (if q < 46853233 then (if q < 46539453 then (if q < 46304162 then (q == 46256707) else (if q < 46320911 then (q == 46304162) else (q == 46320911))) else (if q < 46570487 then (q == 46539453) else (if q < 46852556 then (q == 46570487) else (q == 46852556)))) else (if q < 46987493 then (if q < 46869982 then (q == 46853233) else (if q < 46912816 then (q == 46869982) else (q == 46912816))) else (if q < 47095970 then (if q < 47004242 then (q == 46987493) else (q == 47004242)) else (if q < 47156230 then (q == 47095970) else (q == 47156230))))) else (if q < 47752079 then (if q < 47347248 then (if q < 47286988 then (q == 47195562) else (if q < 47331210 then (q == 47286988) else (q == 47331210))) else (if q < 47526091 then (q == 47347248) else (if q < 47660351 then (q == 47526091) else (q == 47660351)))) else (if q < 47943097 then (if q < 47768828 then (q == 47752079) else (if q < 47903765 then (q == 47768828) else (q == 47903765))) else (if q < 48297287 then (if q < 48078745 then (q == 47943097) else (q == 48078745)) else (if q < 48627816 then (q == 48297287) else (q == 48627816))))))) else (if q < 51448343 then (if q < 49809408 then (if q < 49213559 then (if q < 48970145 then (if q < 48795165 then (q == 48734905) else (if q < 48953396 then (q == 48795165) else (q == 48953396))) else (if q < 49044822 then (q == 48970145) else (if q < 49105082 then (q == 49044822) else (q == 49105082)))) else (if q < 49526662 then (if q < 49283925 then (q == 49213559) else (if q < 49391014 then (q == 49283925) else (q == 49391014))) else (if q < 49700931 then (if q < 49542700 then (q == 49526662) else (q == 49542700)) else (if q < 49717680 then (q == 49700931) else (q == 49717680))))) else (if q < 50835745 then (if q < 50492739 then (if q < 49869668 then (q == 49809408) else (if q < 49961094 then (q == 49869668) else (q == 49961094))) else (if q < 50552999 then (q == 50492739) else (if q < 50617203 then (q == 50552999) else (q == 50617203)))) else (if q < 51165597 then (if q < 50852494 then (q == 50835745) else (if q < 51148848 then (q == 50852494) else (q == 51148848))) else (if q < 51300534 then (if q < 51166274 then (q == 51165597) else (q == 51166274)) else (if q < 51409011 then (q == 51300534) else (q == 51409011)))))) else (if q < 54013972 then (if q < 52610328 then (if q < 51600029 then (if q < 51508603 then (q == 51448343) else (if q < 51583280 then (q == 51508603) else (q == 51583280))) else (if q < 52065120 then (q == 51600029) else (if q < 52256138 then (q == 52065120) else (q == 52256138)))) else (if q < 53206177 then (if q < 53031197 then (q == 52610328) else (if q < 53047946 then (q == 53031197) else (q == 53047946))) else (if q < 53357863 then (if q < 53266437 then (q == 53206177) else (q == 53266437)) else (if q < 53704055 then (q == 53357863) else (q == 53704055))))) else (if q < 55744635 then (if q < 55088526 then (if q < 54122449 then (q == 54013972) else (if q < 54805780 then (q == 54122449) else (q == 54805780))) else (if q < 55148786 then (q == 55088526) else (if q < 55461889 then (q == 55148786) else (q == 55461889)))) else (if q < 57344238 then (if q < 55761384 then (q == 55744635) else (if q < 55896321 then (q == 55761384) else (q == 55896321))) else (if q < 59401567 then (if q < 57519218 then (q == 57344238) else (q == 57519218)) else (if q < 60057676 then (q == 59401567) else (q == 60057676))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4Chunk0 : scan (rejectedDemand queries 140582102 7365066 hit4) (upCost.drop 2) 4 72936156 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4Chunk1 : scan (rejectedDemand queries 140582102 7365066 hit4) (upCost.drop 2) 3 68815040 4121116 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4Chunk2 : scan (rejectedDemand queries 140582102 7365066 hit4) (upCost.drop 1) 4 72936156 0 = false := by
  change scan (rejectedDemand queries 140582102 7365066 hit4) (4121116 :: upCost.drop 2) 4 72936156 0 = false
  exact scan_reassemble (rejectedDemand queries 140582102 7365066 hit4) 4121116 (upCost.drop 2) 4 72936156 0
    (by decide) (by decide) up4Chunk0 up4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4Chunk3 : scan (rejectedDemand queries 140582102 7365066 hit4) (upCost.drop 1) 3 70453975 2482181 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 140582102 7365066 hit4) (upCost.drop 0) 4 72936156 0 = false := by
  change scan (rejectedDemand queries 140582102 7365066 hit4) (2482181 :: upCost.drop 1) 4 72936156 0 = false
  exact scan_reassemble (rejectedDemand queries 140582102 7365066 hit4) 2482181 (upCost.drop 1) 4 72936156 0
    (by decide) (by decide) up4Chunk2 up4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 33) 3 60057676 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 33) 2 46085795 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 32) 3 60057676 0 = false := by
  change scan (hit4) (13971881 :: downCost.drop 33) 3 60057676 0 = false
  exact scan_reassemble (hit4) 13971881 (downCost.drop 33) 3 60057676 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 32) 2 46107714 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 31) 3 60057676 0 = false := by
  change scan (hit4) (13949962 :: downCost.drop 32) 3 60057676 0 = false
  exact scan_reassemble (hit4) 13949962 (downCost.drop 32) 3 60057676 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 31) 2 46120158 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 30) 3 60057676 0 = false := by
  change scan (hit4) (13937518 :: downCost.drop 31) 3 60057676 0 = false
  exact scan_reassemble (hit4) 13937518 (downCost.drop 31) 3 60057676 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 30) 2 46164124 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 29) 3 60057676 0 = false := by
  change scan (hit4) (13893552 :: downCost.drop 30) 3 60057676 0 = false
  exact scan_reassemble (hit4) 13893552 (downCost.drop 30) 3 60057676 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 29) 2 46199575 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 28) 3 60057676 0 = false := by
  change scan (hit4) (13858101 :: downCost.drop 29) 3 60057676 0 = false
  exact scan_reassemble (hit4) 13858101 (downCost.drop 29) 3 60057676 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 28) 2 46263258 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 27) 3 60057676 0 = false := by
  change scan (hit4) (13794418 :: downCost.drop 28) 3 60057676 0 = false
  exact scan_reassemble (hit4) 13794418 (downCost.drop 28) 3 60057676 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 27) 2 46370704 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 26) 3 60057676 0 = false := by
  change scan (hit4) (13686972 :: downCost.drop 27) 3 60057676 0 = false
  exact scan_reassemble (hit4) 13686972 (downCost.drop 27) 3 60057676 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 26) 2 46435417 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 25) 3 60057676 0 = false := by
  change scan (hit4) (13622259 :: downCost.drop 26) 3 60057676 0 = false
  exact scan_reassemble (hit4) 13622259 (downCost.drop 26) 3 60057676 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 25) 2 46470794 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 24) 3 60057676 0 = false := by
  change scan (hit4) (13586882 :: downCost.drop 25) 3 60057676 0 = false
  exact scan_reassemble (hit4) 13586882 (downCost.drop 25) 3 60057676 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 24) 2 46547997 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 23) 3 60057676 0 = false := by
  change scan (hit4) (13509679 :: downCost.drop 24) 3 60057676 0 = false
  exact scan_reassemble (hit4) 13509679 (downCost.drop 24) 3 60057676 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 23) 2 46589991 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 22) 3 60057676 0 = false := by
  change scan (hit4) (13467685 :: downCost.drop 23) 3 60057676 0 = false
  exact scan_reassemble (hit4) 13467685 (downCost.drop 23) 3 60057676 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 22) 2 46681196 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 21) 3 60057676 0 = false := by
  change scan (hit4) (13376480 :: downCost.drop 22) 3 60057676 0 = false
  exact scan_reassemble (hit4) 13376480 (downCost.drop 22) 3 60057676 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 21) 2 47085768 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 20) 3 60057676 0 = false := by
  change scan (hit4) (12971908 :: downCost.drop 21) 3 60057676 0 = false
  exact scan_reassemble (hit4) 12971908 (downCost.drop 21) 3 60057676 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 20) 2 47228915 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 19) 3 60057676 0 = false := by
  change scan (hit4) (12828761 :: downCost.drop 20) 3 60057676 0 = false
  exact scan_reassemble (hit4) 12828761 (downCost.drop 20) 3 60057676 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 19) 2 47469646 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 18) 3 60057676 0 = false := by
  change scan (hit4) (12588030 :: downCost.drop 19) 3 60057676 0 = false
  exact scan_reassemble (hit4) 12588030 (downCost.drop 19) 3 60057676 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 18) 2 47557253 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 17) 3 60057676 0 = false := by
  change scan (hit4) (12500423 :: downCost.drop 18) 3 60057676 0 = false
  exact scan_reassemble (hit4) 12500423 (downCost.drop 18) 3 60057676 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 17) 2 48055517 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 16) 3 60057676 0 = false := by
  change scan (hit4) (12002159 :: downCost.drop 17) 3 60057676 0 = false
  exact scan_reassemble (hit4) 12002159 (downCost.drop 17) 3 60057676 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 16) 2 48168022 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 15) 3 60057676 0 = false := by
  change scan (hit4) (11889654 :: downCost.drop 16) 3 60057676 0 = false
  exact scan_reassemble (hit4) 11889654 (downCost.drop 16) 3 60057676 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 15) 2 48533387 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 14) 3 60057676 0 = false := by
  change scan (hit4) (11524289 :: downCost.drop 15) 3 60057676 0 = false
  exact scan_reassemble (hit4) 11524289 (downCost.drop 15) 3 60057676 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 14) 2 48943131 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 13) 3 60057676 0 = false := by
  change scan (hit4) (11114545 :: downCost.drop 14) 3 60057676 0 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 14) 3 60057676 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 14) 2 49242650 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 14) 1 38128105 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 13) 2 49242650 10815026 = false := by
  change scan (hit4) (11114545 :: downCost.drop 14) 2 49242650 10815026 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 14) 2 49242650 10815026
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 12) 3 60057676 0 = false := by
  change scan (hit4) (10815026 :: downCost.drop 13) 3 60057676 0 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 13) 3 60057676 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 14) 2 49734103 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 14) 1 38619558 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 13) 2 49734103 10323573 = false := by
  change scan (hit4) (11114545 :: downCost.drop 14) 2 49734103 10323573 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 14) 2 49734103 10323573
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 13) 1 38919077 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 12) 2 49734103 10323573 = false := by
  change scan (hit4) (10815026 :: downCost.drop 13) 2 49734103 10323573 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 13) 2 49734103 10323573
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 11) 3 60057676 0 = false := by
  change scan (hit4) (10323573 :: downCost.drop 12) 3 60057676 0 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 12) 3 60057676 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 14) 2 50279439 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 14) 1 39164894 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 13) 2 50279439 9778237 = false := by
  change scan (hit4) (11114545 :: downCost.drop 14) 2 50279439 9778237 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 14) 2 50279439 9778237
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 13) 1 39464413 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 12) 2 50279439 9778237 = false := by
  change scan (hit4) (10815026 :: downCost.drop 13) 2 50279439 9778237 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 13) 2 50279439 9778237
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 12) 1 39955866 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 11) 2 50279439 9778237 = false := by
  change scan (hit4) (10323573 :: downCost.drop 12) 2 50279439 9778237 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 12) 2 50279439 9778237
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 10) 3 60057676 0 = false := by
  change scan (hit4) (9778237 :: downCost.drop 11) 3 60057676 0 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 11) 3 60057676 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 14) 2 50473845 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 14) 1 39359300 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 13) 2 50473845 9583831 = false := by
  change scan (hit4) (11114545 :: downCost.drop 14) 2 50473845 9583831 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 14) 2 50473845 9583831
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 13) 1 39658819 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 12) 2 50473845 9583831 = false := by
  change scan (hit4) (10815026 :: downCost.drop 13) 2 50473845 9583831 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 13) 2 50473845 9583831
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 12) 1 40150272 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 11) 2 50473845 9583831 = false := by
  change scan (hit4) (10323573 :: downCost.drop 12) 2 50473845 9583831 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 12) 2 50473845 9583831
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 11) 1 40695608 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 10) 2 50473845 9583831 = false := by
  change scan (hit4) (9778237 :: downCost.drop 11) 2 50473845 9583831 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 11) 2 50473845 9583831
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 9) 3 60057676 0 = false := by
  change scan (hit4) (9583831 :: downCost.drop 10) 3 60057676 0 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 10) 3 60057676 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 14) 2 51547096 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 14) 1 40432551 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 13) 2 51547096 8510580 = false := by
  change scan (hit4) (11114545 :: downCost.drop 14) 2 51547096 8510580 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 14) 2 51547096 8510580
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 13) 1 40732070 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 12) 2 51547096 8510580 = false := by
  change scan (hit4) (10815026 :: downCost.drop 13) 2 51547096 8510580 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 13) 2 51547096 8510580
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 12) 1 41223523 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 11) 2 51547096 8510580 = false := by
  change scan (hit4) (10323573 :: downCost.drop 12) 2 51547096 8510580 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 12) 2 51547096 8510580
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 11) 1 41768859 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 10) 2 51547096 8510580 = false := by
  change scan (hit4) (9778237 :: downCost.drop 11) 2 51547096 8510580 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 11) 2 51547096 8510580
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 10) 1 41963265 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 9) 2 51547096 8510580 = false := by
  change scan (hit4) (9583831 :: downCost.drop 10) 2 51547096 8510580 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 10) 2 51547096 8510580
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 8) 3 60057676 0 = false := by
  change scan (hit4) (8510580 :: downCost.drop 9) 3 60057676 0 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 9) 3 60057676 0
    (by decide) (by decide) down4Chunk68 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 14) 2 51783032 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 14) 1 40668487 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 13) 2 51783032 8274644 = false := by
  change scan (hit4) (11114545 :: downCost.drop 14) 2 51783032 8274644 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 14) 2 51783032 8274644
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 13) 1 40968006 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 12) 2 51783032 8274644 = false := by
  change scan (hit4) (10815026 :: downCost.drop 13) 2 51783032 8274644 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 13) 2 51783032 8274644
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 12) 1 41459459 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 11) 2 51783032 8274644 = false := by
  change scan (hit4) (10323573 :: downCost.drop 12) 2 51783032 8274644 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 12) 2 51783032 8274644
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 11) 1 42004795 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 10) 2 51783032 8274644 = false := by
  change scan (hit4) (9778237 :: downCost.drop 11) 2 51783032 8274644 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 11) 2 51783032 8274644
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 10) 1 42199201 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 9) 2 51783032 8274644 = false := by
  change scan (hit4) (9583831 :: downCost.drop 10) 2 51783032 8274644 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 10) 2 51783032 8274644
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 9) 1 43272452 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 8) 2 51783032 8274644 = false := by
  change scan (hit4) (8510580 :: downCost.drop 9) 2 51783032 8274644 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 9) 2 51783032 8274644
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 7) 3 60057676 0 = false := by
  change scan (hit4) (8274644 :: downCost.drop 8) 3 60057676 0 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 8) 3 60057676 0
    (by decide) (by decide) down4Chunk80 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 14) 2 52277409 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 14) 1 41162864 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 13) 2 52277409 7780267 = false := by
  change scan (hit4) (11114545 :: downCost.drop 14) 2 52277409 7780267 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 14) 2 52277409 7780267
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 13) 1 41462383 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 12) 2 52277409 7780267 = false := by
  change scan (hit4) (10815026 :: downCost.drop 13) 2 52277409 7780267 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 13) 2 52277409 7780267
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 12) 1 41953836 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 11) 2 52277409 7780267 = false := by
  change scan (hit4) (10323573 :: downCost.drop 12) 2 52277409 7780267 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 12) 2 52277409 7780267
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 11) 1 42499172 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 10) 2 52277409 7780267 = false := by
  change scan (hit4) (9778237 :: downCost.drop 11) 2 52277409 7780267 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 11) 2 52277409 7780267
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 10) 1 42693578 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 9) 2 52277409 7780267 = false := by
  change scan (hit4) (9583831 :: downCost.drop 10) 2 52277409 7780267 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 10) 2 52277409 7780267
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 9) 1 43766829 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 8) 2 52277409 7780267 = false := by
  change scan (hit4) (8510580 :: downCost.drop 9) 2 52277409 7780267 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 9) 2 52277409 7780267
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 8) 1 44002765 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 7) 2 52277409 7780267 = false := by
  change scan (hit4) (8274644 :: downCost.drop 8) 2 52277409 7780267 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 8) 2 52277409 7780267
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 6) 3 60057676 0 = false := by
  change scan (hit4) (7780267 :: downCost.drop 7) 3 60057676 0 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 7) 3 60057676 0
    (by decide) (by decide) down4Chunk94 down4Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 14) 2 52536162 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 14) 1 41421617 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 13) 2 52536162 7521514 = false := by
  change scan (hit4) (11114545 :: downCost.drop 14) 2 52536162 7521514 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 14) 2 52536162 7521514
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 13) 1 41721136 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 12) 2 52536162 7521514 = false := by
  change scan (hit4) (10815026 :: downCost.drop 13) 2 52536162 7521514 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 13) 2 52536162 7521514
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 12) 1 42212589 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 11) 2 52536162 7521514 = false := by
  change scan (hit4) (10323573 :: downCost.drop 12) 2 52536162 7521514 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 12) 2 52536162 7521514
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 11) 1 42757925 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 10) 2 52536162 7521514 = false := by
  change scan (hit4) (9778237 :: downCost.drop 11) 2 52536162 7521514 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 11) 2 52536162 7521514
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 10) 1 42952331 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 9) 2 52536162 7521514 = false := by
  change scan (hit4) (9583831 :: downCost.drop 10) 2 52536162 7521514 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 10) 2 52536162 7521514
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan (hit4) (downCost.drop 9) 1 44025582 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan (hit4) (downCost.drop 8) 2 52536162 7521514 = false := by
  change scan (hit4) (8510580 :: downCost.drop 9) 2 52536162 7521514 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 9) 2 52536162 7521514
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan (hit4) (downCost.drop 8) 1 44261518 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan (hit4) (downCost.drop 7) 2 52536162 7521514 = false := by
  change scan (hit4) (8274644 :: downCost.drop 8) 2 52536162 7521514 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 8) 2 52536162 7521514
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan (hit4) (downCost.drop 7) 1 44755895 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan (hit4) (downCost.drop 6) 2 52536162 7521514 = false := by
  change scan (hit4) (7780267 :: downCost.drop 7) 2 52536162 7521514 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 7) 2 52536162 7521514
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk128 : scan (hit4) (downCost.drop 5) 3 60057676 0 = false := by
  change scan (hit4) (7521514 :: downCost.drop 6) 3 60057676 0 = false
  exact scan_reassemble (hit4) 7521514 (downCost.drop 6) 3 60057676 0
    (by decide) (by decide) down4Chunk110 down4Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk129 : scan (hit4) (downCost.drop 14) 2 54260663 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk130 : scan (hit4) (downCost.drop 14) 1 43146118 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk131 : scan (hit4) (downCost.drop 13) 2 54260663 5797013 = false := by
  change scan (hit4) (11114545 :: downCost.drop 14) 2 54260663 5797013 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 14) 2 54260663 5797013
    (by decide) (by decide) down4Chunk129 down4Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk132 : scan (hit4) (downCost.drop 13) 1 43445637 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk133 : scan (hit4) (downCost.drop 12) 2 54260663 5797013 = false := by
  change scan (hit4) (10815026 :: downCost.drop 13) 2 54260663 5797013 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 13) 2 54260663 5797013
    (by decide) (by decide) down4Chunk131 down4Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk134 : scan (hit4) (downCost.drop 12) 1 43937090 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk135 : scan (hit4) (downCost.drop 11) 2 54260663 5797013 = false := by
  change scan (hit4) (10323573 :: downCost.drop 12) 2 54260663 5797013 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 12) 2 54260663 5797013
    (by decide) (by decide) down4Chunk133 down4Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk136 : scan (hit4) (downCost.drop 11) 1 44482426 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk137 : scan (hit4) (downCost.drop 10) 2 54260663 5797013 = false := by
  change scan (hit4) (9778237 :: downCost.drop 11) 2 54260663 5797013 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 11) 2 54260663 5797013
    (by decide) (by decide) down4Chunk135 down4Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk138 : scan (hit4) (downCost.drop 10) 1 44676832 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk139 : scan (hit4) (downCost.drop 9) 2 54260663 5797013 = false := by
  change scan (hit4) (9583831 :: downCost.drop 10) 2 54260663 5797013 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 10) 2 54260663 5797013
    (by decide) (by decide) down4Chunk137 down4Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk140 : scan (hit4) (downCost.drop 9) 1 45750083 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk141 : scan (hit4) (downCost.drop 8) 2 54260663 5797013 = false := by
  change scan (hit4) (8510580 :: downCost.drop 9) 2 54260663 5797013 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 9) 2 54260663 5797013
    (by decide) (by decide) down4Chunk139 down4Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk142 : scan (hit4) (downCost.drop 8) 1 45986019 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk143 : scan (hit4) (downCost.drop 7) 2 54260663 5797013 = false := by
  change scan (hit4) (8274644 :: downCost.drop 8) 2 54260663 5797013 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 8) 2 54260663 5797013
    (by decide) (by decide) down4Chunk141 down4Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk144 : scan (hit4) (downCost.drop 7) 1 46480396 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk145 : scan (hit4) (downCost.drop 6) 2 54260663 5797013 = false := by
  change scan (hit4) (7780267 :: downCost.drop 7) 2 54260663 5797013 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 7) 2 54260663 5797013
    (by decide) (by decide) down4Chunk143 down4Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk146 : scan (hit4) (downCost.drop 6) 1 46739149 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk147 : scan (hit4) (downCost.drop 5) 2 54260663 5797013 = false := by
  change scan (hit4) (7521514 :: downCost.drop 6) 2 54260663 5797013 = false
  exact scan_reassemble (hit4) 7521514 (downCost.drop 6) 2 54260663 5797013
    (by decide) (by decide) down4Chunk145 down4Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk148 : scan (hit4) (downCost.drop 4) 3 60057676 0 = false := by
  change scan (hit4) (5797013 :: downCost.drop 5) 3 60057676 0 = false
  exact scan_reassemble (hit4) 5797013 (downCost.drop 5) 3 60057676 0
    (by decide) (by decide) down4Chunk128 down4Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk149 : scan (hit4) (downCost.drop 14) 2 56305888 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk150 : scan (hit4) (downCost.drop 14) 1 45191343 14866333 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk151 : scan (hit4) (downCost.drop 13) 2 56305888 3751788 = false := by
  change scan (hit4) (11114545 :: downCost.drop 14) 2 56305888 3751788 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 14) 2 56305888 3751788
    (by decide) (by decide) down4Chunk149 down4Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk152 : scan (hit4) (downCost.drop 13) 1 45490862 14566814 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk153 : scan (hit4) (downCost.drop 12) 2 56305888 3751788 = false := by
  change scan (hit4) (10815026 :: downCost.drop 13) 2 56305888 3751788 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 13) 2 56305888 3751788
    (by decide) (by decide) down4Chunk151 down4Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk154 : scan (hit4) (downCost.drop 12) 1 45982315 14075361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk155 : scan (hit4) (downCost.drop 11) 2 56305888 3751788 = false := by
  change scan (hit4) (10323573 :: downCost.drop 12) 2 56305888 3751788 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 12) 2 56305888 3751788
    (by decide) (by decide) down4Chunk153 down4Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk156 : scan (hit4) (downCost.drop 11) 1 46527651 13530025 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk157 : scan (hit4) (downCost.drop 10) 2 56305888 3751788 = false := by
  change scan (hit4) (9778237 :: downCost.drop 11) 2 56305888 3751788 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 11) 2 56305888 3751788
    (by decide) (by decide) down4Chunk155 down4Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk158 : scan (hit4) (downCost.drop 10) 1 46722057 13335619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk159 : scan (hit4) (downCost.drop 9) 2 56305888 3751788 = false := by
  change scan (hit4) (9583831 :: downCost.drop 10) 2 56305888 3751788 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 10) 2 56305888 3751788
    (by decide) (by decide) down4Chunk157 down4Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk160 : scan (hit4) (downCost.drop 9) 1 47795308 12262368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk161 : scan (hit4) (downCost.drop 8) 2 56305888 3751788 = false := by
  change scan (hit4) (8510580 :: downCost.drop 9) 2 56305888 3751788 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 9) 2 56305888 3751788
    (by decide) (by decide) down4Chunk159 down4Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk162 : scan (hit4) (downCost.drop 8) 1 48031244 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk163 : scan (hit4) (downCost.drop 7) 2 56305888 3751788 = false := by
  change scan (hit4) (8274644 :: downCost.drop 8) 2 56305888 3751788 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 8) 2 56305888 3751788
    (by decide) (by decide) down4Chunk161 down4Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk164 : scan (hit4) (downCost.drop 7) 1 48525621 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk165 : scan (hit4) (downCost.drop 6) 2 56305888 3751788 = false := by
  change scan (hit4) (7780267 :: downCost.drop 7) 2 56305888 3751788 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 7) 2 56305888 3751788
    (by decide) (by decide) down4Chunk163 down4Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk166 : scan (hit4) (downCost.drop 6) 1 48784374 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk167 : scan (hit4) (downCost.drop 5) 2 56305888 3751788 = false := by
  change scan (hit4) (7521514 :: downCost.drop 6) 2 56305888 3751788 = false
  exact scan_reassemble (hit4) 7521514 (downCost.drop 6) 2 56305888 3751788
    (by decide) (by decide) down4Chunk165 down4Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk168 : scan (hit4) (downCost.drop 5) 1 50508875 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk169 : scan (hit4) (downCost.drop 4) 2 56305888 3751788 = false := by
  change scan (hit4) (5797013 :: downCost.drop 5) 2 56305888 3751788 = false
  exact scan_reassemble (hit4) 5797013 (downCost.drop 5) 2 56305888 3751788
    (by decide) (by decide) down4Chunk167 down4Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk170 : scan (hit4) (downCost.drop 3) 3 60057676 0 = false := by
  change scan (hit4) (3751788 :: downCost.drop 4) 3 60057676 0 = false
  exact scan_reassemble (hit4) 3751788 (downCost.drop 4) 3 60057676 0
    (by decide) (by decide) down4Chunk148 down4Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk171 : scan (hit4) (downCost.drop 14) 2 57065323 2992353 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk172 : scan (hit4) (downCost.drop 14) 1 45950778 14106898 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk173 : scan (hit4) (downCost.drop 13) 2 57065323 2992353 = false := by
  change scan (hit4) (11114545 :: downCost.drop 14) 2 57065323 2992353 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 14) 2 57065323 2992353
    (by decide) (by decide) down4Chunk171 down4Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk174 : scan (hit4) (downCost.drop 13) 1 46250297 13807379 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk175 : scan (hit4) (downCost.drop 12) 2 57065323 2992353 = false := by
  change scan (hit4) (10815026 :: downCost.drop 13) 2 57065323 2992353 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 13) 2 57065323 2992353
    (by decide) (by decide) down4Chunk173 down4Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk176 : scan (hit4) (downCost.drop 12) 1 46741750 13315926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk177 : scan (hit4) (downCost.drop 11) 2 57065323 2992353 = false := by
  change scan (hit4) (10323573 :: downCost.drop 12) 2 57065323 2992353 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 12) 2 57065323 2992353
    (by decide) (by decide) down4Chunk175 down4Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk178 : scan (hit4) (downCost.drop 11) 1 47287086 12770590 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk179 : scan (hit4) (downCost.drop 10) 2 57065323 2992353 = false := by
  change scan (hit4) (9778237 :: downCost.drop 11) 2 57065323 2992353 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 11) 2 57065323 2992353
    (by decide) (by decide) down4Chunk177 down4Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk180 : scan (hit4) (downCost.drop 10) 1 47481492 12576184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk181 : scan (hit4) (downCost.drop 9) 2 57065323 2992353 = false := by
  change scan (hit4) (9583831 :: downCost.drop 10) 2 57065323 2992353 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 10) 2 57065323 2992353
    (by decide) (by decide) down4Chunk179 down4Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk182 : scan (hit4) (downCost.drop 9) 1 48554743 11502933 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk183 : scan (hit4) (downCost.drop 8) 2 57065323 2992353 = false := by
  change scan (hit4) (8510580 :: downCost.drop 9) 2 57065323 2992353 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 9) 2 57065323 2992353
    (by decide) (by decide) down4Chunk181 down4Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk184 : scan (hit4) (downCost.drop 8) 1 48790679 11266997 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk185 : scan (hit4) (downCost.drop 7) 2 57065323 2992353 = false := by
  change scan (hit4) (8274644 :: downCost.drop 8) 2 57065323 2992353 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 8) 2 57065323 2992353
    (by decide) (by decide) down4Chunk183 down4Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk186 : scan (hit4) (downCost.drop 7) 1 49285056 10772620 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk187 : scan (hit4) (downCost.drop 6) 2 57065323 2992353 = false := by
  change scan (hit4) (7780267 :: downCost.drop 7) 2 57065323 2992353 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 7) 2 57065323 2992353
    (by decide) (by decide) down4Chunk185 down4Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk188 : scan (hit4) (downCost.drop 6) 1 49543809 10513867 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk189 : scan (hit4) (downCost.drop 5) 2 57065323 2992353 = false := by
  change scan (hit4) (7521514 :: downCost.drop 6) 2 57065323 2992353 = false
  exact scan_reassemble (hit4) 7521514 (downCost.drop 6) 2 57065323 2992353
    (by decide) (by decide) down4Chunk187 down4Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk190 : scan (hit4) (downCost.drop 5) 1 51268310 8789366 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk191 : scan (hit4) (downCost.drop 4) 2 57065323 2992353 = false := by
  change scan (hit4) (5797013 :: downCost.drop 5) 2 57065323 2992353 = false
  exact scan_reassemble (hit4) 5797013 (downCost.drop 5) 2 57065323 2992353
    (by decide) (by decide) down4Chunk189 down4Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk192 : scan (hit4) (downCost.drop 4) 1 53313535 6744141 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk193 : scan (hit4) (downCost.drop 3) 2 57065323 2992353 = false := by
  change scan (hit4) (3751788 :: downCost.drop 4) 2 57065323 2992353 = false
  exact scan_reassemble (hit4) 3751788 (downCost.drop 4) 2 57065323 2992353
    (by decide) (by decide) down4Chunk191 down4Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk194 : scan (hit4) (downCost.drop 2) 3 60057676 0 = false := by
  change scan (hit4) (2992353 :: downCost.drop 3) 3 60057676 0 = false
  exact scan_reassemble (hit4) 2992353 (downCost.drop 3) 3 60057676 0
    (by decide) (by decide) down4Chunk170 down4Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk195 : scan (hit4) (downCost.drop 14) 2 57460409 2597267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk196 : scan (hit4) (downCost.drop 14) 1 46345864 13711812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk197 : scan (hit4) (downCost.drop 13) 2 57460409 2597267 = false := by
  change scan (hit4) (11114545 :: downCost.drop 14) 2 57460409 2597267 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 14) 2 57460409 2597267
    (by decide) (by decide) down4Chunk195 down4Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk198 : scan (hit4) (downCost.drop 13) 1 46645383 13412293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk199 : scan (hit4) (downCost.drop 12) 2 57460409 2597267 = false := by
  change scan (hit4) (10815026 :: downCost.drop 13) 2 57460409 2597267 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 13) 2 57460409 2597267
    (by decide) (by decide) down4Chunk197 down4Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk200 : scan (hit4) (downCost.drop 12) 1 47136836 12920840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk201 : scan (hit4) (downCost.drop 11) 2 57460409 2597267 = false := by
  change scan (hit4) (10323573 :: downCost.drop 12) 2 57460409 2597267 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 12) 2 57460409 2597267
    (by decide) (by decide) down4Chunk199 down4Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk202 : scan (hit4) (downCost.drop 11) 1 47682172 12375504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk203 : scan (hit4) (downCost.drop 10) 2 57460409 2597267 = false := by
  change scan (hit4) (9778237 :: downCost.drop 11) 2 57460409 2597267 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 11) 2 57460409 2597267
    (by decide) (by decide) down4Chunk201 down4Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk204 : scan (hit4) (downCost.drop 10) 1 47876578 12181098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk205 : scan (hit4) (downCost.drop 9) 2 57460409 2597267 = false := by
  change scan (hit4) (9583831 :: downCost.drop 10) 2 57460409 2597267 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 10) 2 57460409 2597267
    (by decide) (by decide) down4Chunk203 down4Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk206 : scan (hit4) (downCost.drop 9) 1 48949829 11107847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk207 : scan (hit4) (downCost.drop 8) 2 57460409 2597267 = false := by
  change scan (hit4) (8510580 :: downCost.drop 9) 2 57460409 2597267 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 9) 2 57460409 2597267
    (by decide) (by decide) down4Chunk205 down4Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk208 : scan (hit4) (downCost.drop 8) 1 49185765 10871911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk209 : scan (hit4) (downCost.drop 7) 2 57460409 2597267 = false := by
  change scan (hit4) (8274644 :: downCost.drop 8) 2 57460409 2597267 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 8) 2 57460409 2597267
    (by decide) (by decide) down4Chunk207 down4Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk210 : scan (hit4) (downCost.drop 7) 1 49680142 10377534 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk211 : scan (hit4) (downCost.drop 6) 2 57460409 2597267 = false := by
  change scan (hit4) (7780267 :: downCost.drop 7) 2 57460409 2597267 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 7) 2 57460409 2597267
    (by decide) (by decide) down4Chunk209 down4Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk212 : scan (hit4) (downCost.drop 6) 1 49938895 10118781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk213 : scan (hit4) (downCost.drop 5) 2 57460409 2597267 = false := by
  change scan (hit4) (7521514 :: downCost.drop 6) 2 57460409 2597267 = false
  exact scan_reassemble (hit4) 7521514 (downCost.drop 6) 2 57460409 2597267
    (by decide) (by decide) down4Chunk211 down4Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk214 : scan (hit4) (downCost.drop 5) 1 51663396 8394280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk215 : scan (hit4) (downCost.drop 4) 2 57460409 2597267 = false := by
  change scan (hit4) (5797013 :: downCost.drop 5) 2 57460409 2597267 = false
  exact scan_reassemble (hit4) 5797013 (downCost.drop 5) 2 57460409 2597267
    (by decide) (by decide) down4Chunk213 down4Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk216 : scan (hit4) (downCost.drop 4) 1 53708621 6349055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk217 : scan (hit4) (downCost.drop 3) 2 57460409 2597267 = false := by
  change scan (hit4) (3751788 :: downCost.drop 4) 2 57460409 2597267 = false
  exact scan_reassemble (hit4) 3751788 (downCost.drop 4) 2 57460409 2597267
    (by decide) (by decide) down4Chunk215 down4Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk218 : scan (hit4) (downCost.drop 3) 1 54468056 5589620 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk219 : scan (hit4) (downCost.drop 2) 2 57460409 2597267 = false := by
  change scan (hit4) (2992353 :: downCost.drop 3) 2 57460409 2597267 = false
  exact scan_reassemble (hit4) 2992353 (downCost.drop 3) 2 57460409 2597267
    (by decide) (by decide) down4Chunk217 down4Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk220 : scan (hit4) (downCost.drop 1) 3 60057676 0 = false := by
  change scan (hit4) (2597267 :: downCost.drop 2) 3 60057676 0 = false
  exact scan_reassemble (hit4) 2597267 (downCost.drop 2) 3 60057676 0
    (by decide) (by decide) down4Chunk194 down4Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk221 : scan (hit4) (downCost.drop 14) 2 58282230 1775446 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk222 : scan (hit4) (downCost.drop 14) 1 47167685 12889991 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk223 : scan (hit4) (downCost.drop 13) 2 58282230 1775446 = false := by
  change scan (hit4) (11114545 :: downCost.drop 14) 2 58282230 1775446 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 14) 2 58282230 1775446
    (by decide) (by decide) down4Chunk221 down4Chunk222

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk224 : scan (hit4) (downCost.drop 13) 1 47467204 12590472 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk225 : scan (hit4) (downCost.drop 12) 2 58282230 1775446 = false := by
  change scan (hit4) (10815026 :: downCost.drop 13) 2 58282230 1775446 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 13) 2 58282230 1775446
    (by decide) (by decide) down4Chunk223 down4Chunk224

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk226 : scan (hit4) (downCost.drop 12) 1 47958657 12099019 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk227 : scan (hit4) (downCost.drop 11) 2 58282230 1775446 = false := by
  change scan (hit4) (10323573 :: downCost.drop 12) 2 58282230 1775446 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 12) 2 58282230 1775446
    (by decide) (by decide) down4Chunk225 down4Chunk226

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk228 : scan (hit4) (downCost.drop 11) 1 48503993 11553683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk229 : scan (hit4) (downCost.drop 10) 2 58282230 1775446 = false := by
  change scan (hit4) (9778237 :: downCost.drop 11) 2 58282230 1775446 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 11) 2 58282230 1775446
    (by decide) (by decide) down4Chunk227 down4Chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk230 : scan (hit4) (downCost.drop 10) 1 48698399 11359277 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk231 : scan (hit4) (downCost.drop 9) 2 58282230 1775446 = false := by
  change scan (hit4) (9583831 :: downCost.drop 10) 2 58282230 1775446 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 10) 2 58282230 1775446
    (by decide) (by decide) down4Chunk229 down4Chunk230

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk232 : scan (hit4) (downCost.drop 9) 1 49771650 10286026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk233 : scan (hit4) (downCost.drop 8) 2 58282230 1775446 = false := by
  change scan (hit4) (8510580 :: downCost.drop 9) 2 58282230 1775446 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 9) 2 58282230 1775446
    (by decide) (by decide) down4Chunk231 down4Chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk234 : scan (hit4) (downCost.drop 8) 1 50007586 10050090 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk235 : scan (hit4) (downCost.drop 7) 2 58282230 1775446 = false := by
  change scan (hit4) (8274644 :: downCost.drop 8) 2 58282230 1775446 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 8) 2 58282230 1775446
    (by decide) (by decide) down4Chunk233 down4Chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk236 : scan (hit4) (downCost.drop 7) 1 50501963 9555713 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk237 : scan (hit4) (downCost.drop 6) 2 58282230 1775446 = false := by
  change scan (hit4) (7780267 :: downCost.drop 7) 2 58282230 1775446 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 7) 2 58282230 1775446
    (by decide) (by decide) down4Chunk235 down4Chunk236

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk238 : scan (hit4) (downCost.drop 6) 1 50760716 9296960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk239 : scan (hit4) (downCost.drop 5) 2 58282230 1775446 = false := by
  change scan (hit4) (7521514 :: downCost.drop 6) 2 58282230 1775446 = false
  exact scan_reassemble (hit4) 7521514 (downCost.drop 6) 2 58282230 1775446
    (by decide) (by decide) down4Chunk237 down4Chunk238

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk240 : scan (hit4) (downCost.drop 5) 1 52485217 7572459 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk241 : scan (hit4) (downCost.drop 4) 2 58282230 1775446 = false := by
  change scan (hit4) (5797013 :: downCost.drop 5) 2 58282230 1775446 = false
  exact scan_reassemble (hit4) 5797013 (downCost.drop 5) 2 58282230 1775446
    (by decide) (by decide) down4Chunk239 down4Chunk240

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk242 : scan (hit4) (downCost.drop 4) 1 54530442 5527234 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk243 : scan (hit4) (downCost.drop 3) 2 58282230 1775446 = false := by
  change scan (hit4) (3751788 :: downCost.drop 4) 2 58282230 1775446 = false
  exact scan_reassemble (hit4) 3751788 (downCost.drop 4) 2 58282230 1775446
    (by decide) (by decide) down4Chunk241 down4Chunk242

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk244 : scan (hit4) (downCost.drop 3) 1 55289877 4767799 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk245 : scan (hit4) (downCost.drop 2) 2 58282230 1775446 = false := by
  change scan (hit4) (2992353 :: downCost.drop 3) 2 58282230 1775446 = false
  exact scan_reassemble (hit4) 2992353 (downCost.drop 3) 2 58282230 1775446
    (by decide) (by decide) down4Chunk243 down4Chunk244

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk246 : scan (hit4) (downCost.drop 2) 1 55684963 4372713 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk247 : scan (hit4) (downCost.drop 1) 2 58282230 1775446 = false := by
  change scan (hit4) (2597267 :: downCost.drop 2) 2 58282230 1775446 = false
  exact scan_reassemble (hit4) 2597267 (downCost.drop 2) 2 58282230 1775446
    (by decide) (by decide) down4Chunk245 down4Chunk246

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 60057676 0 = false := by
  change scan (hit4) (1775446 :: downCost.drop 1) 3 60057676 0 = false
  exact scan_reassemble (hit4) 1775446 (downCost.drop 1) 3 60057676 0
    (by decide) (by decide) down4Chunk220 down4Chunk247

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 140582102 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 140582102 80301222 3 4 7365066 20243546 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([1775446,2597267,2992353] : List ℕ).toFinset downCost.toFinset 3 2992353 7365066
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := SparseExchangePoints.answer
