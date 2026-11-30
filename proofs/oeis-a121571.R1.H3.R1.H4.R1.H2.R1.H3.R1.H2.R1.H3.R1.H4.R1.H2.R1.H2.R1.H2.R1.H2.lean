import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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


private def downCost : List ℕ := [460808,1775446,2597267,2992353,3751788,5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 140121294+80762030 := by decide +kernel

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
private def hit3 (q : ℕ) : Bool := (if q < 22202977 then (if q < 11462291 then (if q < 6716095 then (if q < 4585668 then (if q < 3210849 then (if q < 2689833 then (if q < 2463314 then (if q < 2378281 then (if q < 2281798 then (if q < 2267742 then (q == 2244840) else (q == 2267742)) else (if q < 2285929 then (q == 2281798) else (q == 2285929))) else (if q < 2410591 then (if q < 2403054 then (q == 2378281) else (q == 2403054)) else (if q < 2438541 then (q == 2410591) else (q == 2438541)))) else (if q < 2593717 then (if q < 2501859 then (if q < 2470851 then (q == 2463314) else (q == 2470851)) else (if q < 2582494 then (q == 2501859) else (q == 2582494))) else (if q < 2634226 then (if q < 2631616 then (q == 2593717) else (q == 2631616)) else (if q < 2635160 then (q == 2634226) else (if q < 2662395 then (q == 2635160) else (q == 2662395)))))) else (if q < 3017889 then (if q < 2876159 then (if q < 2746060 then (if q < 2715059 then (q == 2689833) else (q == 2715059)) else (if q < 2865240 then (q == 2746060) else (q == 2865240))) else (if q < 2946733 then (if q < 2896469 then (q == 2876159) else (q == 2896469)) else (if q < 2967698 then (q == 2946733) else (if q < 2992924 then (q == 2967698) else (q == 2992924))))) else (if q < 3051139 then (if q < 3034638 then (if q < 3034390 then (q == 3017889) else (q == 3034390)) else (if q < 3043115 then (q == 3034638) else (q == 3043115))) else (if q < 3066700 then (if q < 3059163 then (q == 3051139) else (q == 3059163)) else (if q < 3076589 then (q == 3066700) else (if q < 3186076 then (q == 3076589) else (q == 3186076))))))) else (if q < 3906677 then (if q < 3422979 then (if q < 3252006 then (if q < 3226998 then (if q < 3218386 then (q == 3210849) else (q == 3218386)) else (if q < 3247875 then (q == 3226998) else (q == 3247875))) else (if q < 3275670 then (if q < 3264624 then (q == 3252006) else (q == 3264624)) else (if q < 3332641 then (q == 3275670) else (if q < 3409930 then (q == 3332641) else (q == 3409930))))) else (if q < 3620209 then (if q < 3493595 then (if q < 3483239 then (q == 3422979) else (q == 3483239)) else (if q < 3606105 then (q == 3493595) else (q == 3606105))) else (if q < 3680469 then (if q < 3644004 then (q == 3620209) else (q == 3644004)) else (if q < 3690747 then (q == 3680469) else (if q < 3851070 then (q == 3690747) else (q == 3851070)))))) else (if q < 4113313 then (if q < 4053053 then (if q < 3959121 then (if q < 3920733 then (q == 3906677) else (q == 3920733)) else (if q < 4017216 then (q == 3959121) else (q == 4017216))) else (if q < 4079088 then (if q < 4077476 then (q == 4053053) else (q == 4077476)) else (if q < 4079533 then (q == 4079088) else (if q < 4097475 then (q == 4079533) else (q == 4097475))))) else (if q < 4276318 then (if q < 4168278 then (if q < 4164147 then (q == 4113313) else (q == 4164147)) else (if q < 4230774 then (q == 4168278) else (q == 4230774))) else (if q < 4428004 then (if q < 4351551 then (q == 4276318) else (q == 4351551)) else (if q < 4503894 then (q == 4428004) else (if q < 4520643 then (q == 4503894) else (q == 4520643)))))))) else (if q < 5502293 then (if q < 4941512 then (if q < 4709162 then (if q < 4656824 then (if q < 4633993 then (if q < 4623074 then (q == 4585668) else (q == 4623074)) else (if q < 4639823 then (q == 4633993) else (q == 4639823))) else (if q < 4673325 then (if q < 4666303 then (q == 4656824) else (q == 4666303)) else (if q < 4682050 then (q == 4673325) else (q == 4682050)))) else (if q < 4860848 then (if q < 4825011 then (if q < 4719724 then (q == 4709162) else (q == 4719724)) else (if q < 4834423 then (q == 4825011) else (q == 4834423))) else (if q < 4863460 then (if q < 4863458 then (q == 4860848) else (q == 4863458)) else (if q < 4916739 then (q == 4863460) else (if q < 4933488 then (q == 4916739) else (q == 4933488)))))) else (if q < 5193989 then (if q < 5050253 then (if q < 5025027 then (if q < 4949049 then (q == 4941512) else (q == 4949049)) else (if q < 5033504 then (q == 5025027) else (q == 5033504))) else (if q < 5091921 then (if q < 5085287 then (q == 5050253) else (q == 5085287)) else (if q < 5116492 then (q == 5091921) else (if q < 5176752 then (q == 5116492) else (q == 5176752))))) else (if q < 5363939 then (if q < 5268178 then (if q < 5251429 then (q == 5193989) else (q == 5251429)) else (if q < 5295932 then (q == 5268178) else (q == 5295932))) else (if q < 5389970 then (if q < 5375833 then (q == 5363939) else (q == 5375833)) else (if q < 5450230 then (q == 5389970) else (if q < 5467259 then (q == 5450230) else (q == 5467259))))))) else (if q < 6046079 then (if q < 5706362 then (if q < 5589597 then (if q < 5545392 then (if q < 5527519 then (q == 5502293) else (q == 5527519)) else (if q < 5573096 then (q == 5545392) else (q == 5573096))) else (if q < 5610995 then (if q < 5598056 then (q == 5589597) else (q == 5598056)) else (if q < 5678691 then (q == 5610995) else (if q < 5681136 then (q == 5678691) else (q == 5681136))))) else (if q < 5875921 then (if q < 5832822 then (if q < 5803082 then (q == 5706362) else (q == 5803082)) else (if q < 5841459 then (q == 5832822) else (q == 5841459))) else (if q < 5926112 then (if q < 5924287 then (q == 5875921) else (q == 5924287)) else (if q < 5961437 then (q == 5926112) else (if q < 5990486 then (q == 5961437) else (q == 5990486)))))) else (if q < 6292927 then (if q < 6158667 then (if q < 6136862 then (if q < 6123368 then (q == 6046079) else (q == 6123368)) else (if q < 6142829 then (q == 6136862) else (q == 6142829))) else (if q < 6197765 then (if q < 6197122 then (q == 6158667) else (q == 6197122)) else (if q < 6262009 then (q == 6197765) else (if q < 6272928 then (q == 6262009) else (q == 6272928))))) else (if q < 6591511 then (if q < 6473358 then (if q < 6308765 then (q == 6292927) else (q == 6308765)) else (if q < 6555674 then (q == 6473358) else (q == 6555674))) else (if q < 6691322 then (if q < 6672439 then (q == 6591511) else (q == 6672439)) else (if q < 6699346 then (q == 6691322) else (if q < 6706883 then (q == 6699346) else (q == 6706883))))))))) else (if q < 9229780 then (if q < 7736020 then (if q < 7258182 then (if q < 6950210 then (if q < 6890364 then (if q < 6792971 then (if q < 6723632 then (q == 6716095) else (q == 6723632)) else (if q < 6853847 then (q == 6792971) else (q == 6853847))) else (if q < 6944657 then (if q < 6915176 then (q == 6890364) else (q == 6915176)) else (if q < 6947267 then (q == 6944657) else (q == 6947267)))) else (if q < 7058912 then (if q < 6998841 then (if q < 6975436 then (q == 6950210) else (q == 6975436)) else (if q < 7002874 then (q == 6998841) else (q == 7002874))) else (if q < 7149250 then (if q < 7059101 then (q == 7058912) else (q == 7059101)) else (if q < 7178281 then (q == 7149250) else (if q < 7209510 then (q == 7178281) else (q == 7209510)))))) else (if q < 7565047 then (if q < 7372204 then (if q < 7330930 then (if q < 7280739 then (q == 7258182) else (q == 7280739)) else (if q < 7347431 then (q == 7330930) else (q == 7347431))) else (if q < 7440619 then (if q < 7379741 then (q == 7372204) else (q == 7379741)) else (if q < 7560916 then (q == 7440619) else (if q < 7563485 then (q == 7560916) else (q == 7563485))))) else (if q < 7645682 then (if q < 7588711 then (if q < 7571285 then (q == 7565047) else (q == 7571285)) else (if q < 7602721 then (q == 7588711) else (q == 7602721))) else (if q < 7697745 then (if q < 7654950 then (q == 7645682) else (q == 7654950)) else (if q < 7719271 then (q == 7697745) else (if q < 7722971 then (q == 7719271) else (q == 7722971))))))) else (if q < 8392574 then (if q < 8258830 then (if q < 7928428 then (if q < 7806636 then (if q < 7805359 then (q == 7736020) else (q == 7805359)) else (if q < 7916501 then (q == 7806636) else (q == 7916501))) else (if q < 7957045 then (if q < 7933250 then (q == 7928428) else (q == 7933250)) else (if q < 8005717 then (q == 7957045) else (if q < 8188154 then (q == 8005717) else (q == 8188154))))) else (if q < 8345818 then (if q < 8330257 then (if q < 8313508 then (q == 8258830) else (q == 8313508)) else (if q < 8338281 then (q == 8330257) else (q == 8338281))) else (if q < 8350256 then (if q < 8349345 then (q == 8345818) else (q == 8349345)) else (if q < 8366094 then (q == 8350256) else (if q < 8392129 then (q == 8366094) else (q == 8392129)))))) else (if q < 8969865 then (if q < 8756675 then (if q < 8589359 then (if q < 8410516 then (q == 8392574) else (q == 8410516)) else (if q < 8675320 then (q == 8589359) else (q == 8675320))) else (if q < 8820838 then (if q < 8816935 then (q == 8756675) else (q == 8816935)) else (if q < 8936115 then (q == 8820838) else (if q < 8937656 then (q == 8936115) else (q == 8937656))))) else (if q < 9016016 then (if q < 9006365 then (if q < 8986366 then (q == 8969865) else (q == 8986366)) else (if q < 9007539 then (q == 9006365) else (q == 9007539))) else (if q < 9032765 then (if q < 9022203 then (q == 9016016) else (q == 9022203)) else (if q < 9116241 then (q == 9032765) else (if q < 9176501 then (q == 9116241) else (q == 9176501)))))))) else (if q < 10395610 then (if q < 9687708 then (if q < 9412784 then (if q < 9338068 then (if q < 9262090 then (if q < 9254553 then (q == 9229780) else (q == 9254553)) else (if q < 9321319 then (q == 9262090) else (q == 9321319))) else (if q < 9358206 then (if q < 9346545 then (q == 9338068) else (q == 9346545)) else (if q < 9404962 then (q == 9358206) else (q == 9404962)))) else (if q < 9564470 then (if q < 9453634 then (if q < 9429533 then (q == 9412784) else (q == 9429533)) else (if q < 9555436 then (q == 9453634) else (q == 9555436))) else (if q < 9636071 then (if q < 9628614 then (q == 9564470) else (q == 9628614)) else (if q < 9663648 then (q == 9636071) else (if q < 9686262 then (q == 9663648) else (q == 9686262)))))) else (if q < 9823971 then (if q < 9763551 then (if q < 9703011 then (if q < 9688874 then (q == 9687708) else (q == 9688874)) else (if q < 9755074 then (q == 9703011) else (q == 9755074))) else (if q < 9780300 then (if q < 9772350 then (q == 9763551) else (q == 9772350)) else (if q < 9798173 then (q == 9780300) else (if q < 9815334 then (q == 9798173) else (q == 9815334))))) else (if q < 9994177 then (if q < 9924036 then (if q < 9858433 then (q == 9823971) else (q == 9858433)) else (if q < 9988280 then (q == 9924036) else (q == 9988280))) else (if q < 10154500 then (if q < 10141179 then (q == 9994177) else (q == 10141179)) else (if q < 10274478 then (q == 10154500) else (if q < 10359120 then (q == 10274478) else (q == 10359120))))))) else (if q < 10985480 then (if q < 10575050 then (if q < 10449903 then (if q < 10433154 then (if q < 10411183 then (q == 10395610) else (q == 10411183)) else (if q < 10436409 then (q == 10433154) else (q == 10436409))) else (if q < 10455870 then (if q < 10454282 then (q == 10449903) else (q == 10454282)) else (if q < 10471708 then (q == 10455870) else (if q < 10571506 then (q == 10471708) else (q == 10571506))))) else (if q < 10868715 then (if q < 10654951 then (if q < 10605968 then (q == 10575050) else (q == 10605968)) else (if q < 10836359 then (q == 10654951) else (q == 10836359))) else (if q < 10904552 then (if q < 10888714 then (q == 10868715) else (q == 10888714)) else (if q < 10904647 then (q == 10904552) else (if q < 10960254 then (q == 10904647) else (q == 10960254)))))) else (if q < 11211468 then (if q < 11106012 then (if q < 11019924 then (if q < 11012387 then (q == 10985480) else (q == 11012387)) else (if q < 11051719 then (q == 11019924) else (q == 11051719))) else (if q < 11166890 then (if q < 11166888 then (q == 11106012) else (q == 11166888)) else (if q < 11202991 then (q == 11166890) else (if q < 11203405 then (q == 11202991) else (q == 11203405))))) else (if q < 11311882 then (if q < 11263251 then (if q < 11228217 then (q == 11211468) else (q == 11228217)) else (if q < 11295133 then (q == 11263251) else (q == 11295133))) else (if q < 11371953 then (if q < 11325197 then (q == 11311882) else (q == 11325197)) else (if q < 11402486 then (q == 11371953) else (if q < 11445542 then (q == 11402486) else (q == 11445542)))))))))) else (if q < 16423447 then (if q < 13999303 then (if q < 12658859 then (if q < 12019423 then (if q < 11859100 then (if q < 11583894 then (if q < 11545997 then (if q < 11510963 then (q == 11462291) else (q == 11510963)) else (if q < 11571223 then (q == 11545997) else (q == 11571223))) else (if q < 11693400 then (if q < 11654699 then (q == 11583894) else (q == 11654699)) else (if q < 11753660 then (q == 11693400) else (q == 11753660)))) else (if q < 11914425 then (if q < 11884326 then (if q < 11876526 then (q == 11859100) else (q == 11876526)) else (if q < 11899013 then (q == 11884326) else (q == 11899013))) else (if q < 11917035 then (if q < 11915762 then (q == 11914425) else (q == 11915762)) else (if q < 11967991 then (q == 11917035) else (if q < 12010786 then (q == 11967991) else (q == 12010786)))))) else (if q < 12318758 then (if q < 12167072 then (if q < 12072089 then (if q < 12032312 then (q == 12019423) else (q == 12032312)) else (if q < 12118400 then (q == 12072089) else (q == 12118400))) else (if q < 12229542 then (if q < 12170666 then (q == 12167072) else (q == 12170666)) else (if q < 12241469 then (q == 12229542) else (if q < 12293532 then (q == 12241469) else (q == 12293532))))) else (if q < 12511611 then (if q < 12349509 then (if q < 12336631 then (q == 12318758) else (q == 12336631)) else (if q < 12501195 then (q == 12349509) else (q == 12501195))) else (if q < 12626549 then (if q < 12571871 then (q == 12511611) else (q == 12571871)) else (if q < 12646548 then (q == 12626549) else (if q < 12651322 then (q == 12646548) else (q == 12651322))))))) else (if q < 13362342 then (if q < 13069716 then (if q < 12850403 then (if q < 12663297 then (if q < 12662386 then (q == 12658859) else (q == 12662386)) else (if q < 12803350 then (q == 12663297) else (q == 12803350))) else (if q < 12934068 then (if q < 12920168 then (q == 12850403) else (q == 12920168)) else (if q < 12988361 then (q == 12934068) else (if q < 13031811 then (q == 12988361) else (q == 13031811))))) else (if q < 13268797 then (if q < 13133879 then (if q < 13084477 then (q == 13069716) else (q == 13084477)) else (if q < 13250697 then (q == 13133879) else (q == 13250697))) else (if q < 13319406 then (if q < 13303831 then (q == 13268797) else (q == 13303831)) else (if q < 13320580 then (q == 13319406) else (if q < 13329057 then (q == 13320580) else (q == 13329057)))))) else (if q < 13725825 then (if q < 13550885 then (if q < 13429282 then (if q < 13412533 then (q == 13362342) else (q == 13412533)) else (if q < 13537948 then (q == 13429282) else (q == 13537948))) else (if q < 13634360 then (if q < 13618583 then (q == 13550885) else (q == 13618583)) else (if q < 13667703 then (q == 13634360) else (if q < 13671247 then (q == 13667703) else (q == 13671247))))) else (if q < 13916429 then (if q < 13766675 then (if q < 13741449 then (q == 13725825) else (q == 13741449)) else (if q < 13868477 then (q == 13766675) else (q == 13868477))) else (if q < 13941655 then (if q < 13924906 then (q == 13916429) else (q == 13924906)) else (if q < 13949112 then (q == 13941655) else (if q < 13976689 then (q == 13949112) else (q == 13976689)))))))) else (if q < 15273295 then (if q < 14708651 then (if q < 14111214 then (if q < 14076592 then (if q < 14051366 then (if q < 14000749 then (q == 13999303) else (q == 14000749)) else (if q < 14068115 then (q == 14051366) else (q == 14068115))) else (if q < 14085391 then (if q < 14076752 then (q == 14076592) else (q == 14076752)) else (if q < 14094465 then (q == 14085391) else (q == 14094465)))) else (if q < 14301321 then (if q < 14231858 then (if q < 14137012 then (q == 14111214) else (q == 14137012)) else (if q < 14285483 then (q == 14231858) else (q == 14285483))) else (if q < 14393960 then (if q < 14366118 then (q == 14301321) else (q == 14366118)) else (if q < 14454220 then (q == 14393960) else (if q < 14691902 then (q == 14454220) else (q == 14691902)))))) else (if q < 14967992 then (if q < 14767323 then (if q < 14732861 then (if q < 14724224 then (q == 14708651) else (q == 14724224)) else (if q < 14746195 then (q == 14732861) else (q == 14746195))) else (if q < 14887159 then (if q < 14884547 then (q == 14767323) else (q == 14884547)) else (if q < 14907732 then (q == 14887159) else (if q < 14942766 then (q == 14907732) else (q == 14942766))))) else (if q < 15089140 then (if q < 15050069 then (if q < 14998802 then (q == 14967992) else (q == 14998802)) else (if q < 15051468 then (q == 15050069) else (q == 15051468))) else (if q < 15149400 then (if q < 15115620 then (q == 15089140) else (q == 15115620)) else (if q < 15201755 then (q == 15149400) else (if q < 15217688 then (q == 15201755) else (q == 15217688))))))) else (if q < 15807255 then (if q < 15634694 then (if q < 15499283 then (if q < 15419671 then (if q < 15364760 then (q == 15273295) else (q == 15364760)) else (if q < 15479931 then (q == 15419671) else (q == 15479931))) else (if q < 15524509 then (if q < 15516032 then (q == 15499283) else (q == 15516032)) else (if q < 15563841 then (q == 15524509) else (if q < 15608174 then (q == 15563841) else (q == 15608174))))) else (if q < 15715527 then (if q < 15675912 then (if q < 15638238 then (q == 15634694) else (q == 15638238)) else (if q < 15690301 then (q == 15675912) else (q == 15690301))) else (if q < 15745249 then (if q < 15733400 then (q == 15715527) else (q == 15733400)) else (if q < 15758583 then (q == 15745249) else (if q < 15798778 then (q == 15758583) else (q == 15798778)))))) else (if q < 16075780 then (if q < 15896937 then (if q < 15859038 then (if q < 15824004 then (q == 15807255) else (q == 15824004)) else (if q < 15896935 then (q == 15859038) else (q == 15896935))) else (if q < 15967740 then (if q < 15899547 then (q == 15896937) else (q == 15899547)) else (if q < 15989692 then (q == 15967740) else (if q < 16006441 then (q == 15989692) else (q == 16006441))))) else (if q < 16227466 then (if q < 16172141 then (if q < 16151794 then (q == 16075780) else (q == 16151794)) else (if q < 16212054 then (q == 16172141) else (q == 16212054))) else (if q < 16332021 then (if q < 16230076 then (q == 16227466) else (q == 16230076)) else (if q < 16332464 then (q == 16332021) else (if q < 16385130 then (q == 16332464) else (q == 16385130))))))))) else (if q < 19364509 then (if q < 17850989 then (if q < 17163444 then (if q < 16662550 then (if q < 16606573 then (if q < 16480113 then (if q < 16454887 then (q == 16423447) else (q == 16454887)) else (if q < 16483707 then (q == 16480113) else (q == 16483707))) else (if q < 16647082 then (if q < 16615210 then (q == 16606573) else (q == 16615210)) else (if q < 16649672 then (q == 16647082) else (q == 16649672)))) else (if q < 17056131 then (if q < 16824652 then (if q < 16807903 then (q == 16662550) else (q == 16807903)) else (if q < 16959589 then (q == 16824652) else (q == 16959589))) else (if q < 17082611 then (if q < 17079556 then (q == 17056131) else (q == 17079556)) else (if q < 17116391 then (q == 17082611) else (if q < 17138218 then (q == 17116391) else (q == 17138218)))))) else (if q < 17581838 then (if q < 17344852 then (if q < 17233209 then (if q < 17172949 then (q == 17163444) else (q == 17172949)) else (if q < 17247109 then (q == 17233209) else (q == 17247109))) else (if q < 17397518 then (if q < 17344854 then (q == 17344852) else (q == 17344854)) else (if q < 17446190 then (q == 17397518) else (if q < 17556612 then (q == 17446190) else (q == 17556612))))) else (if q < 17675383 then (if q < 17627598 then (if q < 17616872 then (q == 17581838) else (q == 17616872)) else (if q < 17628627 then (q == 17627598) else (q == 17628627))) else (if q < 17725574 then (if q < 17712240 then (q == 17675383) else (q == 17712240)) else (if q < 17790729 then (q == 17725574) else (if q < 17829058 then (q == 17790729) else (q == 17829058))))))) else (if q < 18527473 then (if q < 18212721 then (if q < 17958129 then (if q < 17871364 then (if q < 17863926 then (q == 17850989) else (q == 17863926)) else (if q < 17931624 then (q == 17871364) else (q == 17931624))) else (if q < 18054490 then (if q < 17980744 then (q == 17958129) else (q == 17980744)) else (if q < 18092389 then (q == 18054490) else (if q < 18094999 then (q == 18092389) else (q == 18094999))))) else (if q < 18364407 then (if q < 18229470 then (if q < 18214370 then (q == 18212721) else (q == 18214370)) else (if q < 18237947 then (q == 18229470) else (q == 18237947))) else (if q < 18389793 then (if q < 18373044 then (q == 18364407) else (q == 18373044)) else (if q < 18407506 then (q == 18389793) else (if q < 18446838 then (q == 18407506) else (q == 18446838)))))) else (if q < 19106780 then (if q < 18690252 then (if q < 18598524 then (if q < 18544899 then (q == 18527473) else (q == 18544899)) else (if q < 18679159 then (q == 18598524) else (q == 18679159))) else (if q < 18961905 then (if q < 18707001 then (q == 18690252) else (q == 18707001)) else (if q < 19004943 then (q == 18961905) else (if q < 19045902 then (q == 19004943) else (q == 19045902))))) else (if q < 19204024 then (if q < 19195547 then (if q < 19139940 then (q == 19106780) else (q == 19139940)) else (if q < 19200200 then (q == 19195547) else (q == 19200200))) else (if q < 19255807 then (if q < 19220773 then (q == 19204024) else (q == 19220773)) else (if q < 19311843 then (q == 19255807) else (if q < 19363110 then (q == 19311843) else (q == 19363110)))))))) else (if q < 20719739 then (if q < 20011979 then (if q < 19796049 then (if q < 19428661 then (if q < 19402181 then (if q < 19385432 then (q == 19364509) else (q == 19385432)) else (if q < 19402183 then (q == 19402181) else (q == 19402183))) else (if q < 19711407 then (if q < 19594589 then (q == 19428661) else (q == 19594589)) else (if q < 19715963 then (q == 19711407) else (if q < 19732712 then (q == 19715963) else (q == 19732712))))) else (if q < 19876882 then (if q < 19851656 then (if q < 19812324 then (q == 19796049) else (q == 19812324)) else (if q < 19854315 then (q == 19851656) else (q == 19854315))) else (if q < 19972204 then (if q < 19947735 then (q == 19876882) else (q == 19947735)) else (if q < 19988953 then (q == 19972204) else (if q < 20003342 then (q == 19988953) else (q == 20003342)))))) else (if q < 20209978 then (if q < 20095070 then (if q < 20058290 then (if q < 20046441 then (q == 20011979) else (q == 20046441)) else (if q < 20058292 then (q == 20058290) else (q == 20058292))) else (if q < 20120296 then (if q < 20111819 then (q == 20095070) else (q == 20111819)) else (if q < 20149718 then (q == 20120296) else (if q < 20152328 then (q == 20149718) else (q == 20152328))))) else (if q < 20388821 then (if q < 20302733 then (if q < 20212588 then (q == 20209978) else (q == 20212588)) else (if q < 20329187 then (q == 20302733) else (q == 20329187))) else (if q < 20464835 then (if q < 20409822 then (q == 20388821) else (q == 20409822)) else (if q < 20584802 then (q == 20464835) else (if q < 20645062 then (q == 20584802) else (q == 20645062))))))) else (if q < 21485990 then (if q < 21190589 then (if q < 20808437 then (if q < 20767928 then (if q < 20736488 then (q == 20719739) else (q == 20736488)) else (if q < 20805827 then (q == 20767928) else (q == 20805827))) else (if q < 20960123 then (if q < 20928251 then (q == 20808437) else (q == 20928251)) else (if q < 21024367 then (q == 20960123) else (if q < 21120944 then (q == 21024367) else (q == 21120944))))) else (if q < 21369172 then (if q < 21352423 then (if q < 21302232 then (q == 21190589) else (q == 21302232)) else (if q < 21354898 then (q == 21352423) else (q == 21354898))) else (if q < 21395652 then (if q < 21392597 then (q == 21369172) else (q == 21392597)) else (if q < 21451259 then (q == 21395652) else (if q < 21469241 then (q == 21451259) else (q == 21469241)))))) else (if q < 21940639 then (if q < 21678398 then (if q < 21611139 then (if q < 21597635 then (q == 21485990) else (q == 21597635)) else (if q < 21657895 then (q == 21611139) else (q == 21657895))) else (if q < 21759231 then (if q < 21734005 then (q == 21678398) else (q == 21734005)) else (if q < 21869653 then (q == 21759231) else (if q < 21938124 then (q == 21869653) else (q == 21938124))))) else (if q < 22087021 then (if q < 21941668 then (if q < 21940641 then (q == 21940639) else (q == 21940641)) else (if q < 22025281 then (q == 21941668) else (q == 22025281))) else (if q < 22142099 then (if q < 22103770 then (q == 22087021) else (q == 22103770)) else (if q < 22167656 then (q == 22142099) else (if q < 22184405 then (q == 22167656) else (q == 22184405))))))))))) else (if q < 36946763 then (if q < 29425882 then (if q < 25863920 then (if q < 24024448 then (if q < 23108176 then (if q < 22527411 then (if q < 22405430 then (if q < 22271170 then (if q < 22253744 then (q == 22202977) else (q == 22253744)) else (if q < 22358674 then (q == 22271170) else (q == 22358674))) else (if q < 22467151 then (if q < 22408040 then (q == 22405430) else (q == 22408040)) else (if q < 22525762 then (q == 22467151) else (q == 22525762)))) else (if q < 22759879 then (if q < 22688176 then (if q < 22686085 then (q == 22527411) else (q == 22686085)) else (if q < 22690786 then (q == 22688176) else (q == 22690786))) else (if q < 22950512 then (if q < 22840514 then (q == 22759879) else (q == 22840514)) else (if q < 22991358 then (q == 22950512) else (if q < 23003293 then (q == 22991358) else (q == 23003293)))))) else (if q < 23508588 then (if q < 23386041 then (if q < 23274946 then (if q < 23123260 then (q == 23108176) else (q == 23123260)) else (if q < 23359561 then (q == 23274946) else (q == 23359561))) else (if q < 23436232 then (if q < 23419821 then (q == 23386041) else (q == 23419821)) else (if q < 23452981 then (q == 23436232) else (if q < 23491839 then (q == 23452981) else (q == 23491839))))) else (if q < 23715224 then (if q < 23698473 then (if q < 23517065 then (q == 23508588) else (q == 23517065)) else (if q < 23698475 then (q == 23698473) else (q == 23698475))) else (if q < 23836827 then (if q < 23806591 then (q == 23715224) else (q == 23806591)) else (if q < 23907630 then (q == 23836827) else (if q < 24015670 then (q == 23907630) else (q == 24015670))))))) else (if q < 24642228 then (if q < 24311073 then (if q < 24164697 then (if q < 24109090 then (if q < 24029004 then (q == 24024448) else (q == 24029004)) else (if q < 24136093 then (q == 24109090) else (q == 24136093))) else (if q < 24169968 then (if q < 24167356 then (q == 24164697) else (q == 24167356)) else (if q < 24224985 then (q == 24169968) else (if q < 24285245 then (q == 24224985) else (q == 24285245))))) else (if q < 24408111 then (if q < 24371333 then (if q < 24325020 then (q == 24311073) else (q == 24325020)) else (if q < 24398429 then (q == 24371333) else (q == 24398429))) else (if q < 24448620 then (if q < 24446010 then (q == 24408111) else (q == 24446010)) else (if q < 24462759 then (q == 24448620) else (if q < 24465369 then (q == 24462759) else (q == 24465369)))))) else (if q < 25284744 then (if q < 24917503 then (if q < 24881094 then (if q < 24722863 then (q == 24642228) else (q == 24722863)) else (if q < 24897843 then (q == 24881094) else (q == 24897843))) else (if q < 25075167 then (if q < 25032780 then (q == 24917503) else (q == 25032780)) else (if q < 25118868 then (q == 25075167) else (if q < 25121478 then (q == 25118868) else (q == 25121478))))) else (if q < 25503630 then (if q < 25337410 then (if q < 25337408 then (q == 25284744) else (q == 25337408)) else (if q < 25443370 then (q == 25337410) else (q == 25443370))) else (if q < 25665464 then (if q < 25615273 then (q == 25503630) else (q == 25615273)) else (if q < 25667939 then (q == 25665464) else (if q < 25782282 then (q == 25667939) else (q == 25782282)))))))) else (if q < 27436301 then (if q < 26455758 then (if q < 26047046 then (if q < 25920636 then (if q < 25898019 then (if q < 25893927 then (q == 25863920) else (q == 25893927)) else (if q < 25910676 then (q == 25898019) else (q == 25910676))) else (if q < 25991439 then (if q < 25924180 then (q == 25920636) else (q == 25924180)) else (if q < 26032279 then (q == 25991439) else (q == 26032279)))) else (if q < 26193422 then (if q < 26087555 then (if q < 26084945 then (q == 26047046) else (q == 26084945)) else (if q < 26099479 then (q == 26087555) else (q == 26099479))) else (if q < 26253682 then (if q < 26251165 then (q == 26193422) else (q == 26251165)) else (if q < 26365420 then (q == 26253682) else (if q < 26400062 then (q == 26365420) else (q == 26400062)))))) else (if q < 26933024 then (if q < 26566785 then (if q < 26516018 then (if q < 26480697 then (q == 26455758) else (q == 26480697)) else (if q < 26520029 then (q == 26516018) else (q == 26520029))) else (if q < 26763443 then (if q < 26671715 then (q == 26566785) else (q == 26671715)) else (if q < 26780192 then (q == 26763443) else (if q < 26849531 then (q == 26780192) else (q == 26849531))))) else (if q < 27263553 then (if q < 27003827 then (if q < 27001217 then (q == 26933024) else (q == 27001217)) else (if q < 27111867 then (q == 27003827) else (q == 27111867))) else (if q < 27342073 then (if q < 27304399 then (q == 27263553) else (q == 27304399)) else (if q < 27368553 then (q == 27342073) else (if q < 27421217 then (q == 27368553) else (q == 27421217))))))) else (if q < 28422749 then (if q < 27998182 then (if q < 27699082 then (if q < 27655853 then (if q < 27532862 then (q == 27436301) else (q == 27532862)) else (if q < 27672602 then (q == 27655853) else (q == 27672602))) else (if q < 27804880 then (if q < 27749273 then (q == 27699082) else (q == 27749273)) else (if q < 27951256 then (q == 27804880) else (if q < 27981828 then (q == 27951256) else (q == 27981828))))) else (if q < 28119632 then (if q < 28089608 then (if q < 28011516 then (q == 27998182) else (q == 28011516)) else (if q < 28116088 then (q == 28089608) else (q == 28116088))) else (if q < 28328711 then (if q < 28149868 then (q == 28119632) else (q == 28149868)) else (if q < 28380941 then (q == 28328711) else (if q < 28402378 then (q == 28380941) else (q == 28402378)))))) else (if q < 28761661 then (if q < 28607365 then (if q < 28483009 then (if q < 28449134 then (q == 28422749) else (q == 28449134)) else (if q < 28538026 then (q == 28483009) else (q == 28538026))) else (if q < 28711470 then (if q < 28624114 then (q == 28607365) else (q == 28624114)) else (if q < 28745717 then (q == 28711470) else (if q < 28759051 then (q == 28745717) else (q == 28759051))))) else (if q < 29128476 then (if q < 28994216 then (if q < 28900015 then (q == 28761661) else (q == 28900015)) else (if q < 29078858 then (q == 28994216) else (q == 29078858))) else (if q < 29230544 then (if q < 29194135 then (q == 29128476) else (q == 29194135)) else (if q < 29294788 then (q == 29230544) else (if q < 29388208 then (q == 29294788) else (q == 29388208))))))))) else (if q < 33213056 then (if q < 31162572 then (if q < 30345320 then (if q < 30081991 then (if q < 29650451 then (if q < 29590191 then (if q < 29537525 then (q == 29425882) else (q == 29537525)) else (if q < 29597785 then (q == 29590191) else (q == 29597785))) else (if q < 29756411 then (if q < 29739662 then (q == 29650451) else (q == 29739662)) else (if q < 29880531 then (q == 29756411) else (q == 29880531)))) else (if q < 30193634 then (if q < 30173417 then (if q < 30160212 then (q == 30081991) else (q == 30160212)) else (if q < 30176961 then (q == 30173417) else (q == 30176961))) else (if q < 30211060 then (if q < 30206968 then (q == 30193634) else (q == 30206968)) else (if q < 30233677 then (q == 30211060) else (if q < 30246300 then (q == 30233677) else (q == 30246300)))))) else (if q < 30678461 then (if q < 30412520 then (if q < 30397986 then (if q < 30347932 then (q == 30345320) else (q == 30347932)) else (if q < 30400596 then (q == 30397986) else (q == 30400596))) else (if q < 30489714 then (if q < 30438270 then (q == 30412520) else (q == 30438270)) else (if q < 30506463 then (q == 30489714) else (if q < 30628066 then (q == 30506463) else (q == 30628066))))) else (if q < 30833070 then (if q < 30768799 then (if q < 30752050 then (q == 30678461) else (q == 30752050)) else (if q < 30829526 then (q == 30768799) else (q == 30829526))) else (if q < 31076484 then (if q < 30961207 then (q == 30833070) else (q == 30961207)) else (if q < 31094379 then (q == 31076484) else (if q < 31095467 then (q == 31094379) else (q == 31095467))))))) else (if q < 32294869 then (if q < 31841914 then (if q < 31424908 then (if q < 31246065 then (if q < 31185805 then (q == 31162572) else (q == 31185805)) else (if q < 31378597 then (q == 31246065) else (q == 31378597))) else (if q < 31638365 then (if q < 31621334 then (q == 31424908) else (q == 31621334)) else (if q < 31655114 then (q == 31638365) else (if q < 31681594 then (q == 31655114) else (q == 31681594))))) else (if q < 32075983 then (if q < 31964340 then (if q < 31845903 then (q == 31841914) else (q == 31845903)) else (if q < 31968894 then (q == 31964340) else (q == 31968894))) else (if q < 32250963 then (if q < 32128649 then (q == 32075983) else (q == 32128649)) else (if q < 32264297 then (q == 32250963) else (if q < 32277443 then (q == 32264297) else (q == 32277443)))))) else (if q < 32711875 then (if q < 32402649 then (if q < 32385900 then (if q < 32311223 then (q == 32294869) else (q == 32311223)) else (if q < 32390985 then (q == 32385900) else (q == 32390985))) else (if q < 32429129 then (if q < 32405261 then (q == 32402649) else (q == 32405261)) else (if q < 32633722 then (q == 32429129) else (if q < 32693982 then (q == 32633722) else (q == 32693982))))) else (if q < 32920406 then (if q < 32719041 then (if q < 32715419 then (q == 32711875) else (q == 32715419)) else (if q < 32735790 then (q == 32719041) else (q == 32735790))) else (if q < 33058758 then (if q < 32976728 then (q == 32920406) else (q == 32976728)) else (if q < 33061370 then (q == 33058758) else (if q < 33152796 then (q == 33061370) else (q == 33152796)))))))) else (if q < 35065091 then (if q < 34159792 then (if q < 33738923 then (if q < 33391899 then (if q < 33289831 then (if q < 33277300 then (q == 33213056) else (q == 33277300)) else (if q < 33307257 then (q == 33289831) else (q == 33307257))) else (if q < 33607829 then (if q < 33441517 then (q == 33391899) else (q == 33441517)) else (if q < 33722174 then (q == 33607829) else (if q < 33724263 then (q == 33722174) else (q == 33724263))))) else (if q < 33886483 then (if q < 33833817 then (if q < 33808905 then (q == 33738923) else (q == 33808905)) else (if q < 33850566 then (q == 33833817) else (q == 33850566))) else (if q < 34024835 then (if q < 33903232 then (q == 33886483) else (q == 33903232)) else (if q < 34052703 then (q == 34024835) else (if q < 34133312 then (q == 34052703) else (q == 34133312)))))) else (if q < 34559341 then (if q < 34395032 then (if q < 34334772 then (if q < 34193572 then (q == 34159792) else (q == 34193572)) else (if q < 34357976 then (q == 34334772) else (q == 34357976))) else (if q < 34473253 then (if q < 34469709 then (q == 34395032) else (q == 34469709)) else (if q < 34486458 then (q == 34473253) else (if q < 34506675 then (q == 34486458) else (q == 34506675))))) else (if q < 34751311 then (if q < 34660973 then (if q < 34600713 then (q == 34559341) else (q == 34600713)) else (if q < 34734562 then (q == 34660973) else (q == 34734562))) else (if q < 34802755 then (if q < 34789421 then (q == 34751311) else (q == 34789421)) else (if q < 34941107 then (q == 34802755) else (if q < 34943719 then (q == 34941107) else (q == 34943719))))))) else (if q < 35951406 then (if q < 35408508 then (if q < 35256822 then (if q < 35172180 then (if q < 35142567 then (q == 35065091) else (q == 35142567)) else (if q < 35203445 then (q == 35172180) else (q == 35203445))) else (if q < 35347160 then (if q < 35274248 then (q == 35256822) else (q == 35274248)) else (if q < 35361109 then (q == 35347160) else (if q < 35407420 then (q == 35361109) else (q == 35407420))))) else (if q < 35691254 then (if q < 35482097 then (if q < 35472752 then (q == 35408508) else (q == 35472752)) else (if q < 35498846 then (q == 35482097) else (q == 35498846))) else (if q < 35891146 then (if q < 35691638 then (q == 35691254) else (q == 35691638)) else (if q < 35917626 then (q == 35891146) else (if q < 35934375 then (q == 35917626) else (q == 35934375)))))) else (if q < 36564004 then (if q < 36277381 then (if q < 36154955 then (if q < 36108644 then (q == 35951406) else (q == 36108644)) else (if q < 36217121 then (q == 36154955) else (q == 36217121))) else (if q < 36389024 then (if q < 36373497 then (q == 36277381) else (q == 36373497)) else (if q < 36441690 then (q == 36389024) else (if q < 36547255 then (q == 36441690) else (q == 36547255))))) else (if q < 36701553 then (if q < 36651362 then (if q < 36590484 then (q == 36564004) else (q == 36590484)) else (if q < 36698941 then (q == 36651362) else (q == 36698941))) else (if q < 36718302 then (if q < 36704026 then (q == 36701553) else (q == 36704026)) else (if q < 36873230 then (q == 36718302) else (if q < 36930014 then (q == 36873230) else (q == 36930014)))))))))) else (if q < 45977196 then (if q < 41014594 then (if q < 38897005 then (if q < 37974955 then (if q < 37374411 then (if q < 37139171 then (if q < 37032082 then (if q < 37024916 then (q == 36946763) else (q == 37024916)) else (if q < 37121032 then (q == 37032082) else (q == 37121032))) else (if q < 37289769 then (if q < 37229509 then (q == 37139171) else (q == 37229509)) else (if q < 37314151 then (q == 37289769) else (q == 37314151)))) else (if q < 37530081 then (if q < 37449088 then (if q < 37398897 then (q == 37374411) else (q == 37398897)) else (if q < 37465837 then (q == 37449088) else (q == 37465837))) else (if q < 37590341 then (if q < 37556561 then (q == 37530081) else (q == 37556561)) else (if q < 37602872 then (q == 37590341) else (if q < 37885618 then (q == 37602872) else (q == 37885618)))))) else (if q < 38429604 then (if q < 38146858 then (if q < 38037304 then (if q < 38035215 then (q == 37974955) else (q == 38035215)) else (if q < 38121946 then (q == 38037304) else (q == 38121946))) else (if q < 38199524 then (if q < 38186190 then (q == 38146858) else (q == 38186190)) else (if q < 38337876 then (q == 38199524) else (if q < 38340488 then (q == 38337876) else (q == 38340488))))) else (if q < 38631064 then (if q < 38472833 then (if q < 38446353 then (q == 38429604) else (q == 38446353)) else (if q < 38568949 then (q == 38472833) else (q == 38568949))) else (if q < 38671017 then (if q < 38647813 then (q == 38631064) else (q == 38647813)) else (if q < 38708691 then (q == 38671017) else (if q < 38782750 then (q == 38708691) else (q == 38782750))))))) else (if q < 39795138 then (if q < 39456226 then (if q < 39088023 then (if q < 38987343 then (if q < 38913754 then (q == 38897005) else (q == 38913754)) else (if q < 39047603 then (q == 38987343) else (q == 39047603))) else (if q < 39196500 then (if q < 39102462 then (q == 39088023) else (q == 39102462)) else (if q < 39256760 then (q == 39196500) else (if q < 39364800 then (q == 39256760) else (q == 39364800))))) else (if q < 39613890 then (if q < 39516486 then (if q < 39485221 then (q == 39456226) else (q == 39485221)) else (if q < 39569863 then (q == 39516486) else (q == 39569863))) else (if q < 39660201 then (if q < 39643452 then (q == 39613890) else (q == 39643452)) else (if q < 39674150 then (q == 39660201) else (if q < 39785793 then (q == 39674150) else (q == 39785793)))))) else (if q < 40513413 then (if q < 40112335 then (if q < 40004295 then (if q < 39852609 then (q == 39795138) else (q == 39852609)) else (if q < 40068539 then (q == 40004295) else (q == 40068539))) else (if q < 40230667 then (if q < 40204187 then (q == 40112335) else (q == 40204187)) else (if q < 40269999 then (q == 40230667) else (if q < 40421685 then (q == 40269999) else (q == 40421685))))) else (if q < 40686538 then (if q < 40535940 then (if q < 40530162 then (q == 40513413) else (q == 40530162)) else (if q < 40626278 then (q == 40535940) else (q == 40626278))) else (if q < 40904143 then (if q < 40860296 then (q == 40686538) else (q == 40860296)) else (if q < 40954334 then (q == 40904143) else (if q < 40964403 then (q == 40954334) else (q == 40964403)))))))) else (if q < 43438738 then (if q < 41869602 then (if q < 41525801 then (if q < 41282387 then (if q < 41243055 then (if q < 41186271 then (q == 41014594) else (q == 41186271)) else (if q < 41247149 then (q == 41243055) else (q == 41247149))) else (if q < 41434073 then (if q < 41381409 then (q == 41282387) else (q == 41381409)) else (if q < 41452212 then (q == 41434073) else (q == 41452212)))) else (if q < 41627192 then (if q < 41560252 then (if q < 41542550 then (q == 41525801) else (q == 41542550)) else (if q < 41610443 then (q == 41560252) else (q == 41610443))) else (if q < 41762129 then (if q < 41711938 then (q == 41627192) else (q == 41711938)) else (if q < 41826373 then (q == 41762129) else (if q < 41843122 then (q == 41826373) else (q == 41843122)))))) else (if q < 42881990 then (if q < 42287996 then (if q < 42152348 then (if q < 41994684 then (q == 41869602) else (q == 41994684)) else (if q < 42198659 then (q == 42152348) else (q == 42198659))) else (if q < 42593269 then (if q < 42499231 then (q == 42287996) else (q == 42499231)) else (if q < 42653529 then (q == 42593269) else (if q < 42742645 then (q == 42653529) else (q == 42742645))))) else (if q < 43164736 then (if q < 43004983 then (if q < 42944105 then (q == 42881990) else (q == 42944105)) else (if q < 43021732 then (q == 43004983) else (q == 43021732))) else (if q < 43249378 then (if q < 43210046 then (q == 43164736) else (q == 43210046)) else (if q < 43300384 then (q == 43249378) else (if q < 43401064 then (q == 43300384) else (q == 43401064))))))) else (if q < 44848981 then (if q < 43926931 then (if q < 43617581 then (if q < 43492792 then (if q < 43442601 then (q == 43438738) else (q == 43442601)) else (if q < 43509541 then (q == 43492792) else (q == 43509541))) else (if q < 43752518 then (if q < 43677841 then (q == 43617581) else (q == 43677841)) else (if q < 43769267 then (q == 43752518) else (if q < 43910182 then (q == 43769267) else (q == 43910182))))) else (if q < 44381580 then (if q < 44094847 then (if q < 43956493 then (q == 43926931) else (q == 43956493)) else (if q < 44165650 then (q == 44094847) else (q == 44165650))) else (if q < 44583040 then (if q < 44425376 then (q == 44381580) else (q == 44425376)) else (if q < 44643918 then (q == 44583040) else (if q < 44826454 then (q == 44643918) else (q == 44826454)))))) else (if q < 45499930 then (if q < 45131727 then (if q < 44922570 then (if q < 44886655 then (q == 44848981) else (q == 44886655)) else (if q < 44939319 then (q == 44922570) else (q == 44939319))) else (if q < 45217184 then (if q < 45200435 then (q == 45131727) else (q == 45200435)) else (if q < 45267375 then (q == 45217184) else (if q < 45391453 then (q == 45267375) else (q == 45391453))))) else (if q < 45634190 then (if q < 45560190 then (if q < 45542764 then (q == 45499930) else (q == 45542764)) else (if q < 45595428 then (q == 45560190) else (q == 45595428))) else (if q < 45838842 then (if q < 45694450 then (q == 45634190) else (q == 45694450)) else (if q < 45873293 then (q == 45838842) else (if q < 45923484 then (q == 45873293) else (q == 45923484))))))))) else (if q < 53495988 then (if q < 49552808 then (if q < 47755642 then (if q < 46906310 then (if q < 46307725 then (if q < 46156039 then (if q < 46139414 then (q == 45977196) else (q == 46139414)) else (if q < 46290299 then (q == 46156039) else (q == 46290299))) else (if q < 46839370 then (if q < 46465389 then (q == 46307725) else (q == 46465389)) else (if q < 46889561 then (q == 46839370) else (q == 46889561)))) else (if q < 47477777 then (if q < 47318024 then (if q < 47257764 then (q == 46906310) else (q == 47257764)) else (if q < 47425113 then (q == 47318024) else (q == 47425113))) else (if q < 47600093 then (if q < 47562419 then (q == 47477777) else (q == 47562419)) else (if q < 47735030 then (q == 47600093) else (if q < 47751779 then (q == 47735030) else (q == 47751779)))))) else (if q < 48896699 then (if q < 48065559 then (if q < 47913873 then (if q < 47805833 then (q == 47755642) else (q == 47805833)) else (if q < 47930622 then (q == 47913873) else (q == 47930622))) else (if q < 48223223 then (if q < 48172648 then (q == 48065559) else (q == 48172648)) else (if q < 48347628 then (q == 48223223) else (if q < 48407888 then (q == 48347628) else (q == 48407888))))) else (if q < 49235611 then (if q < 49182947 then (if q < 48956959 then (q == 48896699) else (q == 48956959)) else (if q < 49199696 then (q == 49182947) else (q == 49199696))) else (if q < 49444768 then (if q < 49373965 then (q == 49235611) else (q == 49373965)) else (if q < 49482442 then (q == 49444768) else (if q < 49513476 then (q == 49482442) else (q == 49513476))))))) else (if q < 51435157 then (if q < 50229977 then (if q < 49812971 then (if q < 49795545 then (if q < 49704494 then (q == 49552808) else (q == 49704494)) else (if q < 49796222 then (q == 49795545) else (q == 49796222))) else (if q < 49930482 then (if q < 49855805 then (q == 49812971) else (q == 49855805)) else (if q < 49947231 then (q == 49930482) else (if q < 50138551 then (q == 49947231) else (q == 50138551))))) else (if q < 50821882 then (if q < 50469080 then (if q < 50290237 then (q == 50229977) else (q == 50290237)) else (if q < 50603340 then (q == 50469080) else (q == 50603340))) else (if q < 51152411 then (if q < 50886086 then (q == 50821882) else (q == 50886086)) else (if q < 51202602 then (q == 51152411) else (if q < 51240276 then (q == 51202602) else (q == 51240276)))))) else (if q < 52226914 then (if q < 51738154 then (if q < 51570805 then (if q < 51569417 then (q == 51435157) else (q == 51569417)) else (if q < 51677894 then (q == 51570805) else (q == 51677894))) else (if q < 51913134 then (if q < 51896385 then (q == 51738154) else (q == 51896385)) else (if q < 51987811 then (q == 51913134) else (if q < 52048071 then (q == 51987811) else (q == 52048071))))) else (if q < 52660669 then (if q < 52485689 then (if q < 52334003 then (q == 52226914) else (q == 52334003)) else (if q < 52643920 then (q == 52485689) else (q == 52643920))) else (if q < 53192991 then (if q < 52879211 then (q == 52660669) else (q == 52879211)) else (if q < 53209740 then (q == 53192991) else (if q < 53435728 then (q == 53209740) else (q == 53435728)))))))) else (if q < 57748769 then (if q < 55199127 then (if q < 54109263 then (if q < 53778734 then (if q < 53626746 then (if q < 53535320 then (q == 53495988) else (q == 53535320)) else (if q < 53687006 then (q == 53626746) else (q == 53687006))) else (if q < 53865849 then (if q < 53795483 then (q == 53778734) else (q == 53795483)) else (if q < 54091837 then (q == 53865849) else (if q < 54108586 then (q == 54091837) else (q == 54108586))))) else (if q < 54451592 then (if q < 54282855 then (if q < 54243523 then (q == 54109263) else (q == 54243523)) else (if q < 54391332 then (q == 54282855) else (q == 54391332))) else (if q < 54543018 then (if q < 54526269 then (q == 54451592) else (q == 54526269)) else (if q < 55074663 then (q == 54543018) else (if q < 55134923 then (q == 55074663) else (q == 55134923)))))) else (if q < 56165204 then (if q < 55748198 then (if q < 55553317 then (if q < 55417669 then (q == 55199127) else (q == 55417669)) else (if q < 55730772 then (q == 55553317) else (q == 55730772))) else (if q < 55974186 then (if q < 55882458 then (q == 55748198) else (q == 55882458)) else (if q < 55990935 then (q == 55974186) else (if q < 56149166 then (q == 55990935) else (q == 56149166))))) else (if q < 56956961 then (if q < 56300852 then (if q < 56209426 then (q == 56165204) else (q == 56209426)) else (if q < 56647044 then (q == 56300852) else (q == 56647044))) else (if q < 57192252 then (if q < 57175503 then (q == 56956961) else (q == 57175503)) else (if q < 57506032 then (q == 57192252) else (if q < 57613121 then (q == 57506032) else (q == 57613121))))))) else (if q < 60326559 then (if q < 58687624 then (if q < 57939787 then (if q < 57848361 then (if q < 57788101 then (q == 57748769) else (q == 57788101)) else (if q < 57923038 then (q == 57848361) else (q == 57923038))) else (if q < 58091775 then (if q < 58031515 then (q == 57939787) else (q == 58031515)) else (if q < 58404878 then (q == 58091775) else (if q < 58595896 then (q == 58404878) else (q == 58595896))))) else (if q < 59387704 then (if q < 58839310 then (if q < 58704373 then (q == 58687624) else (q == 58704373)) else (if q < 59370955 then (q == 58839310) else (q == 59370955))) else (if q < 59730710 then (if q < 59670450 then (q == 59387704) else (q == 59670450)) else (if q < 60043813 then (q == 59730710) else (if q < 60287227 then (q == 60043813) else (q == 60287227)))))) else (if q < 62344556 then (if q < 61488544 then (if q < 60478245 then (if q < 60462207 then (q == 60326559) else (q == 60462207)) else (if q < 61428284 then (q == 60478245) else (q == 61428284))) else (if q < 62084393 then (if q < 61926162 then (q == 61488544) else (q == 61926162)) else (if q < 62101142 then (q == 62084393) else (if q < 62236079 then (q == 62101142) else (q == 62236079))))) else (if q < 63983491 then (if q < 63683996 then (if q < 63000665 then (q == 62344556) else (q == 63000665)) else (if q < 63966742 then (q == 63683996) else (q == 63966742))) else (if q < 65741325 then (if q < 64639600 then (q == 63983491) else (q == 64639600)) else (if q < 66397434 then (q == 65741325) else (if q < 68279783 then (q == 66397434) else (q == 68279783))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up3Chunk0 : scan (rejectedDemand queries 140121294 2236254 hit3) (upCost.drop 1) 3 78525776 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up3Chunk1 : scan (rejectedDemand queries 140121294 2236254 hit3) (upCost.drop 1) 2 76043595 2482181 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up3 : scan (rejectedDemand queries 140121294 2236254 hit3) (upCost.drop 0) 3 78525776 0 = false := by
  change scan (rejectedDemand queries 140121294 2236254 hit3) (2482181 :: upCost.drop 1) 3 78525776 0 = false
  exact scan_reassemble (rejectedDemand queries 140121294 2236254 hit3) 2482181 (upCost.drop 1) 3 78525776 0
    (by decide) (by decide) up3Chunk0 up3Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk0 : scan hit3 (downCost.drop 15) 2 68279783 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk1 : scan hit3 (downCost.drop 15) 1 57165238 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk2 : scan hit3 (downCost.drop 14) 2 68279783 0 = false := by
  change scan hit3 (11114545 :: downCost.drop 15) 2 68279783 0 = false
  exact scan_reassemble hit3 11114545 (downCost.drop 15) 2 68279783 0
    (by decide) (by decide) down3Chunk0 down3Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk3 : scan hit3 (downCost.drop 14) 1 57464757 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk4 : scan hit3 (downCost.drop 13) 2 68279783 0 = false := by
  change scan hit3 (10815026 :: downCost.drop 14) 2 68279783 0 = false
  exact scan_reassemble hit3 10815026 (downCost.drop 14) 2 68279783 0
    (by decide) (by decide) down3Chunk2 down3Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk5 : scan hit3 (downCost.drop 13) 1 57956210 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk6 : scan hit3 (downCost.drop 12) 2 68279783 0 = false := by
  change scan hit3 (10323573 :: downCost.drop 13) 2 68279783 0 = false
  exact scan_reassemble hit3 10323573 (downCost.drop 13) 2 68279783 0
    (by decide) (by decide) down3Chunk4 down3Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk7 : scan hit3 (downCost.drop 12) 1 58501546 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk8 : scan hit3 (downCost.drop 11) 2 68279783 0 = false := by
  change scan hit3 (9778237 :: downCost.drop 12) 2 68279783 0 = false
  exact scan_reassemble hit3 9778237 (downCost.drop 12) 2 68279783 0
    (by decide) (by decide) down3Chunk6 down3Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk9 : scan hit3 (downCost.drop 11) 1 58695952 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk10 : scan hit3 (downCost.drop 10) 2 68279783 0 = false := by
  change scan hit3 (9583831 :: downCost.drop 11) 2 68279783 0 = false
  exact scan_reassemble hit3 9583831 (downCost.drop 11) 2 68279783 0
    (by decide) (by decide) down3Chunk8 down3Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk11 : scan hit3 (downCost.drop 10) 1 59769203 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk12 : scan hit3 (downCost.drop 9) 2 68279783 0 = false := by
  change scan hit3 (8510580 :: downCost.drop 10) 2 68279783 0 = false
  exact scan_reassemble hit3 8510580 (downCost.drop 10) 2 68279783 0
    (by decide) (by decide) down3Chunk10 down3Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk13 : scan hit3 (downCost.drop 9) 1 60005139 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk14 : scan hit3 (downCost.drop 8) 2 68279783 0 = false := by
  change scan hit3 (8274644 :: downCost.drop 9) 2 68279783 0 = false
  exact scan_reassemble hit3 8274644 (downCost.drop 9) 2 68279783 0
    (by decide) (by decide) down3Chunk12 down3Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk15 : scan hit3 (downCost.drop 8) 1 60499516 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk16 : scan hit3 (downCost.drop 7) 2 68279783 0 = false := by
  change scan hit3 (7780267 :: downCost.drop 8) 2 68279783 0 = false
  exact scan_reassemble hit3 7780267 (downCost.drop 8) 2 68279783 0
    (by decide) (by decide) down3Chunk14 down3Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk17 : scan hit3 (downCost.drop 7) 1 60758269 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk18 : scan hit3 (downCost.drop 6) 2 68279783 0 = false := by
  change scan hit3 (7521514 :: downCost.drop 7) 2 68279783 0 = false
  exact scan_reassemble hit3 7521514 (downCost.drop 7) 2 68279783 0
    (by decide) (by decide) down3Chunk16 down3Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk19 : scan hit3 (downCost.drop 6) 1 62482770 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk20 : scan hit3 (downCost.drop 5) 2 68279783 0 = false := by
  change scan hit3 (5797013 :: downCost.drop 6) 2 68279783 0 = false
  exact scan_reassemble hit3 5797013 (downCost.drop 6) 2 68279783 0
    (by decide) (by decide) down3Chunk18 down3Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk21 : scan hit3 (downCost.drop 5) 1 64527995 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk22 : scan hit3 (downCost.drop 4) 2 68279783 0 = false := by
  change scan hit3 (3751788 :: downCost.drop 5) 2 68279783 0 = false
  exact scan_reassemble hit3 3751788 (downCost.drop 5) 2 68279783 0
    (by decide) (by decide) down3Chunk20 down3Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk23 : scan hit3 (downCost.drop 4) 1 65287430 2992353 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk24 : scan hit3 (downCost.drop 3) 2 68279783 0 = false := by
  change scan hit3 (2992353 :: downCost.drop 4) 2 68279783 0 = false
  exact scan_reassemble hit3 2992353 (downCost.drop 4) 2 68279783 0
    (by decide) (by decide) down3Chunk22 down3Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk25 : scan hit3 (downCost.drop 3) 1 65682516 2597267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk26 : scan hit3 (downCost.drop 2) 2 68279783 0 = false := by
  change scan hit3 (2597267 :: downCost.drop 3) 2 68279783 0 = false
  exact scan_reassemble hit3 2597267 (downCost.drop 3) 2 68279783 0
    (by decide) (by decide) down3Chunk24 down3Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk27 : scan hit3 (downCost.drop 2) 1 66504337 1775446 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk28 : scan hit3 (downCost.drop 1) 2 68279783 0 = false := by
  change scan hit3 (1775446 :: downCost.drop 2) 2 68279783 0 = false
  exact scan_reassemble hit3 1775446 (downCost.drop 2) 2 68279783 0
    (by decide) (by decide) down3Chunk26 down3Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk29 : scan hit3 (downCost.drop 1) 1 67818975 460808 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3 : scan hit3 (downCost.drop 0) 2 68279783 0 = false := by
  change scan hit3 (460808 :: downCost.drop 1) 2 68279783 0 = false
  exact scan_reassemble hit3 460808 (downCost.drop 1) 2 68279783 0
    (by decide) (by decide) down3Chunk28 down3Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=3) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 140121294 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 140121294 80762030 2 3 2236254 12482247 downCost upCost queries hit3 downOrder upOrder qBound
  · exact floor ([460808,1775446] : List ℕ).toFinset downCost.toFinset 2 1775446 2236254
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=3 := by omega
  exact row3 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := SparseExchangePoints.answer
