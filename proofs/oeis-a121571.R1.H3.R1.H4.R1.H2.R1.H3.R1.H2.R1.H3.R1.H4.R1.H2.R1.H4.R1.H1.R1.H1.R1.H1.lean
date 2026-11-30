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
private def hit5 (q : ℕ) : Bool := (if q < 17211728 then (if q < 11758852 then (if q < 9419602 then (if q < 8495912 then (if q < 7839803 then (if q < 7604512 then (if q < 7496578 then (if q < 7403052 then (if q < 7389489 then (if q < 7384933 then (q == 7368184) else (if q < 7388101 then (q == 7384933) else (q == 7388101))) else (if q < 7390115 then (q == 7389489) else (if q < 7390711 then (q == 7390115) else (q == 7390711)))) else (if q < 7410490 then (if q < 7405527 then (q == 7403052) else (if q < 7408137 then (q == 7405527) else (q == 7408137))) else (if q < 7445811 then (q == 7410490) else (if q < 7470750 then (q == 7445811) else (q == 7470750))))) else (if q < 7530453 then (if q < 7511092 then (if q < 7510082 then (q == 7496578) else (if q < 7510525 then (q == 7510082) else (q == 7510525))) else (if q < 7519870 then (q == 7511092) else (if q < 7527841 then (q == 7519870) else (q == 7527841)))) else (if q < 7556838 then (if q < 7542397 then (q == 7530453) else (if q < 7554321 then (q == 7542397) else (q == 7554321))) else (if q < 7580071 then (q == 7556838) else (if q < 7601508 then (q == 7580071) else (q == 7601508)))))) else (if q < 7703218 then (if q < 7660119 then (if q < 7645730 then (if q < 7631515 then (q == 7604512) else (if q < 7634125 then (q == 7631515) else (q == 7634125))) else (if q < 7648264 then (q == 7645730) else (if q < 7650874 then (q == 7648264) else (q == 7650874)))) else (if q < 7668756 then (if q < 7661768 then (q == 7660119) else (if q < 7665390 then (q == 7661768) else (q == 7665390))) else (if q < 7682139 then (q == 7668756) else (if q < 7685505 then (q == 7682139) else (q == 7685505))))) else (if q < 7809105 then (if q < 7768596 then (if q < 7746383 then (q == 7703218) else (if q < 7758914 then (q == 7746383) else (q == 7758914))) else (if q < 7772863 then (q == 7768596) else (if q < 7806495 then (q == 7772863) else (q == 7806495)))) else (if q < 7823054 then (if q < 7819174 then (q == 7809105) else (if q < 7820442 then (q == 7819174) else (q == 7820442))) else (if q < 7825143 then (q == 7823054) else (if q < 7837067 then (q == 7825143) else (q == 7837067))))))) else (if q < 8193346 then (if q < 8002713 then (if q < 7928919 then (if q < 7869365 then (if q < 7840611 then (q == 7839803) else (if q < 7866755 then (q == 7840611) else (q == 7866755))) else (if q < 7893851 then (q == 7869365) else (if q < 7910600 then (q == 7893851) else (q == 7910600)))) else (if q < 7960791 then (if q < 7934697 then (q == 7928919) else (if q < 7951446 then (q == 7934697) else (q == 7951446))) else (if q < 7974871 then (q == 7960791) else (if q < 7985964 then (q == 7974871) else (q == 7985964))))) else (if q < 8085295 then (if q < 8066599 then (if q < 8025035 then (q == 8002713) else (if q < 8051515 then (q == 8025035) else (q == 8051515))) else (if q < 8068264 then (q == 8066599) else (if q < 8083348 then (q == 8068264) else (q == 8083348)))) else (if q < 8137650 then (if q < 8101920 then (q == 8085295) else (if q < 8103008 then (q == 8101920) else (q == 8103008))) else (if q < 8153583 then (q == 8137650) else (if q < 8191257 then (q == 8153583) else (q == 8191257)))))) else (if q < 8338248 then (if q < 8260672 then (if q < 8236180 then (if q < 8218285 then (q == 8193346) else (if q < 8234192 then (q == 8218285) else (q == 8234192))) else (if q < 8253606 then (q == 8236180) else (if q < 8257617 then (q == 8253606) else (q == 8257617)))) else (if q < 8302900 then (if q < 8277988 then (q == 8260672) else (if q < 8294452 then (q == 8277988) else (q == 8294452))) else (if q < 8304373 then (q == 8302900) else (if q < 8306983 then (q == 8304373) else (q == 8306983))))) else (if q < 8402492 then (if q < 8363160 then (if q < 8351010 then (q == 8338248) else (if q < 8355566 then (q == 8351010) else (q == 8355566))) else (if q < 8393265 then (q == 8363160) else (if q < 8396320 then (q == 8393265) else (q == 8396320)))) else (if q < 8435652 then (if q < 8411270 then (q == 8402492) else (if q < 8415826 then (q == 8411270) else (q == 8415826))) else (if q < 8451927 then (q == 8435652) else (if q < 8493918 then (q == 8451927) else (q == 8493918)))))))) else (if q < 8975758 then (if q < 8739326 then (if q < 8628875 then (if q < 8570589 then (if q < 8522915 then (if q < 8520398 then (q == 8495912) else (if q < 8522913 then (q == 8520398) else (q == 8522913))) else (if q < 8554178 then (q == 8522915) else (if q < 8566709 then (q == 8554178) else (q == 8566709)))) else (if q < 8607555 then (if q < 8585028 then (q == 8570589) else (if q < 8587338 then (q == 8585028) else (q == 8587338))) else (if q < 8611807 then (q == 8607555) else (if q < 8616900 then (q == 8611807) else (q == 8616900))))) else (if q < 8681144 then (if q < 8658563 then (if q < 8645229 then (q == 8628875) else (if q < 8645906 then (q == 8645229) else (q == 8645906))) else (if q < 8662655 then (q == 8658563) else (if q < 8679066 then (q == 8662655) else (q == 8679066)))) else (if q < 8697895 then (if q < 8689135 then (q == 8681144) else (if q < 8697893 then (q == 8689135) else (q == 8697893))) else (if q < 8724373 then (q == 8697895) else (if q < 8734673 then (q == 8724373) else (q == 8734673)))))) else (if q < 8850969 then (if q < 8832830 then (if q < 8785251 then (if q < 8759899 then (q == 8739326) else (if q < 8780166 then (q == 8759899) else (q == 8780166))) else (if q < 8794933 then (q == 8785251) else (if q < 8796915 then (q == 8794933) else (q == 8796915)))) else (if q < 8847366 then (if q < 8832832 then (q == 8832830) else (if q < 8835442 then (q == 8832832) else (q == 8835442))) else (if q < 8849455 then (q == 8847366) else (if q < 8849581 then (q == 8849455) else (q == 8849581))))) else (if q < 8938792 then (if q < 8864115 then (if q < 8852191 then (q == 8850969) else (if q < 8853444 then (q == 8852191) else (q == 8853444))) else (if q < 8890301 then (q == 8864115) else (if q < 8903635 then (q == 8890301) else (q == 8903635)))) else (if q < 8942336 then (if q < 8941307 then (q == 8938792) else (if q < 8941309 then (q == 8941307) else (q == 8941309))) else (if q < 8959009 then (q == 8942336) else (if q < 8967787 then (q == 8959009) else (q == 8967787))))))) else (if q < 9258504 then (if q < 9109685 then (if q < 9041987 then (if q < 9011675 then (if q < 8999052 then (q == 8975758) else (if q < 9007119 then (q == 8999052) else (q == 9007119))) else (if q < 9025949 then (q == 9011675) else (if q < 9028424 then (q == 9025949) else (q == 9028424)))) else (if q < 9079661 then (if q < 9049425 then (q == 9041987) else (if q < 9052429 then (q == 9049425) else (q == 9052429))) else (if q < 9106141 then (q == 9079661) else (if q < 9108036 then (q == 9106141) else (q == 9108036))))) else (if q < 9158805 then (if q < 9130056 then (if q < 9110695 then (q == 9109685) else (if q < 9113307 then (q == 9110695) else (q == 9113307))) else (if q < 9142767 then (q == 9130056) else (if q < 9150027 then (q == 9142767) else (q == 9150027)))) else (if q < 9203645 then (if q < 9163361 then (q == 9158805) else (if q < 9165971 then (q == 9163361) else (q == 9165971))) else (if q < 9243447 then (q == 9203645) else (if q < 9254412 then (q == 9243447) else (q == 9254412)))))) else (if q < 9335175 then (if q < 9281121 then (if q < 9270450 then (if q < 9267916 then (q == 9258504) else (if q < 9268359 then (q == 9267916) else (q == 9268359))) else (if q < 9271838 then (q == 9270450) else (if q < 9273060 then (q == 9271838) else (q == 9273060)))) else (if q < 9304325 then (if q < 9284665 then (q == 9281121) else (if q < 9284984 then (q == 9284665) else (q == 9284984))) else (if q < 9314672 then (q == 9304325) else (if q < 9318764 then (q == 9314672) else (q == 9318764))))) else (if q < 9406098 then (if q < 9390782 then (if q < 9351924 then (q == 9335175) else (if q < 9359342 then (q == 9351924) else (q == 9359342))) else (if q < 9392764 then (q == 9390782) else (if q < 9393441 then (q == 9392764) else (q == 9393441)))) else (if q < 9410190 then (if q < 9407531 then (q == 9406098) else (if q < 9408708 then (q == 9407531) else (q == 9408708))) else (if q < 9412802 then (q == 9410190) else (if q < 9416008 then (q == 9412802) else (q == 9416008))))))))) else (if q < 10611278 then (if q < 10018506 then (if q < 9688844 then (if q < 9551105 then (if q < 9505690 then (if q < 9448040 then (if q < 9436670 then (q == 9419602) else (if q < 9445430 then (q == 9436670) else (q == 9445430))) else (if q < 9453024 then (q == 9448040) else (if q < 9486861 then (q == 9453024) else (q == 9486861)))) else (if q < 9532786 then (if q < 9508300 then (q == 9505690) else (if q < 9528079 then (q == 9508300) else (q == 9528079))) else (if q < 9542468 then (q == 9532786) else (if q < 9547062 then (q == 9542468) else (q == 9547062))))) else (if q < 9597418 then (if q < 9585567 then (if q < 9567854 then (q == 9551105) else (if q < 9582977 then (q == 9567854) else (q == 9582977))) else (if q < 9594901 then (q == 9585567) else (if q < 9597416 then (q == 9594901) else (q == 9597416)))) else (if q < 9611650 then (if q < 9598445 then (q == 9597418) else (if q < 9599726 then (q == 9598445) else (q == 9599726))) else (if q < 9614167 then (q == 9611650) else (if q < 9641263 then (q == 9614167) else (q == 9641263)))))) else (if q < 9857220 then (if q < 9749104 then (if q < 9705534 then (if q < 9691454 then (q == 9688844) else (if q < 9701523 then (q == 9691454) else (q == 9701523))) else (if q < 9725905 then (q == 9705534) else (if q < 9735770 then (q == 9725905) else (q == 9735770)))) else (if q < 9786165 then (if q < 9751714 then (q == 9749104) else (if q < 9760547 then (q == 9751714) else (q == 9760547))) else (if q < 9830192 then (q == 9786165) else (if q < 9841182 then (q == 9830192) else (q == 9841182))))) else (if q < 9941835 then (if q < 9876503 then (if q < 9859754 then (q == 9857220) else (if q < 9860842 then (q == 9859754) else (q == 9860842))) else (if q < 9877591 then (q == 9876503) else (if q < 9927947 then (q == 9877591) else (q == 9927947)))) else (if q < 10002095 then (if q < 9951180 then (q == 9941835) else (if q < 9992026 then (q == 9951180) else (q == 9992026))) else (if q < 10011440 then (q == 10002095) else (if q < 10015451 then (q == 10011440) else (q == 10015451))))))) else (if q < 10297498 then (if q < 10169104 then (if q < 10066299 then (if q < 10052286 then (if q < 10032200 then (q == 10018506) else (if q < 10035255 then (q == 10032200) else (q == 10035255))) else (if q < 10062207 then (q == 10052286) else (if q < 10064817 then (q == 10062207) else (q == 10064817)))) else (if q < 10118529 then (if q < 10068911 then (q == 10066299) else (if q < 10108844 then (q == 10068911) else (q == 10108844))) else (if q < 10123928 then (q == 10118529) else (if q < 10160337 then (q == 10123928) else (q == 10160337))))) else (if q < 10275614 then (if q < 10220597 then (if q < 10184188 then (q == 10169104) else (if q < 10203171 then (q == 10184188) else (q == 10203171))) else (if q < 10223963 then (q == 10220597) else (if q < 10255835 then (q == 10223963) else (q == 10255835)))) else (if q < 10284841 then (if q < 10280747 then (q == 10275614) else (if q < 10280749 then (q == 10280747) else (q == 10280749))) else (if q < 10293509 then (q == 10284841) else (if q < 10297372 then (q == 10293509) else (q == 10297372)))))) else (if q < 10486301 then (if q < 10378261 then (if q < 10347563 then (if q < 10318001 then (q == 10297498) else (if q < 10344953 then (q == 10318001) else (q == 10344953))) else (if q < 10361702 then (q == 10347563) else (if q < 10364312 then (q == 10361702) else (q == 10364312)))) else (if q < 10420489 then (if q < 10386709 then (q == 10378261) else (if q < 10419101 then (q == 10386709) else (q == 10419101))) else (if q < 10446969 then (q == 10420489) else (if q < 10449058 then (q == 10446969) else (q == 10449058))))) else (if q < 10577727 then (if q < 10527578 then (if q < 10489904 then (q == 10486301) else (if q < 10499249 then (q == 10489904) else (q == 10499249))) else (if q < 10533700 then (q == 10527578) else (if q < 10563493 then (q == 10533700) else (q == 10563493)))) else (if q < 10597944 then (if q < 10580242 then (q == 10577727) else (if q < 10580244 then (q == 10580242) else (q == 10580244))) else (if q < 10606722 then (q == 10597944) else (if q < 10607289 then (q == 10606722) else (q == 10607289)))))))) else (if q < 11165365 then (if q < 10894024 then (if q < 10781702 then (if q < 10729038 then (if q < 10648135 then (if q < 10624038 then (q == 10611278) else (if q < 10637987 then (q == 10624038) else (q == 10637987))) else (if q < 10664884 then (q == 10648135) else (if q < 10691364 then (q == 10664884) else (q == 10691364)))) else (if q < 10749630 then (if q < 10729715 then (q == 10729038) else (if q < 10746464 then (q == 10729715) else (q == 10746464))) else (if q < 10752242 then (q == 10749630) else (if q < 10764953 then (q == 10752242) else (q == 10764953))))) else (if q < 10842580 then (if q < 10816446 then (if q < 10799821 then (q == 10781702) else (if q < 10807259 then (q == 10799821) else (q == 10807259))) else (if q < 10837495 then (q == 10816446) else (if q < 10841358 then (q == 10837495) else (q == 10841358)))) else (if q < 10867519 then (if q < 10858107 then (q == 10842580) else (if q < 10863975 then (q == 10858107) else (q == 10863975))) else (if q < 10880724 then (q == 10867519) else (if q < 10893347 then (q == 10880724) else (q == 10893347)))))) else (if q < 11030894 then (if q < 10953607 then (if q < 10916639 then (if q < 10908298 then (q == 10894024) else (if q < 10910773 then (q == 10908298) else (q == 10910773))) else (if q < 10931723 then (q == 10916639) else (if q < 10934778 then (q == 10931723) else (q == 10934778)))) else (if q < 11016338 then (if q < 10974110 then (q == 10953607) else (if q < 10990385 then (q == 10974110) else (q == 10990385))) else (if q < 11025116 then (q == 11016338) else (if q < 11028284 then (q == 11025116) else (q == 11028284))))) else (if q < 11076598 then (if q < 11045033 then (if q < 11032376 then (q == 11030894) else (if q < 11042818 then (q == 11032376) else (q == 11042818))) else (if q < 11047643 then (q == 11045033) else (if q < 11059567 then (q == 11047643) else (q == 11059567)))) else (if q < 11136761 then (if q < 11109758 then (q == 11076598) else (if q < 11125796 then (q == 11109758) else (q == 11125796))) else (if q < 11150265 then (q == 11136761) else (if q < 11163470 then (q == 11150265) else (q == 11163470))))))) else (if q < 11477250 then (if q < 11327779 then (if q < 11197021 then (if q < 11170636 then (if q < 11167014 then (q == 11165365) else (if q < 11168024 then (q == 11167014) else (q == 11168024))) else (if q < 11183687 then (q == 11170636) else (if q < 11194504 then (q == 11183687) else (q == 11194504)))) else (if q < 11236353 then (if q < 11233836 then (q == 11197021) else (if q < 11236351 then (q == 11233836) else (q == 11236351))) else (if q < 11275113 then (q == 11236353) else (if q < 11325688 then (q == 11275113) else (q == 11325688))))) else (if q < 11390649 then (if q < 11342313 then (if q < 11330389 then (q == 11327779) else (if q < 11335373 then (q == 11330389) else (q == 11335373))) else (if q < 11372001 then (q == 11342313) else (if q < 11388039 then (q == 11372001) else (q == 11388039)))) else (if q < 11459357 then (if q < 11399097 then (q == 11390649) else (if q < 11402573 then (q == 11399097) else (q == 11402573))) else (if q < 11463368 then (q == 11459357) else (if q < 11476573 then (q == 11463368) else (q == 11476573)))))) else (if q < 11590115 then (if q < 11499777 then (if q < 11493604 then (if q < 11480117 then (q == 11477250) else (if q < 11480794 then (q == 11480117) else (q == 11480794))) else (if q < 11493999 then (q == 11493604) else (if q < 11498689 then (q == 11493999) else (q == 11498689)))) else (if q < 11536833 then (if q < 11510353 then (q == 11499777) else (if q < 11514216 then (q == 11510353) else (q == 11514216))) else (if q < 11564407 then (q == 11536833) else (if q < 11566882 then (q == 11564407) else (q == 11566882))))) else (if q < 11681225 then (if q < 11642896 then (if q < 11608254 then (q == 11590115) else (if q < 11615054 then (q == 11608254) else (q == 11615054))) else (if q < 11650375 then (q == 11642896) else (if q < 11668514 then (q == 11650375) else (q == 11668514)))) else (if q < 11723531 then (if q < 11701142 then (q == 11681225) else (if q < 11703752 then (q == 11701142) else (q == 11703752))) else (if q < 11741426 then (q == 11723531) else (if q < 11742103 then (q == 11741426) else (q == 11742103)))))))))) else (if q < 14331547 then (if q < 13047714 then (if q < 12414961 then (if q < 12059424 then (if q < 11914549 then (if q < 11824133 then (if q < 11809619 then (if q < 11762863 then (q == 11758852) else (if q < 11792870 then (q == 11762863) else (q == 11792870))) else (if q < 11819579 then (q == 11809619) else (if q < 11823123 then (q == 11819579) else (q == 11823123)))) else (if q < 11876363 then (if q < 11826745 then (q == 11824133) else (if q < 11843494 then (q == 11826745) else (q == 11843494))) else (if q < 11893112 then (q == 11876363) else (if q < 11897800 then (q == 11893112) else (q == 11897800))))) else (if q < 11981797 then (if q < 11944556 then (if q < 11918171 then (q == 11914549) else (if q < 11931222 then (q == 11918171) else (q == 11931222))) else (if q < 11947166 then (q == 11944556) else (if q < 11978431 then (q == 11947166) else (q == 11978431)))) else (if q < 12025644 then (if q < 11983888 then (q == 11981797) else (if q < 11986498 then (q == 11983888) else (q == 11986498))) else (if q < 12042675 then (q == 12025644) else (if q < 12055206 then (q == 12042675) else (q == 12055206)))))) else (if q < 12246224 then (if q < 12122146 then (if q < 12085520 then (if q < 12071955 then (q == 12059424) else (if q < 12075835 then (q == 12071955) else (q == 12075835))) else (if q < 12085904 then (q == 12085520) else (if q < 12119536 then (q == 12085904) else (q == 12119536)))) else (if q < 12150108 then (if q < 12136095 then (q == 12122146) else (if q < 12138184 then (q == 12136095) else (q == 12138184))) else (if q < 12175858 then (q == 12150108) else (if q < 12206892 then (q == 12175858) else (q == 12206892))))) else (if q < 12338076 then (if q < 12264363 then (if q < 12247738 then (q == 12246224) else (if q < 12260500 then (q == 12247738) else (q == 12260500))) else (if q < 12285412 then (q == 12264363) else (if q < 12299005 then (q == 12285412) else (q == 12299005)))) else (if q < 12364556 then (if q < 12338078 then (q == 12338076) else (if q < 12354701 then (q == 12338078) else (q == 12354701))) else (if q < 12368650 then (q == 12364556) else (if q < 12379640 then (q == 12368650) else (q == 12379640))))))) else (if q < 12731944 then (if q < 12570658 then (if q < 12502910 then (if q < 12480293 then (if q < 12416049 then (q == 12414961) else (if q < 12476430 then (q == 12416049) else (q == 12476430))) else (if q < 12488961 then (q == 12480293) else (if q < 12489638 then (q == 12488961) else (q == 12489638)))) else (if q < 12530484 then (if q < 12504298 then (q == 12502910) else (if q < 12506387 then (q == 12504298) else (q == 12506387))) else (if q < 12547233 then (q == 12530484) else (if q < 12549221 then (q == 12547233) else (q == 12549221))))) else (if q < 12647302 then (if q < 12591029 then (if q < 12573713 then (q == 12570658) else (if q < 12574280 then (q == 12573713) else (q == 12574280))) else (if q < 12611387 then (q == 12591029) else (if q < 12615941 then (q == 12611387) else (q == 12615941)))) else (if q < 12668607 then (if q < 12655273 then (q == 12647302) else (if q < 12664051 then (q == 12655273) else (q == 12664051))) else (if q < 12681753 then (q == 12668607) else (if q < 12715533 then (q == 12681753) else (q == 12715533)))))) else (if q < 12924848 then (if q < 12831967 then (if q < 12790210 then (if q < 12748693 then (q == 12731944) else (if q < 12775696 then (q == 12748693) else (q == 12775696))) else (if q < 12806959 then (q == 12790210) else (if q < 12809571 then (q == 12806959) else (q == 12809571)))) else (if q < 12883630 then (if q < 12833439 then (q == 12831967) else (if q < 12835956 then (q == 12833439) else (q == 12835956))) else (if q < 12898687 then (q == 12883630) else (if q < 12921304 then (q == 12898687) else (q == 12921304))))) else (if q < 12992107 then (if q < 12941916 then (if q < 12925167 then (q == 12924848) else (if q < 12941521 then (q == 12925167) else (q == 12941521))) else (if q < 12958270 then (q == 12941916) else (if q < 12958947 then (q == 12958270) else (q == 12958947)))) else (if q < 13010936 then (if q < 12994185 then (q == 12992107) else (if q < 12994187 then (q == 12994185) else (q == 12994187))) else (if q < 13032947 then (q == 13010936) else (if q < 13038032 then (q == 13032947) else (q == 13038032)))))))) else (if q < 13672383 then (if q < 13375953 then (if q < 13203342 then (if q < 13116185 then (if q < 13093207 then (if q < 13085613 then (q == 13047714) else (if q < 13088223 then (q == 13085613) else (q == 13088223))) else (if q < 13098292 then (q == 13093207) else (if q < 13100147 then (q == 13098292) else (q == 13100147)))) else (if q < 13148483 then (if q < 13132539 then (q == 13116185) else (if q < 13145873 then (q == 13132539) else (q == 13145873))) else (if q < 13160407 then (q == 13148483) else (if q < 13162496 then (q == 13160407) else (q == 13162496))))) else (if q < 13320160 then (if q < 13254350 then (if q < 13241016 then (q == 13203342) else (if q < 13251833 then (q == 13241016) else (q == 13251833))) else (if q < 13267496 then (q == 13254350) else (if q < 13272050 then (q == 13267496) else (q == 13272050)))) else (if q < 13358922 then (if q < 13324716 then (q == 13320160) else (if q < 13345717 then (q == 13324716) else (q == 13345717))) else (if q < 13362466 then (q == 13358922) else (if q < 13366088 then (q == 13362466) else (q == 13366088)))))) else (if q < 13557106 then (if q < 13463068 then (if q < 13419182 then (if q < 13381038 then (q == 13375953) else (if q < 13392702 then (q == 13381038) else (q == 13392702))) else (if q < 13426348 then (q == 13419182) else (if q < 13431805 then (q == 13426348) else (q == 13431805)))) else (if q < 13516686 then (if q < 13465680 then (q == 13463068) else (if q < 13515298 then (q == 13465680) else (q == 13515298))) else (if q < 13520697 then (q == 13516686) else (if q < 13554796 then (q == 13520697) else (q == 13554796))))) else (if q < 13586101 then (if q < 13577413 then (if q < 13567453 then (q == 13557106) else (if q < 13571545 then (q == 13567453) else (q == 13571545))) else (if q < 13580957 then (q == 13577413) else (if q < 13583491 then (q == 13580957) else (q == 13583491)))) else (if q < 13617366 then (if q < 13594162 then (q == 13586101) else (if q < 13598025 then (q == 13594162) else (q == 13598025))) else (if q < 13623775 then (q == 13617366) else (if q < 13648216 then (q == 13623775) else (q == 13648216))))))) else (if q < 13954304 then (if q < 13761081 then (if q < 13708417 then (if q < 13703823 then (if q < 13689056 then (q == 13672383) else (if q < 13694141 then (q == 13689056) else (q == 13694141))) else (if q < 13705805 then (q == 13703823) else (if q < 13706482 then (q == 13705805) else (q == 13706482)))) else (if q < 13741722 then (if q < 13709094 then (q == 13708417) else (if q < 13725843 then (q == 13709094) else (q == 13725843))) else (if q < 13744332 then (q == 13741722) else (if q < 13758471 then (q == 13744332) else (q == 13758471))))) else (if q < 13896018 then (if q < 13850199 then (if q < 13843354 then (q == 13761081) else (if q < 13845827 then (q == 13843354) else (q == 13845827))) else (if q < 13860103 then (q == 13850199) else (if q < 13864146 then (q == 13860103) else (q == 13864146)))) else (if q < 13924347 then (if q < 13907942 then (q == 13896018) else (if q < 13910459 then (q == 13907942) else (q == 13910459))) else (if q < 13933692 then (q == 13924347) else (if q < 13937555 then (q == 13933692) else (q == 13937555)))))) else (if q < 14142849 then (if q < 14022197 then (if q < 14004495 then (if q < 13988551 then (q == 13954304) else (if q < 14001885 then (q == 13988551) else (q == 14001885))) else (if q < 14015031 then (q == 14004495) else (if q < 14018575 then (q == 14015031) else (q == 14018575)))) else (if q < 14112535 then (if q < 14038946 then (q == 14022197) else (if q < 14048811 then (q == 14038946) else (q == 14048811))) else (if q < 14126484 then (q == 14112535) else (if q < 14128573 then (q == 14126484) else (q == 14128573))))) else (if q < 14254876 then (if q < 14173883 then (if q < 14143233 then (q == 14142849) else (if q < 14172795 then (q == 14143233) else (q == 14172795))) else (if q < 14213215 then (q == 14173883) else (if q < 14238127 then (q == 14213215) else (q == 14238127)))) else (if q < 14305067 then (if q < 14264221 then (q == 14254876) else (if q < 14279884 then (q == 14264221) else (q == 14279884))) else (if q < 14321692 then (q == 14305067) else (if q < 14328492 then (q == 14321692) else (q == 14328492))))))))) else (if q < 15655354 then (if q < 15042756 then (if q < 14660604 then (if q < 14537622 then (if q < 14436969 then (if q < 14381952 then (if q < 14369221 then (q == 14331547) else (if q < 14371310 then (q == 14369221) else (q == 14371310))) else (if q < 14421885 then (q == 14381952) else (if q < 14431570 then (q == 14421885) else (q == 14431570)))) else (if q < 14473378 then (if q < 14455952 then (q == 14436969) else (if q < 14456629 then (q == 14455952) else (q == 14456629))) else (if q < 14516212 then (q == 14473378) else (if q < 14533530 then (q == 14516212) else (q == 14533530))))) else (if q < 14597882 then (if q < 14580456 then (if q < 14560239 then (q == 14537622) else (if q < 14564102 then (q == 14560239) else (q == 14564102))) else (if q < 14589801 then (q == 14580456) else (if q < 14593790 then (q == 14589801) else (q == 14593790)))) else (if q < 14614293 then (if q < 14606550 then (q == 14597882) else (if q < 14610413 then (q == 14606550) else (q == 14610413))) else (if q < 14631042 then (q == 14614293) else (if q < 14657994 then (q == 14631042) else (q == 14657994)))))) else (if q < 14890768 then (if q < 14799342 then (if q < 14732142 then (if q < 14671882 then (q == 14660604) else (if q < 14699750 then (q == 14671882) else (q == 14699750))) else (if q < 14739082 then (q == 14732142) else (if q < 14798958 then (q == 14739082) else (q == 14798958)))) else (if q < 14874019 then (if q < 14823870 then (q == 14799342) else (if q < 14840619 then (q == 14823870) else (q == 14840619))) else (if q < 14876534 then (q == 14874019) else (if q < 14876536 then (q == 14876534) else (q == 14876536))))) else (if q < 14998850 then (if q < 14920330 then (if q < 14893285 then (q == 14890768) else (if q < 14910985 then (q == 14893285) else (q == 14910985))) else (if q < 14961176 then (q == 14920330) else (if q < 14982496 then (q == 14961176) else (q == 14982496)))) else (if q < 15025330 then (if q < 15005023 then (q == 14998850) else (if q < 15014888 then (q == 15005023) else (q == 15014888))) else (if q < 15027419 then (q == 15025330) else (if q < 15042079 then (q == 15027419) else (q == 15042079))))))) else (if q < 15355859 then (if q < 15193731 then (if q < 15138872 then (if q < 15116756 then (if q < 15065283 then (q == 15042756) else (if q < 15077994 then (q == 15065283) else (q == 15077994))) else (if q < 15120300 then (q == 15116756) else (if q < 15129487 then (q == 15120300) else (q == 15129487)))) else (if q < 15155621 then (if q < 15150536 then (q == 15138872) else (if q < 15154399 then (q == 15150536) else (q == 15154399))) else (if q < 15177016 then (q == 15155621) else (if q < 15189639 then (q == 15177016) else (q == 15189639))))) else (if q < 15327991 then (if q < 15216348 then (if q < 15206388 then (q == 15193731) else (if q < 15207065 then (q == 15206388) else (q == 15207065))) else (if q < 15287151 then (q == 15216348) else (if q < 15324825 then (q == 15287151) else (q == 15324825)))) else (if q < 15343935 then (if q < 15329379 then (q == 15327991) else (if q < 15341325 then (q == 15329379) else (q == 15341325))) else (if q < 15345417 then (q == 15343935) else (if q < 15348029 then (q == 15345417) else (q == 15348029)))))) else (if q < 15546877 then (if q < 15463306 then (if q < 15436468 then (if q < 15381609 then (q == 15355859) else (if q < 15403046 then (q == 15381609) else (q == 15403046))) else (if q < 15449802 then (q == 15436468) else (if q < 15459762 then (q == 15449802) else (q == 15459762)))) else (if q < 15483677 then (if q < 15476511 then (q == 15463306) else (if q < 15482289 then (q == 15476511) else (q == 15482289))) else (if q < 15489134 then (q == 15483677) else (if q < 15496728 then (q == 15489134) else (q == 15496728))))) else (if q < 15590766 then (if q < 15572627 then (if q < 15549394 then (q == 15546877) else (if q < 15571405 then (q == 15549394) else (q == 15571405))) else (if q < 15576490 then (q == 15572627) else (if q < 15588154 then (q == 15576490) else (q == 15588154)))) else (if q < 15638605 then (if q < 15624071 then (q == 15590766) else (if q < 15626681 then (q == 15624071) else (q == 15626681))) else (if q < 15640820 then (q == 15638605) else (if q < 15643430 then (q == 15640820) else (q == 15643430)))))))) else (if q < 16398561 then (if q < 16072360 then (if q < 15850492 then (if q < 15776409 then (if q < 15746385 then (if q < 15661132 then (q == 15655354) else (if q < 15712138 then (q == 15661132) else (q == 15712138))) else (if q < 15751470 then (q == 15746385) else (if q < 15772865 then (q == 15751470) else (q == 15772865)))) else (if q < 15806645 then (if q < 15789614 then (q == 15776409) else (if q < 15790291 then (q == 15789614) else (q == 15790291))) else (if q < 15811730 then (q == 15806645) else (if q < 15812818 then (q == 15811730) else (q == 15812818))))) else (if q < 15994884 then (if q < 15903156 then (if q < 15886407 then (q == 15850492) else (if q < 15900683 then (q == 15886407) else (q == 15900683))) else (if q < 15904546 then (q == 15903156) else (if q < 15921295 then (q == 15904546) else (q == 15921295)))) else (if q < 16054467 then (if q < 16008156 then (q == 15994884) else (if q < 16037718 then (q == 16008156) else (q == 16037718))) else (if q < 16055144 then (q == 16054467) else (if q < 16059155 then (q == 16055144) else (q == 16059155)))))) else (if q < 16244263 then (if q < 16132620 then (if q < 16095564 then (if q < 16075904 then (q == 16072360) else (if q < 16079526 then (q == 16075904) else (q == 16079526))) else (if q < 16105911 then (q == 16095564) else (if q < 16129144 then (q == 16105911) else (q == 16129144)))) else (if q < 16210841 then (if q < 16139786 then (q == 16132620) else (if q < 16189404 then (q == 16139786) else (q == 16189404))) else (if q < 16228736 then (q == 16210841) else (if q < 16231212 then (q == 16228736) else (q == 16231212))))) else (if q < 16337213 then (if q < 16296929 then (if q < 16246875 then (q == 16244263) else (if q < 16295456 then (q == 16246875) else (q == 16295456))) else (if q < 16299539 then (q == 16296929) else (if q < 16321936 then (q == 16299539) else (q == 16321936)))) else (if q < 16355716 then (if q < 16338301 then (q == 16337213) else (if q < 16338685 then (q == 16338301) else (q == 16338685))) else (if q < 16368247 then (q == 16355716) else (if q < 16388876 then (q == 16368247) else (q == 16388876))))))) else (if q < 16815951 then (if q < 16650993 then (if q < 16559265 then (if q < 16488899 then (if q < 16462805 then (q == 16398561) else (if q < 16472150 then (q == 16462805) else (q == 16472150))) else (if q < 16506601 then (q == 16488899) else (if q < 16556792 then (q == 16506601) else (q == 16556792)))) else (if q < 16598453 then (if q < 16573541 then (q == 16559265) else (if q < 16577404 then (q == 16573541) else (q == 16577404))) else (if q < 16621431 then (q == 16598453) else (if q < 16637785 then (q == 16621431) else (q == 16637785))))) else (if q < 16772722 then (if q < 16667742 then (if q < 16651119 then (q == 16650993) else (if q < 16664265 then (q == 16651119) else (q == 16664265))) else (if q < 16681691 then (q == 16667742) else (if q < 16755691 then (q == 16681691) else (q == 16755691)))) else (if q < 16793334 then (if q < 16785253 then (q == 16772722) else (if q < 16789471 then (q == 16785253) else (q == 16789471))) else (if q < 16802002 then (q == 16793334) else (if q < 16802679 then (q == 16802002) else (q == 16802679)))))) else (if q < 17044985 then (if q < 16951565 then (if q < 16887321 then (if q < 16843525 then (q == 16815951) else (if q < 16881199 then (q == 16843525) else (q == 16881199))) else (if q < 16907679 then (q == 16887321) else (if q < 16924428 then (q == 16907679) else (q == 16924428)))) else (if q < 16994410 then (if q < 16960343 then (q == 16951565) else (if q < 16968314 then (q == 16960343) else (q == 16968314))) else (if q < 16994794 then (q == 16994410) else (if q < 17020544 then (q == 16994794) else (q == 17020544))))) else (if q < 17103251 then (if q < 17084748 then (if q < 17071988 then (q == 17044985) else (if q < 17082659 then (q == 17071988) else (q == 17082659))) else (if q < 17088737 then (q == 17084748) else (if q < 17098697 then (q == 17088737) else (q == 17098697)))) else (if q < 17145008 then (if q < 17105863 then (q == 17103251) else (if q < 17122612 then (q == 17105863) else (q == 17122612))) else (if q < 17194302 then (q == 17145008) else (if q < 17210340 then (q == 17194302) else (q == 17210340))))))))))) else (if q < 24569960 then (if q < 20442185 then (if q < 18842582 then (if q < 18004709 then (if q < 17628734 then (if q < 17398654 then (if q < 17307228 then (if q < 17246968 then (if q < 17234345 then (q == 17211728) else (if q < 17238208 then (q == 17234345) else (q == 17238208))) else (if q < 17254562 then (q == 17246968) else (if q < 17277540 then (q == 17254562) else (q == 17277540)))) else (if q < 17348600 then (if q < 17334324 then (q == 17307228) else (if q < 17345988 then (q == 17334324) else (q == 17345988))) else (if q < 17351073 then (q == 17348600) else (if q < 17385320 then (q == 17351073) else (q == 17385320))))) else (if q < 17520277 then (if q < 17413188 then (if q < 17401264 then (q == 17398654) else (if q < 17411800 then (q == 17401264) else (q == 17411800))) else (if q < 17429226 then (q == 17413188) else (if q < 17445580 then (q == 17429226) else (q == 17445580)))) else (if q < 17543481 then (if q < 17537308 then (q == 17520277) else (if q < 17539618 then (q == 17537308) else (q == 17539618))) else (if q < 17554057 then (q == 17543481) else (if q < 17580537 then (q == 17554057) else (q == 17580537)))))) else (if q < 17778721 then (if q < 17679129 then (if q < 17658758 then (if q < 17633819 then (q == 17628734) else (if q < 17655214 then (q == 17633819) else (q == 17655214))) else (if q < 17671963 then (q == 17658758) else (if q < 17676653 then (q == 17671963) else (q == 17676653)))) else (if q < 17718461 then (if q < 17688994 then (q == 17679129) else (if q < 17694079 then (q == 17688994) else (q == 17694079))) else (if q < 17744846 then (q == 17718461) else (if q < 17768079 then (q == 17744846) else (q == 17768079))))) else (if q < 17870147 then (if q < 17833738 then (if q < 17828339 then (q == 17778721) else (if q < 17830194 then (q == 17828339) else (q == 17830194))) else (if q < 17853398 then (q == 17833738) else (if q < 17867837 then (q == 17853398) else (q == 17867837)))) else (if q < 17936816 then (if q < 17890454 then (q == 17870147) else (if q < 17920067 then (q == 17890454) else (q == 17920067))) else (if q < 17961875 then (q == 17936816) else (if q < 18002097 then (q == 17961875) else (q == 18002097))))))) else (if q < 18424188 then (if q < 18220639 then (if q < 18095047 then (if q < 18022135 then (if q < 18007182 then (q == 18004709) else (if q < 18021458 then (q == 18007182) else (q == 18021458))) else (if q < 18054763 then (q == 18022135) else (if q < 18057373 then (q == 18054763) else (q == 18057373)))) else (if q < 18156395 then (if q < 18096135 then (q == 18095047) else (if q < 18111085 then (q == 18096135) else (q == 18111085))) else (if q < 18163240 then (q == 18156395) else (if q < 18195727 then (q == 18163240) else (q == 18195727))))) else (if q < 18301592 then (if q < 18250596 then (if q < 18237388 then (q == 18220639) else (if q < 18246733 then (q == 18237388) else (q == 18246733))) else (if q < 18284843 then (q == 18250596) else (if q < 18289928 then (q == 18284843) else (q == 18289928)))) else (if q < 18335238 then (if q < 18304204 then (q == 18301592) else (if q < 18328072 then (q == 18304204) else (q == 18328072))) else (if q < 18379265 then (q == 18335238) else (if q < 18388950 then (q == 18379265) else (q == 18388950)))))) else (if q < 18592925 then (if q < 18520134 then (if q < 18439525 then (if q < 18425576 then (q == 18424188) else (if q < 18439141 then (q == 18425576) else (q == 18439141))) else (if q < 18441614 then (q == 18439525) else (if q < 18455890 then (q == 18441614) else (q == 18455890)))) else (if q < 18546614 then (if q < 18526256 then (q == 18520134) else (if q < 18532665 then (q == 18526256) else (q == 18532665))) else (if q < 18551168 then (q == 18546614) else (if q < 18563930 then (q == 18551168) else (q == 18563930))))) else (if q < 18721594 then (if q < 18667602 then (if q < 18617984 then (q == 18592925) else (if q < 18634733 then (q == 18617984) else (q == 18634733))) else (if q < 18682262 then (q == 18667602) else (if q < 18684351 then (q == 18682262) else (q == 18684351)))) else (if q < 18769670 then (if q < 18752244 then (q == 18721594) else (if q < 18768993 then (q == 18752244) else (q == 18768993))) else (if q < 18833237 then (q == 18769670) else (if q < 18833914 then (q == 18833237) else (q == 18833914)))))))) else (if q < 19712543 then (if q < 19278111 then (if q < 18987535 then (if q < 18893497 then (if q < 18856531 then (if q < 18846571 then (q == 18842582) else (if q < 18850663 then (q == 18846571) else (q == 18850663))) else (if q < 18873280 then (q == 18856531) else (if q < 18877143 then (q == 18873280) else (q == 18877143)))) else (if q < 18965008 then (if q < 18902842 then (q == 18893497) else (if q < 18927334 then (q == 18902842) else (q == 18927334))) else (if q < 18968174 then (q == 18965008) else (if q < 18984923 then (q == 18968174) else (q == 18984923))))) else (if q < 19129317 then (if q < 19052123 then (if q < 19035374 then (q == 18987535) else (if q < 19051739 then (q == 19035374) else (q == 19051739))) else (if q < 19076651 then (q == 19052123) else (if q < 19111999 then (q == 19076651) else (q == 19111999)))) else (if q < 19187060 then (if q < 19136911 then (q == 19129317) else (if q < 19176243 then (q == 19136911) else (q == 19176243))) else (if q < 19189577 then (q == 19187060) else (if q < 19267669 then (q == 19189577) else (q == 19267669)))))) else (if q < 19469129 then (if q < 19327929 then (if q < 19301315 then (if q < 19294149 then (q == 19278111) else (if q < 19295537 then (q == 19294149) else (q == 19295537))) else (if q < 19311891 then (q == 19301315) else (if q < 19318064 then (q == 19311891) else (q == 19318064)))) else (if q < 19391653 then (if q < 19338371 then (q == 19327929) else (if q < 19340460 then (q == 19338371) else (q == 19340460))) else (if q < 19429797 then (q == 19391653) else (if q < 19451913 then (q == 19429797) else (q == 19451913))))) else (if q < 19621117 then (if q < 19529389 then (if q < 19502680 then (q == 19469129) else (if q < 19506772 then (q == 19502680) else (q == 19506772))) else (if q < 19559002 then (q == 19529389) else (if q < 19600810 then (q == 19559002) else (q == 19600810)))) else (if q < 19643644 then (if q < 19637866 then (q == 19621117) else (if q < 19641032 then (q == 19637866) else (q == 19641032))) else (if q < 19661070 then (q == 19643644) else (if q < 19694650 then (q == 19661070) else (q == 19694650))))))) else (if q < 20059426 then (if q < 19885668 then (if q < 19772803 then (if q < 19733982 then (if q < 19716087 then (q == 19712543) else (if q < 19732760 then (q == 19716087) else (q == 19732760))) else (if q < 19735070 then (q == 19733982) else (if q < 19749509 then (q == 19735070) else (q == 19749509)))) else (if q < 19802175 then (if q < 19785426 then (q == 19772803) else (if q < 19795330 then (q == 19785426) else (q == 19795330))) else (if q < 19868919 then (q == 19802175) else (if q < 19884446 then (q == 19868919) else (q == 19884446))))) else (if q < 19939722 then (if q < 19903807 then (if q < 19887058 then (q == 19885668) else (if q < 19889531 then (q == 19887058) else (q == 19889531))) else (if q < 19923778 then (q == 19903807) else (if q < 19937112 then (q == 19923778) else (q == 19937112)))) else (if q < 19977396 then (if q < 19951646 then (q == 19939722) else (if q < 19974173 then (q == 19951646) else (q == 19974173))) else (if q < 20011847 then (q == 19977396) else (if q < 20047762 then (q == 20011847) else (q == 20047762)))))) else (if q < 20290499 then (if q < 20163533 then (if q < 20078076 then (if q < 20062038 then (q == 20059426) else (if q < 20064511 then (q == 20062038) else (q == 20064511))) else (if q < 20085906 then (q == 20078076) else (if q < 20146784 then (q == 20085906) else (q == 20146784)))) else (if q < 20217587 then (if q < 20199448 then (q == 20163533) else (if q < 20213724 then (q == 20199448) else (q == 20213724))) else (if q < 20256919 then (q == 20217587) else (if q < 20277968 then (q == 20256919) else (q == 20277968))))) else (if q < 20368652 then (if q < 20307925 then (if q < 20304448 then (q == 20290499) else (if q < 20306537 then (q == 20304448) else (q == 20306537))) else (if q < 20321197 then (q == 20307925) else (if q < 20350759 then (q == 20321197) else (q == 20350759)))) else (if q < 20391179 then (if q < 20372196 then (q == 20368652) else (if q < 20385401 then (q == 20372196) else (q == 20385401))) else (if q < 20392567 then (q == 20391179) else (if q < 20408605 then (q == 20392567) else (q == 20408605))))))))) else (if q < 22408088 then (if q < 21397789 then (if q < 20934472 then (if q < 20651342 then (if q < 20603943 then (if q < 20499656 then (if q < 20446279 then (q == 20442185) else (if q < 20481517 then (q == 20446279) else (q == 20481517))) else (if q < 20541777 then (q == 20499656) else (if q < 20559916 then (q == 20541777) else (q == 20559916)))) else (if q < 20634593 then (if q < 20608497 then (q == 20603943) else (if q < 20633505 then (q == 20608497) else (q == 20633505))) else (if q < 20634977 then (q == 20634593) else (if q < 20650254 then (q == 20634977) else (q == 20650254))))) else (if q < 20809573 then (if q < 20759382 then (if q < 20715586 then (q == 20651342) else (if q < 20724931 then (q == 20715586) else (q == 20724931))) else (if q < 20775846 then (q == 20759382) else (if q < 20785191 then (q == 20775846) else (q == 20785191)))) else (if q < 20917046 then (if q < 20819642 then (q == 20809573) else (if q < 20869833 then (q == 20819642) else (q == 20869833))) else (if q < 20917723 then (q == 20917046) else (if q < 20934077 then (q == 20917723) else (q == 20934077)))))) else (if q < 21220720 then (if q < 21068732 then (if q < 20977306 then (if q < 20950826 then (q == 20934472) else (if q < 20964034 then (q == 20950826) else (q == 20964034))) else (if q < 21025503 then (q == 20977306) else (if q < 21051983 then (q == 21025503) else (q == 21051983)))) else (if q < 21102388 then (if q < 21085763 then (q == 21068732) else (if q < 21098294 then (q == 21085763) else (q == 21098294))) else (if q < 21160460 then (q == 21102388) else (if q < 21194240 then (q == 21160460) else (q == 21194240))))) else (if q < 21351478 then (if q < 21307451 then (if q < 21260052 then (q == 21220720) else (if q < 21264606 then (q == 21260052) else (q == 21264606))) else (if q < 21316836 then (q == 21307451) else (if q < 21333585 then (q == 21316836) else (q == 21333585)))) else (if q < 21381040 then (if q < 21358644 then (q == 21351478) else (if q < 21371695 then (q == 21358644) else (q == 21371695))) else (if q < 21385029 then (q == 21381040) else (if q < 21395700 then (q == 21385029) else (q == 21395700))))))) else (if q < 21929434 then (if q < 21698361 then (if q < 21560009 then (if q < 21507343 then (if q < 21411738 then (q == 21397789) else (if q < 21418904 then (q == 21411738) else (q == 21418904))) else (if q < 21523381 then (q == 21507343) else (if q < 21525993 then (q == 21523381) else (q == 21525993)))) else (if q < 21647365 then (if q < 21590581 then (q == 21560009) else (if q < 21616331 then (q == 21590581) else (q == 21616331))) else (if q < 21661641 then (q == 21647365) else (if q < 21681612 then (q == 21661641) else (q == 21681612))))) else (if q < 21833318 then (if q < 21785719 then (if q < 21700973 then (q == 21698361) else (if q < 21724841 then (q == 21700973) else (q == 21724841))) else (if q < 21790089 then (q == 21785719) else (if q < 21816569 then (q == 21790089) else (q == 21816569)))) else (if q < 21852659 then (if q < 21835910 then (q == 21833318) else (if q < 21850349 then (q == 21835910) else (q == 21850349))) else (if q < 21856522 then (q == 21852659) else (if q < 21894196 then (q == 21856522) else (q == 21894196)))))) else (if q < 22143235 then (if q < 21989694 then (if q < 21944387 then (if q < 21930111 then (q == 21929434) else (if q < 21941775 then (q == 21930111) else (q == 21941775))) else (if q < 21946860 then (q == 21944387) else (if q < 21968255 then (q == 21946860) else (q == 21968255)))) else (if q < 22031502 then (if q < 22007587 then (q == 21989694) else (if q < 22014753 then (q == 22007587) else (q == 22014753))) else (if q < 22064371 then (q == 22031502) else (if q < 22081120 then (q == 22064371) else (q == 22081120))))) else (if q < 22272440 then (if q < 22204113 then (if q < 22166439 then (q == 22143235) else (if q < 22172848 then (q == 22166439) else (q == 22172848))) else (if q < 22233108 then (q == 22204113) else (if q < 22257490 then (q == 22233108) else (q == 22257490)))) else (if q < 22317750 then (if q < 22273528 then (q == 22272440) else (if q < 22274916 then (q == 22273528) else (q == 22274916))) else (if q < 22361777 then (q == 22317750) else (if q < 22363866 then (q == 22361777) else (q == 22363866)))))))) else (if q < 23429024 then (if q < 22860222 then (if q < 22641731 then (if q < 22533680 then (if q < 22448508 then (if q < 22409176 then (q == 22408088) else (if q < 22424126 then (q == 22409176) else (q == 22424126))) else (if q < 22473420 then (q == 22448508) else (if q < 22508768 then (q == 22473420) else (q == 22508768)))) else (if q < 22600496 then (if q < 22550305 then (q == 22533680) else (if q < 22597884 then (q == 22550305) else (q == 22597884))) else (if q < 22602969 then (q == 22600496) else (if q < 22617245 then (q == 22602969) else (q == 22617245))))) else (if q < 22799395 then (if q < 22701991 then (if q < 22691922 then (q == 22641731) else (if q < 22692306 then (q == 22691922) else (q == 22692306))) else (if q < 22737229 then (q == 22701991) else (if q < 22752182 then (q == 22737229) else (q == 22752182)))) else (if q < 22833175 then (if q < 22816426 then (q == 22799395) else (if q < 22828957 then (q == 22816426) else (q == 22828957))) else (if q < 22845706 then (q == 22833175) else (if q < 22859655 then (q == 22845706) else (q == 22859655)))))) else (if q < 23155623 then (if q < 23034635 then (if q < 22980643 then (if q < 22876971 then (q == 22860222) else (if q < 22931025 then (q == 22876971) else (q == 22931025))) else (if q < 23017886 then (q == 22980643) else (if q < 23019975 then (q == 23017886) else (q == 23019975)))) else (if q < 23129529 then (if q < 23065285 then (q == 23034635) else (if q < 23109312 then (q == 23065285) else (q == 23109312))) else (if q < 23146278 then (q == 23129529) else (if q < 23146955 then (q == 23146278) else (q == 23146955))))) else (if q < 23300576 then (if q < 23281215 then (if q < 23169572 then (q == 23155623) else (if q < 23278049 then (q == 23169572) else (q == 23278049))) else (if q < 23283827 then (q == 23281215) else (if q < 23297840 then (q == 23283827) else (q == 23297840)))) else (if q < 23364780 then (if q < 23348031 then (q == 23300576) else (if q < 23348415 then (q == 23348031) else (q == 23348415))) else (if q < 23374165 then (q == 23364780) else (if q < 23389692 then (q == 23374165) else (q == 23389692))))))) else (if q < 24030274 then (if q < 23765421 then (if q < 23583322 then (if q < 23489284 then (if q < 23442358 then (q == 23429024) else (if q < 23455504 then (q == 23442358) else (q == 23455504))) else (if q < 23563961 then (q == 23489284) else (if q < 23580710 then (q == 23563961) else (q == 23580710)))) else (if q < 23614356 then (if q < 23591152 then (q == 23583322) else (if q < 23607190 then (q == 23591152) else (q == 23607190))) else (if q < 23652030 then (q == 23614356) else (if q < 23704694 then (q == 23652030) else (q == 23704694))))) else (if q < 23896425 then (if q < 23843048 then (if q < 23782170 then (q == 23765421) else (if q < 23811783 then (q == 23782170) else (q == 23811783))) else (if q < 23872043 then (q == 23843048) else (if q < 23873898 then (q == 23872043) else (q == 23873898)))) else (if q < 23934158 then (if q < 23897102 then (q == 23896425) else (if q < 23913851 then (q == 23897102) else (q == 23913851))) else (if q < 23956685 then (q == 23934158) else (if q < 24025584 then (q == 23956685) else (q == 24025584)))))) else (if q < 24290437 then (if q < 24121700 then (if q < 24047023 then (if q < 24031362 then (q == 24030274) else (if q < 24045801 then (q == 24031362) else (q == 24045801))) else (if q < 24048111 then (q == 24047023) else (if q < 24098467 then (q == 24048111) else (q == 24098467)))) else (if q < 24200099 then (if q < 24139839 then (q == 24121700) else (if q < 24181960 then (q == 24139839) else (q == 24181960))) else (if q < 24236819 then (q == 24200099) else (if q < 24239431 then (q == 24236819) else (q == 24239431))))) else (if q < 24391117 then (if q < 24330857 then (if q < 24308139 then (q == 24290437) else (if q < 24324888 then (q == 24308139) else (q == 24324888))) else (if q < 24360803 then (q == 24330857) else (if q < 24375079 then (q == 24360803) else (q == 24375079)))) else (if q < 24467892 then (if q < 24399565 then (q == 24391117) else (if q < 24459825 then (q == 24399565) else (q == 24459825))) else (if q < 24499157 then (q == 24467892) else (if q < 24557229 then (q == 24499157) else (q == 24557229)))))))))) else (if q < 30542861 then (if q < 27095687 then (if q < 25778774 then (if q < 25055674 then (if q < 24794558 then (if q < 24681693 then (if q < 24607634 then (if q < 24591009 then (q == 24569960) else (if q < 24603540 then (q == 24591009) else (q == 24603540))) else (if q < 24617489 then (q == 24607634) else (if q < 24619578 then (q == 24617489) else (q == 24619578)))) else (if q < 24742571 then (if q < 24704220 then (q == 24681693) else (if q < 24741894 then (q == 24704220) else (q == 24741894))) else (if q < 24759320 then (q == 24742571) else (if q < 24777809 then (q == 24759320) else (q == 24777809))))) else (if q < 24946546 then (if q < 24886286 then (if q < 24795948 then (q == 24794558) else (if q < 24812697 then (q == 24795948) else (q == 24812697))) else (if q < 24900235 then (q == 24886286) else (if q < 24916984 then (q == 24900235) else (q == 24916984)))) else (if q < 25011878 then (if q < 24947634 then (q == 24946546) else (if q < 24986966 then (q == 24947634) else (q == 24986966))) else (if q < 25028627 then (q == 25011878) else (if q < 25037972 then (q == 25028627) else (q == 25037972)))))) else (if q < 25365024 then (if q < 25230764 then (if q < 25186858 then (if q < 25072423 then (q == 25055674) else (if q < 25122614 then (q == 25072423) else (q == 25122614))) else (if q < 25213338 then (q == 25186858) else (if q < 25230087 then (q == 25213338) else (q == 25230087)))) else (if q < 25338544 then (if q < 25247118 then (q == 25230764) else (if q < 25290965 then (q == 25247118) else (q == 25290965))) else (if q < 25341156 then (q == 25338544) else (if q < 25355169 then (q == 25341156) else (q == 25355169))))) else (if q < 25629877 then (if q < 25512833 then (if q < 25415429 then (q == 25365024) else (if q < 25473501 then (q == 25415429) else (q == 25473501))) else (if q < 25569617 then (q == 25512833) else (if q < 25573093 then (q == 25569617) else (q == 25573093)))) else (if q < 25671685 then (if q < 25647770 then (q == 25629877) else (if q < 25664519 then (q == 25647770) else (q == 25664519))) else (if q < 25684736 then (q == 25671685) else (if q < 25694081 then (q == 25684736) else (q == 25694081))))))) else (if q < 26381506 then (if q < 26129610 then (if q < 25997265 then (if q < 25929372 then (if q < 25839034 then (q == 25778774) else (if q < 25912623 then (q == 25839034) else (q == 25912623))) else (if q < 25947074 then (q == 25929372) else (if q < 25994653 then (q == 25947074) else (q == 25994653)))) else (if q < 26088691 then (if q < 26014014 then (q == 25997265) else (if q < 26038500 then (q == 26014014) else (q == 26038500))) else (if q < 26098760 then (q == 26088691) else (if q < 26103130 then (q == 26098760) else (q == 26103130))))) else (if q < 26243152 then (if q < 26207237 then (if q < 26148951 then (q == 26129610) else (if q < 26190488 then (q == 26148951) else (q == 26190488))) else (if q < 26225726 then (q == 26207237) else (if q < 26242475 then (q == 26225726) else (q == 26242475)))) else (if q < 26327794 then (if q < 26257428 then (q == 26243152) else (if q < 26320628 then (q == 26257428) else (q == 26320628))) else (if q < 26365468 then (q == 26327794) else (if q < 26377412 then (q == 26365468) else (q == 26377412)))))) else (if q < 26694609 then (if q < 26585481 then (if q < 26517154 then (if q < 26434883 then (q == 26381506) else (if q < 26485889 then (q == 26434883) else (q == 26485889))) else (if q < 26525221 then (q == 26517154) else (if q < 26570531 then (q == 26525221) else (q == 26570531)))) else (if q < 26660158 then (if q < 26586569 then (q == 26585481) else (if q < 26624243 then (q == 26586569) else (q == 26624243))) else (if q < 26674818 then (q == 26660158) else (if q < 26676907 then (q == 26674818) else (q == 26676907))))) else (if q < 26863346 then (if q < 26786461 then (if q < 26744800 then (q == 26694609) else (if q < 26761549 then (q == 26744800) else (q == 26761549))) else (if q < 26803086 then (q == 26786461) else (if q < 26853277 then (q == 26803086) else (q == 26853277)))) else (if q < 26954772 then (if q < 26913537 then (q == 26863346) else (if q < 26938023 then (q == 26913537) else (q == 26938023))) else (if q < 27004963 then (q == 26954772) else (if q < 27069207 then (q == 27004963) else (q == 27069207)))))))) else (if q < 28643898 then (if q < 27965071 then (if q < 27536608 then (if q < 27270667 then (if q < 27129467 then (if q < 27112436 then (q == 27095687) else (if q < 27113003 then (q == 27112436) else (q == 27113003))) else (if q < 27141998 then (q == 27129467) else (if q < 27173263 then (q == 27141998) else (q == 27173263)))) else (if q < 27333016 then (if q < 27280352 then (q == 27270667) else (if q < 27330927 then (q == 27280352) else (q == 27330927))) else (if q < 27422353 then (q == 27333016) else (if q < 27442570 then (q == 27422353) else (q == 27442570))))) else (if q < 27742065 then (if q < 27661072 then (if q < 27596868 then (q == 27536608) else (if q < 27610881 then (q == 27596868) else (q == 27610881))) else (if q < 27687206 then (q == 27661072) else (if q < 27725316 then (q == 27687206) else (q == 27725316)))) else (if q < 27877002 then (if q < 27768545 then (q == 27742065) else (if q < 27829423 then (q == 27768545) else (q == 27829423))) else (if q < 27879614 then (q == 27877002) else (if q < 27896363 then (q == 27879614) else (q == 27896363)))))) else (if q < 28283055 then (if q < 28156089 then (if q < 28108075 then (if q < 28004403 then (q == 27965071) else (if q < 28078462 then (q == 28004403) else (q == 28078462))) else (if q < 28124824 then (q == 28108075) else (if q < 28139340 then (q == 28124824) else (q == 28139340)))) else (if q < 28209466 then (if q < 28186939 then (q == 28156089) else (if q < 28192717 then (q == 28186939) else (q == 28192717))) else (if q < 28210143 then (q == 28209466) else (if q < 28247817 then (q == 28210143) else (q == 28247817))))) else (if q < 28492212 then (if q < 28382077 then (if q < 28343315 then (q == 28283055) else (if q < 28344403 then (q == 28343315) else (q == 28344403))) else (if q < 28434741 then (q == 28382077) else (if q < 28452880 then (q == 28434741) else (q == 28452880)))) else (if q < 28576958 then (if q < 28552472 then (q == 28492212) else (if q < 28560920 then (q == 28552472) else (q == 28560920))) else (if q < 28621180 then (q == 28576958) else (if q < 28627149 then (q == 28621180) else (q == 28627149))))))) else (if q < 29604006 then (if q < 29090850 then (if q < 28903926 then (if q < 28780933 then (if q < 28712606 then (q == 28643898) else (if q < 28751938 then (q == 28712606) else (q == 28751938))) else (if q < 28812198 then (q == 28780933) else (if q < 28870270 then (q == 28812198) else (q == 28870270)))) else (if q < 29038186 then (if q < 28920675 then (q == 28903926) else (if q < 28995352 then (q == 28920675) else (q == 28995352))) else (if q < 29054935 then (q == 29038186) else (if q < 29055612 then (q == 29054935) else (q == 29055612))))) else (if q < 29324919 then (if q < 29199327 then (if q < 29108989 then (q == 29090850) else (if q < 29153016 then (q == 29108989) else (q == 29153016))) else (if q < 29213276 then (q == 29199327) else (if q < 29300007 then (q == 29213276) else (q == 29300007)))) else (if q < 29499899 then (if q < 29337681 then (q == 29324919) else (if q < 29368715 then (q == 29337681) else (q == 29368715))) else (if q < 29526379 then (q == 29499899) else (if q < 29587257 then (q == 29526379) else (q == 29587257)))))) else (if q < 30165404 then (if q < 29882658 then (if q < 29668210 then (if q < 29651461 then (q == 29604006) else (if q < 29654197 then (q == 29651461) else (q == 29654197))) else (if q < 29809125 then (q == 29668210) else (if q < 29825874 then (q == 29809125) else (q == 29825874)))) else (if q < 30021012 then (if q < 29886752 then (q == 29882658) else (if q < 29960811 then (q == 29886752) else (q == 29960811))) else (if q < 30075066 then (q == 30021012) else (if q < 30091815 then (q == 30075066) else (q == 30091815))))) else (if q < 30334792 then (if q < 30250046 then (if q < 30199855 then (q == 30165404) else (if q < 30225664 then (q == 30199855) else (q == 30225664))) else (if q < 30260115 then (q == 30250046) else (if q < 30310306 then (q == 30260115) else (q == 30310306)))) else (if q < 30443269 then (if q < 30351541 then (q == 30334792) else (if q < 30401732 then (q == 30351541) else (q == 30401732))) else (if q < 30503529 then (q == 30443269) else (if q < 30538767 then (q == 30503529) else (q == 30538767))))))))) else (if q < 35846174 then (if q < 32873961 then (if q < 31583708 then (if q < 31007650 then (if q < 30785598 then (if q < 30678509 then (if q < 30634287 then (q == 30542861) else (if q < 30677121 then (q == 30634287) else (q == 30677121))) else (if q < 30694547 then (q == 30678509) else (if q < 30747924 then (q == 30694547) else (q == 30747924)))) else (if q < 30920535 then (if q < 30821513 then (q == 30785598) else (if q < 30838262 then (q == 30821513) else (q == 30838262))) else (if q < 30937284 then (q == 30920535) else (if q < 30973199 then (q == 30937284) else (q == 30973199))))) else (if q < 31251064 then (if q < 31099378 then (if q < 31057841 then (q == 31007650) else (if q < 31095515 then (q == 31057841) else (q == 31095515))) else (if q < 31116127 then (q == 31099378) else (if q < 31166318 then (q == 31116127) else (q == 31166318)))) else (if q < 31408728 then (if q < 31290396 then (q == 31251064) else (if q < 31382248 then (q == 31290396) else (q == 31382248))) else (if q < 31426044 then (q == 31408728) else (if q < 31533133 then (q == 31426044) else (q == 31533133)))))) else (if q < 32421116 then (if q < 32132395 then (if q < 31849649 then (if q < 31593393 then (q == 31583708) else (if q < 31644586 then (q == 31593393) else (q == 31644586))) else (if q < 32038357 then (q == 31849649) else (if q < 32082204 then (q == 32038357) else (q == 32082204)))) else (if q < 32300695 then (if q < 32142464 then (q == 32132395) else (if q < 32192655 then (q == 32142464) else (q == 32192655))) else (if q < 32317444 then (q == 32300695) else (if q < 32392121 then (q == 32317444) else (q == 32392121))))) else (if q < 32596096 then (if q < 32543432 then (if q < 32452381 then (q == 32421116) else (if q < 32505758 then (q == 32452381) else (q == 32505758))) else (if q < 32559470 then (q == 32543432) else (if q < 32560858 then (q == 32559470) else (q == 32560858)))) else (if q < 32738313 then (if q < 32695118 then (q == 32596096) else (if q < 32734450 then (q == 32695118) else (q == 32734450))) else (if q < 32788504 then (q == 32738313) else (if q < 32805253 then (q == 32788504) else (q == 32805253))))))) else (if q < 34425781 then (if q < 33633973 then (if q < 33156707 then (if q < 32977864 then (if q < 32889999 then (q == 32873961) else (if q < 32940190 then (q == 32889999) else (q == 32940190))) else (if q < 33048230 then (q == 32977864) else (if q < 33064979 then (q == 33048230) else (q == 33064979)))) else (if q < 33308393 then (if q < 33216967 then (q == 33156707) else (if q < 33290967 then (q == 33216967) else (q == 33290967))) else (if q < 33351227 then (q == 33308393) else (if q < 33466057 then (q == 33351227) else (q == 33466057))))) else (if q < 34182367 then (if q < 33900298 then (if q < 33650722 then (q == 33633973) else (if q < 33840038 then (q == 33650722) else (q == 33840038))) else (if q < 33964502 then (q == 33900298) else (if q < 34122166 then (q == 33964502) else (q == 34122166)))) else (if q < 34317304 then (if q < 34183044 then (q == 34182367) else (if q < 34199793 then (q == 34183044) else (q == 34199793))) else (if q < 34334053 then (q == 34317304) else (if q < 34388107 then (q == 34334053) else (q == 34388107)))))) else (if q < 34947328 then (if q < 34647833 then (if q < 34512896 then (if q < 34478445 then (q == 34425781) else (if q < 34496147 then (q == 34478445) else (q == 34496147))) else (if q < 34563087 then (q == 34512896) else (if q < 34616799 then (q == 34563087) else (q == 34616799)))) else (if q < 34855902 then (if q < 34756310 then (q == 34647833) else (if q < 34795642 then (q == 34756310) else (q == 34795642))) else (if q < 34929902 then (q == 34855902) else (if q < 34930579 then (q == 34929902) else (q == 34930579))))) else (if q < 35233576 then (if q < 35098639 then (if q < 34990162 then (q == 34947328) else (if q < 35081890 then (q == 34990162) else (q == 35081890))) else (if q < 35134554 then (q == 35098639) else (if q < 35173316 then (q == 35134554) else (q == 35173316)))) else (if q < 35412419 then (if q < 35272908 then (q == 35233576) else (if q < 35408556 then (q == 35272908) else (q == 35408556))) else (if q < 35603437 then (q == 35412419) else (if q < 35829425 then (q == 35603437) else (q == 35829425)))))))) else (if q < 39585949 then (if q < 37822550 then (if q < 36856473 then (if q < 36445436 then (if q < 36374633 then (if q < 35957627 then (q == 35846174) else (if q < 36064716 then (q == 35957627) else (q == 36064716))) else (if q < 36378496 then (q == 36374633) else (if q < 36395245 then (q == 36378496) else (q == 36395245)))) else (if q < 36705162 then (if q < 36553476 then (q == 36445436) else (if q < 36613736 then (q == 36553476) else (q == 36613736))) else (if q < 36720825 then (q == 36705162) else (if q < 36812251 then (q == 36720825) else (q == 36812251))))) else (if q < 37139219 then (if q < 37047491 then (if q < 36872511 then (q == 36856473) else (if q < 37030742 then (q == 36872511) else (q == 37030742))) else (if q < 37051354 then (q == 37047491) else (if q < 37101545 then (q == 37051354) else (q == 37101545)))) else (if q < 37468360 then (if q < 37290905 then (q == 37139219) else (if q < 37361271 then (q == 37290905) else (q == 37361271))) else (if q < 37469748 then (q == 37468360) else (if q < 37604008 then (q == 37469748) else (q == 37604008)))))) else (if q < 38809188 then (if q < 38495408 then (if q < 38153079 then (if q < 37886754 then (q == 37822550) else (if q < 37947014 then (q == 37886754) else (q == 37947014))) else (if q < 38435825 then (q == 38153079) else (if q < 38478659 then (q == 38435825) else (q == 38478659)))) else (if q < 38630345 then (if q < 38496085 then (q == 38495408) else (if q < 38570085 then (q == 38496085) else (q == 38570085))) else (if q < 38738822 then (q == 38630345) else (if q < 38778154 then (q == 38738822) else (q == 38778154))))) else (if q < 39242943 then (if q < 39091934 then (if q < 38913091 then (q == 38809188) else (if q < 38929840 then (q == 38913091) else (q == 38929840))) else (if q < 39108683 then (q == 39091934) else (if q < 39226194 then (q == 39108683) else (q == 39226194)))) else (if q < 39394931 then (if q < 39243620 then (q == 39242943) else (if q < 39334671 then (q == 39243620) else (q == 39334671))) else (if q < 39486357 then (q == 39394931) else (if q < 39525689 then (q == 39486357) else (q == 39525689))))))) else (if q < 43091195 then (if q < 41283523 then (if q < 40691537 then (if q < 40377757 then (if q < 40142466 then (q == 39585949) else (if q < 40361008 then (q == 40142466) else (q == 40361008))) else (if q < 40535988 then (q == 40377757) else (if q < 40687674 then (q == 40535988) else (q == 40687674)))) else (if q < 41033866 then (if q < 40866517 then (q == 40691537) else (if q < 40973606 then (q == 40866517) else (q == 40973606))) else (if q < 41108543 then (q == 41033866) else (if q < 41125292 then (q == 41108543) else (q == 41125292))))) else (if q < 42418337 then (if q < 41781401 then (if q < 41343783 then (q == 41283523) else (if q < 41452260 then (q == 41343783) else (q == 41452260))) else (if q < 42135591 then (q == 41781401) else (if q < 42199795 then (q == 42135591) else (q == 42199795)))) else (if q < 42791700 then (if q < 42731440 then (q == 42418337) else (if q < 42748866 then (q == 42731440) else (q == 42748866))) else (if q < 42883126 then (q == 42791700) else (if q < 43074446 then (q == 42883126) else (q == 43074446)))))) else (if q < 45286647 then (if q < 43821981 then (if q < 43404975 then (if q < 43165872 then (q == 43091195) else (if q < 43226132 then (q == 43165872) else (q == 43226132))) else (if q < 43539235 then (q == 43404975) else (if q < 43647712 then (q == 43539235) else (q == 43647712)))) else (if q < 44674049 then (if q < 43838730 then (q == 43821981) else (if q < 44613789 then (q == 43838730) else (q == 44613789))) else (if q < 44849029 then (q == 44674049) else (if q < 45269898 then (q == 44849029) else (q == 45269898))))) else (if q < 47387487 then (if q < 46731378 then (if q < 45421584 then (q == 45286647) else (if q < 45596564 then (q == 45421584) else (q == 45596564))) else (if q < 47044481 then (q == 46731378) else (if q < 47327227 then (q == 47044481) else (q == 47327227)))) else (if q < 48926830 then (if q < 47478913 then (q == 47387487) else (if q < 48135022 then (q == 47478913) else (q == 48135022))) else (if q < 49582939 then (q == 48926830) else (if q < 51640268 then (q == 49582939) else (q == 51640268))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5Chunk0 : scan (rejectedDemand queries 140582102 7365066 hit5) (upCost.drop 1) 5 72936156 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5Chunk1 : scan (rejectedDemand queries 140582102 7365066 hit5) (upCost.drop 2) 4 70453975 2482181 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5Chunk2 : scan (rejectedDemand queries 140582102 7365066 hit5) (upCost.drop 2) 3 66332859 6603297 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5Chunk3 : scan (rejectedDemand queries 140582102 7365066 hit5) (upCost.drop 1) 4 70453975 2482181 = false := by
  change scan (rejectedDemand queries 140582102 7365066 hit5) (4121116 :: upCost.drop 2) 4 70453975 2482181 = false
  exact scan_reassemble (rejectedDemand queries 140582102 7365066 hit5) 4121116 (upCost.drop 2) 4 70453975 2482181
    (by decide) (by decide) up5Chunk1 up5Chunk2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 140582102 7365066 hit5) (upCost.drop 0) 5 72936156 0 = false := by
  change scan (rejectedDemand queries 140582102 7365066 hit5) (2482181 :: upCost.drop 1) 5 72936156 0 = false
  exact scan_reassemble (rejectedDemand queries 140582102 7365066 hit5) 2482181 (upCost.drop 1) 5 72936156 0
    (by decide) (by decide) up5Chunk0 up5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 33) 3 51640268 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 33) 2 37668387 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 32) 3 51640268 0 = false := by
  change scan (hit5) (13971881 :: downCost.drop 33) 3 51640268 0 = false
  exact scan_reassemble (hit5) 13971881 (downCost.drop 33) 3 51640268 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 32) 2 37690306 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 31) 3 51640268 0 = false := by
  change scan (hit5) (13949962 :: downCost.drop 32) 3 51640268 0 = false
  exact scan_reassemble (hit5) 13949962 (downCost.drop 32) 3 51640268 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 31) 2 37702750 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 30) 3 51640268 0 = false := by
  change scan (hit5) (13937518 :: downCost.drop 31) 3 51640268 0 = false
  exact scan_reassemble (hit5) 13937518 (downCost.drop 31) 3 51640268 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 30) 2 37746716 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 29) 3 51640268 0 = false := by
  change scan (hit5) (13893552 :: downCost.drop 30) 3 51640268 0 = false
  exact scan_reassemble (hit5) 13893552 (downCost.drop 30) 3 51640268 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 29) 2 37782167 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 28) 3 51640268 0 = false := by
  change scan (hit5) (13858101 :: downCost.drop 29) 3 51640268 0 = false
  exact scan_reassemble (hit5) 13858101 (downCost.drop 29) 3 51640268 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 28) 2 37845850 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 27) 3 51640268 0 = false := by
  change scan (hit5) (13794418 :: downCost.drop 28) 3 51640268 0 = false
  exact scan_reassemble (hit5) 13794418 (downCost.drop 28) 3 51640268 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 27) 2 37953296 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 26) 3 51640268 0 = false := by
  change scan (hit5) (13686972 :: downCost.drop 27) 3 51640268 0 = false
  exact scan_reassemble (hit5) 13686972 (downCost.drop 27) 3 51640268 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 26) 2 38018009 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 25) 3 51640268 0 = false := by
  change scan (hit5) (13622259 :: downCost.drop 26) 3 51640268 0 = false
  exact scan_reassemble (hit5) 13622259 (downCost.drop 26) 3 51640268 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 25) 2 38053386 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 24) 3 51640268 0 = false := by
  change scan (hit5) (13586882 :: downCost.drop 25) 3 51640268 0 = false
  exact scan_reassemble (hit5) 13586882 (downCost.drop 25) 3 51640268 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 24) 2 38130589 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 23) 3 51640268 0 = false := by
  change scan (hit5) (13509679 :: downCost.drop 24) 3 51640268 0 = false
  exact scan_reassemble (hit5) 13509679 (downCost.drop 24) 3 51640268 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 23) 2 38172583 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 22) 3 51640268 0 = false := by
  change scan (hit5) (13467685 :: downCost.drop 23) 3 51640268 0 = false
  exact scan_reassemble (hit5) 13467685 (downCost.drop 23) 3 51640268 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 22) 2 38263788 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 21) 3 51640268 0 = false := by
  change scan (hit5) (13376480 :: downCost.drop 22) 3 51640268 0 = false
  exact scan_reassemble (hit5) 13376480 (downCost.drop 22) 3 51640268 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 21) 2 38668360 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 20) 3 51640268 0 = false := by
  change scan (hit5) (12971908 :: downCost.drop 21) 3 51640268 0 = false
  exact scan_reassemble (hit5) 12971908 (downCost.drop 21) 3 51640268 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 20) 2 38811507 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 19) 3 51640268 0 = false := by
  change scan (hit5) (12828761 :: downCost.drop 20) 3 51640268 0 = false
  exact scan_reassemble (hit5) 12828761 (downCost.drop 20) 3 51640268 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 19) 2 39052238 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 18) 3 51640268 0 = false := by
  change scan (hit5) (12588030 :: downCost.drop 19) 3 51640268 0 = false
  exact scan_reassemble (hit5) 12588030 (downCost.drop 19) 3 51640268 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 18) 2 39139845 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 17) 3 51640268 0 = false := by
  change scan (hit5) (12500423 :: downCost.drop 18) 3 51640268 0 = false
  exact scan_reassemble (hit5) 12500423 (downCost.drop 18) 3 51640268 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 17) 2 39638109 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 16) 3 51640268 0 = false := by
  change scan (hit5) (12002159 :: downCost.drop 17) 3 51640268 0 = false
  exact scan_reassemble (hit5) 12002159 (downCost.drop 17) 3 51640268 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 16) 2 39750614 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 15) 3 51640268 0 = false := by
  change scan (hit5) (11889654 :: downCost.drop 16) 3 51640268 0 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 16) 3 51640268 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 15) 2 40115979 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 14) 3 51640268 0 = false := by
  change scan (hit5) (11524289 :: downCost.drop 15) 3 51640268 0 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 15) 3 51640268 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 14) 2 40525723 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 13) 3 51640268 0 = false := by
  change scan (hit5) (11114545 :: downCost.drop 14) 3 51640268 0 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 14) 3 51640268 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 14) 2 40825242 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 14) 1 29710697 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 13) 2 40825242 10815026 = false := by
  change scan (hit5) (11114545 :: downCost.drop 14) 2 40825242 10815026 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 14) 2 40825242 10815026
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 12) 3 51640268 0 = false := by
  change scan (hit5) (10815026 :: downCost.drop 13) 3 51640268 0 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 13) 3 51640268 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 14) 2 41316695 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 14) 1 30202150 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 13) 2 41316695 10323573 = false := by
  change scan (hit5) (11114545 :: downCost.drop 14) 2 41316695 10323573 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 14) 2 41316695 10323573
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 13) 1 30501669 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 12) 2 41316695 10323573 = false := by
  change scan (hit5) (10815026 :: downCost.drop 13) 2 41316695 10323573 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 13) 2 41316695 10323573
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 11) 3 51640268 0 = false := by
  change scan (hit5) (10323573 :: downCost.drop 12) 3 51640268 0 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 12) 3 51640268 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 14) 2 41862031 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 14) 1 30747486 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 13) 2 41862031 9778237 = false := by
  change scan (hit5) (11114545 :: downCost.drop 14) 2 41862031 9778237 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 14) 2 41862031 9778237
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 13) 1 31047005 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 12) 2 41862031 9778237 = false := by
  change scan (hit5) (10815026 :: downCost.drop 13) 2 41862031 9778237 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 13) 2 41862031 9778237
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 12) 1 31538458 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 11) 2 41862031 9778237 = false := by
  change scan (hit5) (10323573 :: downCost.drop 12) 2 41862031 9778237 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 12) 2 41862031 9778237
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 10) 3 51640268 0 = false := by
  change scan (hit5) (9778237 :: downCost.drop 11) 3 51640268 0 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 11) 3 51640268 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 14) 2 42056437 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 14) 1 30941892 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 13) 2 42056437 9583831 = false := by
  change scan (hit5) (11114545 :: downCost.drop 14) 2 42056437 9583831 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 14) 2 42056437 9583831
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 13) 1 31241411 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 12) 2 42056437 9583831 = false := by
  change scan (hit5) (10815026 :: downCost.drop 13) 2 42056437 9583831 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 13) 2 42056437 9583831
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 12) 1 31732864 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 11) 2 42056437 9583831 = false := by
  change scan (hit5) (10323573 :: downCost.drop 12) 2 42056437 9583831 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 12) 2 42056437 9583831
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 11) 1 32278200 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 10) 2 42056437 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 11) 2 42056437 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 11) 2 42056437 9583831
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 9) 3 51640268 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 10) 3 51640268 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 10) 3 51640268 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 14) 2 43129688 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 14) 1 32015143 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 13) 2 43129688 8510580 = false := by
  change scan (hit5) (11114545 :: downCost.drop 14) 2 43129688 8510580 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 14) 2 43129688 8510580
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 13) 1 32314662 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 12) 2 43129688 8510580 = false := by
  change scan (hit5) (10815026 :: downCost.drop 13) 2 43129688 8510580 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 13) 2 43129688 8510580
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 12) 1 32806115 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 11) 2 43129688 8510580 = false := by
  change scan (hit5) (10323573 :: downCost.drop 12) 2 43129688 8510580 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 12) 2 43129688 8510580
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 11) 1 33351451 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 10) 2 43129688 8510580 = false := by
  change scan (hit5) (9778237 :: downCost.drop 11) 2 43129688 8510580 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 11) 2 43129688 8510580
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 10) 1 33545857 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 9) 2 43129688 8510580 = false := by
  change scan (hit5) (9583831 :: downCost.drop 10) 2 43129688 8510580 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 10) 2 43129688 8510580
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 8) 3 51640268 0 = false := by
  change scan (hit5) (8510580 :: downCost.drop 9) 3 51640268 0 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 9) 3 51640268 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 14) 2 43365624 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 14) 1 32251079 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 13) 2 43365624 8274644 = false := by
  change scan (hit5) (11114545 :: downCost.drop 14) 2 43365624 8274644 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 14) 2 43365624 8274644
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 13) 1 32550598 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 12) 2 43365624 8274644 = false := by
  change scan (hit5) (10815026 :: downCost.drop 13) 2 43365624 8274644 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 13) 2 43365624 8274644
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 12) 1 33042051 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 11) 2 43365624 8274644 = false := by
  change scan (hit5) (10323573 :: downCost.drop 12) 2 43365624 8274644 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 12) 2 43365624 8274644
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 11) 1 33587387 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 10) 2 43365624 8274644 = false := by
  change scan (hit5) (9778237 :: downCost.drop 11) 2 43365624 8274644 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 11) 2 43365624 8274644
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 10) 1 33781793 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 9) 2 43365624 8274644 = false := by
  change scan (hit5) (9583831 :: downCost.drop 10) 2 43365624 8274644 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 10) 2 43365624 8274644
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 9) 1 34855044 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 8) 2 43365624 8274644 = false := by
  change scan (hit5) (8510580 :: downCost.drop 9) 2 43365624 8274644 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 9) 2 43365624 8274644
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 7) 3 51640268 0 = false := by
  change scan (hit5) (8274644 :: downCost.drop 8) 3 51640268 0 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 8) 3 51640268 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 14) 2 43860001 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 14) 1 32745456 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 13) 2 43860001 7780267 = false := by
  change scan (hit5) (11114545 :: downCost.drop 14) 2 43860001 7780267 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 14) 2 43860001 7780267
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 13) 1 33044975 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 12) 2 43860001 7780267 = false := by
  change scan (hit5) (10815026 :: downCost.drop 13) 2 43860001 7780267 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 13) 2 43860001 7780267
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 12) 1 33536428 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 11) 2 43860001 7780267 = false := by
  change scan (hit5) (10323573 :: downCost.drop 12) 2 43860001 7780267 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 12) 2 43860001 7780267
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 11) 1 34081764 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 10) 2 43860001 7780267 = false := by
  change scan (hit5) (9778237 :: downCost.drop 11) 2 43860001 7780267 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 11) 2 43860001 7780267
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 10) 1 34276170 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 9) 2 43860001 7780267 = false := by
  change scan (hit5) (9583831 :: downCost.drop 10) 2 43860001 7780267 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 10) 2 43860001 7780267
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 9) 1 35349421 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 8) 2 43860001 7780267 = false := by
  change scan (hit5) (8510580 :: downCost.drop 9) 2 43860001 7780267 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 9) 2 43860001 7780267
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 8) 1 35585357 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 7) 2 43860001 7780267 = false := by
  change scan (hit5) (8274644 :: downCost.drop 8) 2 43860001 7780267 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 8) 2 43860001 7780267
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 6) 3 51640268 0 = false := by
  change scan (hit5) (7780267 :: downCost.drop 7) 3 51640268 0 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 7) 3 51640268 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 14) 2 44118754 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 14) 1 33004209 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 13) 2 44118754 7521514 = false := by
  change scan (hit5) (11114545 :: downCost.drop 14) 2 44118754 7521514 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 14) 2 44118754 7521514
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 13) 1 33303728 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 12) 2 44118754 7521514 = false := by
  change scan (hit5) (10815026 :: downCost.drop 13) 2 44118754 7521514 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 13) 2 44118754 7521514
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 12) 1 33795181 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 11) 2 44118754 7521514 = false := by
  change scan (hit5) (10323573 :: downCost.drop 12) 2 44118754 7521514 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 12) 2 44118754 7521514
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 11) 1 34340517 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 10) 2 44118754 7521514 = false := by
  change scan (hit5) (9778237 :: downCost.drop 11) 2 44118754 7521514 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 11) 2 44118754 7521514
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 10) 1 34534923 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 9) 2 44118754 7521514 = false := by
  change scan (hit5) (9583831 :: downCost.drop 10) 2 44118754 7521514 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 10) 2 44118754 7521514
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 9) 1 35608174 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 8) 2 44118754 7521514 = false := by
  change scan (hit5) (8510580 :: downCost.drop 9) 2 44118754 7521514 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 9) 2 44118754 7521514
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 8) 1 35844110 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 7) 2 44118754 7521514 = false := by
  change scan (hit5) (8274644 :: downCost.drop 8) 2 44118754 7521514 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 8) 2 44118754 7521514
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 7) 1 36338487 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 6) 2 44118754 7521514 = false := by
  change scan (hit5) (7780267 :: downCost.drop 7) 2 44118754 7521514 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 7) 2 44118754 7521514
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 5) 3 51640268 0 = false := by
  change scan (hit5) (7521514 :: downCost.drop 6) 3 51640268 0 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 6) 3 51640268 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 14) 2 45843255 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 14) 1 34728710 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 13) 2 45843255 5797013 = false := by
  change scan (hit5) (11114545 :: downCost.drop 14) 2 45843255 5797013 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 14) 2 45843255 5797013
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 13) 1 35028229 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 12) 2 45843255 5797013 = false := by
  change scan (hit5) (10815026 :: downCost.drop 13) 2 45843255 5797013 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 13) 2 45843255 5797013
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 12) 1 35519682 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 11) 2 45843255 5797013 = false := by
  change scan (hit5) (10323573 :: downCost.drop 12) 2 45843255 5797013 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 12) 2 45843255 5797013
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 11) 1 36065018 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 10) 2 45843255 5797013 = false := by
  change scan (hit5) (9778237 :: downCost.drop 11) 2 45843255 5797013 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 11) 2 45843255 5797013
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 10) 1 36259424 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 9) 2 45843255 5797013 = false := by
  change scan (hit5) (9583831 :: downCost.drop 10) 2 45843255 5797013 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 10) 2 45843255 5797013
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 9) 1 37332675 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 8) 2 45843255 5797013 = false := by
  change scan (hit5) (8510580 :: downCost.drop 9) 2 45843255 5797013 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 9) 2 45843255 5797013
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 8) 1 37568611 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 7) 2 45843255 5797013 = false := by
  change scan (hit5) (8274644 :: downCost.drop 8) 2 45843255 5797013 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 8) 2 45843255 5797013
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 7) 1 38062988 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 6) 2 45843255 5797013 = false := by
  change scan (hit5) (7780267 :: downCost.drop 7) 2 45843255 5797013 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 7) 2 45843255 5797013
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 6) 1 38321741 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 5) 2 45843255 5797013 = false := by
  change scan (hit5) (7521514 :: downCost.drop 6) 2 45843255 5797013 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 6) 2 45843255 5797013
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 4) 3 51640268 0 = false := by
  change scan (hit5) (5797013 :: downCost.drop 5) 3 51640268 0 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 5) 3 51640268 0
    (by decide) (by decide) down5Chunk128 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 14) 2 47888480 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 14) 1 36773935 14866333 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 13) 2 47888480 3751788 = false := by
  change scan (hit5) (11114545 :: downCost.drop 14) 2 47888480 3751788 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 14) 2 47888480 3751788
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 13) 1 37073454 14566814 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 12) 2 47888480 3751788 = false := by
  change scan (hit5) (10815026 :: downCost.drop 13) 2 47888480 3751788 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 13) 2 47888480 3751788
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 12) 1 37564907 14075361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 11) 2 47888480 3751788 = false := by
  change scan (hit5) (10323573 :: downCost.drop 12) 2 47888480 3751788 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 12) 2 47888480 3751788
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 11) 1 38110243 13530025 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 10) 2 47888480 3751788 = false := by
  change scan (hit5) (9778237 :: downCost.drop 11) 2 47888480 3751788 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 11) 2 47888480 3751788
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 10) 1 38304649 13335619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 9) 2 47888480 3751788 = false := by
  change scan (hit5) (9583831 :: downCost.drop 10) 2 47888480 3751788 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 10) 2 47888480 3751788
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 9) 1 39377900 12262368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 8) 2 47888480 3751788 = false := by
  change scan (hit5) (8510580 :: downCost.drop 9) 2 47888480 3751788 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 9) 2 47888480 3751788
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 8) 1 39613836 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 7) 2 47888480 3751788 = false := by
  change scan (hit5) (8274644 :: downCost.drop 8) 2 47888480 3751788 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 8) 2 47888480 3751788
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 7) 1 40108213 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 6) 2 47888480 3751788 = false := by
  change scan (hit5) (7780267 :: downCost.drop 7) 2 47888480 3751788 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 7) 2 47888480 3751788
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 6) 1 40366966 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 5) 2 47888480 3751788 = false := by
  change scan (hit5) (7521514 :: downCost.drop 6) 2 47888480 3751788 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 6) 2 47888480 3751788
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 5) 1 42091467 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 4) 2 47888480 3751788 = false := by
  change scan (hit5) (5797013 :: downCost.drop 5) 2 47888480 3751788 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 5) 2 47888480 3751788
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 3) 3 51640268 0 = false := by
  change scan (hit5) (3751788 :: downCost.drop 4) 3 51640268 0 = false
  exact scan_reassemble (hit5) 3751788 (downCost.drop 4) 3 51640268 0
    (by decide) (by decide) down5Chunk148 down5Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 14) 2 48647915 2992353 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 14) 1 37533370 14106898 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 13) 2 48647915 2992353 = false := by
  change scan (hit5) (11114545 :: downCost.drop 14) 2 48647915 2992353 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 14) 2 48647915 2992353
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 13) 1 37832889 13807379 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 12) 2 48647915 2992353 = false := by
  change scan (hit5) (10815026 :: downCost.drop 13) 2 48647915 2992353 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 13) 2 48647915 2992353
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 12) 1 38324342 13315926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 11) 2 48647915 2992353 = false := by
  change scan (hit5) (10323573 :: downCost.drop 12) 2 48647915 2992353 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 12) 2 48647915 2992353
    (by decide) (by decide) down5Chunk175 down5Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 11) 1 38869678 12770590 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 10) 2 48647915 2992353 = false := by
  change scan (hit5) (9778237 :: downCost.drop 11) 2 48647915 2992353 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 11) 2 48647915 2992353
    (by decide) (by decide) down5Chunk177 down5Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 10) 1 39064084 12576184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 9) 2 48647915 2992353 = false := by
  change scan (hit5) (9583831 :: downCost.drop 10) 2 48647915 2992353 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 10) 2 48647915 2992353
    (by decide) (by decide) down5Chunk179 down5Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan (hit5) (downCost.drop 9) 1 40137335 11502933 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan (hit5) (downCost.drop 8) 2 48647915 2992353 = false := by
  change scan (hit5) (8510580 :: downCost.drop 9) 2 48647915 2992353 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 9) 2 48647915 2992353
    (by decide) (by decide) down5Chunk181 down5Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan (hit5) (downCost.drop 8) 1 40373271 11266997 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan (hit5) (downCost.drop 7) 2 48647915 2992353 = false := by
  change scan (hit5) (8274644 :: downCost.drop 8) 2 48647915 2992353 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 8) 2 48647915 2992353
    (by decide) (by decide) down5Chunk183 down5Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan (hit5) (downCost.drop 7) 1 40867648 10772620 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan (hit5) (downCost.drop 6) 2 48647915 2992353 = false := by
  change scan (hit5) (7780267 :: downCost.drop 7) 2 48647915 2992353 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 7) 2 48647915 2992353
    (by decide) (by decide) down5Chunk185 down5Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk188 : scan (hit5) (downCost.drop 6) 1 41126401 10513867 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk189 : scan (hit5) (downCost.drop 5) 2 48647915 2992353 = false := by
  change scan (hit5) (7521514 :: downCost.drop 6) 2 48647915 2992353 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 6) 2 48647915 2992353
    (by decide) (by decide) down5Chunk187 down5Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk190 : scan (hit5) (downCost.drop 5) 1 42850902 8789366 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk191 : scan (hit5) (downCost.drop 4) 2 48647915 2992353 = false := by
  change scan (hit5) (5797013 :: downCost.drop 5) 2 48647915 2992353 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 5) 2 48647915 2992353
    (by decide) (by decide) down5Chunk189 down5Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk192 : scan (hit5) (downCost.drop 4) 1 44896127 6744141 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk193 : scan (hit5) (downCost.drop 3) 2 48647915 2992353 = false := by
  change scan (hit5) (3751788 :: downCost.drop 4) 2 48647915 2992353 = false
  exact scan_reassemble (hit5) 3751788 (downCost.drop 4) 2 48647915 2992353
    (by decide) (by decide) down5Chunk191 down5Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk194 : scan (hit5) (downCost.drop 2) 3 51640268 0 = false := by
  change scan (hit5) (2992353 :: downCost.drop 3) 3 51640268 0 = false
  exact scan_reassemble (hit5) 2992353 (downCost.drop 3) 3 51640268 0
    (by decide) (by decide) down5Chunk170 down5Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk195 : scan (hit5) (downCost.drop 14) 2 49043001 2597267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk196 : scan (hit5) (downCost.drop 14) 1 37928456 13711812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk197 : scan (hit5) (downCost.drop 13) 2 49043001 2597267 = false := by
  change scan (hit5) (11114545 :: downCost.drop 14) 2 49043001 2597267 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 14) 2 49043001 2597267
    (by decide) (by decide) down5Chunk195 down5Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk198 : scan (hit5) (downCost.drop 13) 1 38227975 13412293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk199 : scan (hit5) (downCost.drop 12) 2 49043001 2597267 = false := by
  change scan (hit5) (10815026 :: downCost.drop 13) 2 49043001 2597267 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 13) 2 49043001 2597267
    (by decide) (by decide) down5Chunk197 down5Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk200 : scan (hit5) (downCost.drop 12) 1 38719428 12920840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk201 : scan (hit5) (downCost.drop 11) 2 49043001 2597267 = false := by
  change scan (hit5) (10323573 :: downCost.drop 12) 2 49043001 2597267 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 12) 2 49043001 2597267
    (by decide) (by decide) down5Chunk199 down5Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk202 : scan (hit5) (downCost.drop 11) 1 39264764 12375504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk203 : scan (hit5) (downCost.drop 10) 2 49043001 2597267 = false := by
  change scan (hit5) (9778237 :: downCost.drop 11) 2 49043001 2597267 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 11) 2 49043001 2597267
    (by decide) (by decide) down5Chunk201 down5Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk204 : scan (hit5) (downCost.drop 10) 1 39459170 12181098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk205 : scan (hit5) (downCost.drop 9) 2 49043001 2597267 = false := by
  change scan (hit5) (9583831 :: downCost.drop 10) 2 49043001 2597267 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 10) 2 49043001 2597267
    (by decide) (by decide) down5Chunk203 down5Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk206 : scan (hit5) (downCost.drop 9) 1 40532421 11107847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk207 : scan (hit5) (downCost.drop 8) 2 49043001 2597267 = false := by
  change scan (hit5) (8510580 :: downCost.drop 9) 2 49043001 2597267 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 9) 2 49043001 2597267
    (by decide) (by decide) down5Chunk205 down5Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk208 : scan (hit5) (downCost.drop 8) 1 40768357 10871911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk209 : scan (hit5) (downCost.drop 7) 2 49043001 2597267 = false := by
  change scan (hit5) (8274644 :: downCost.drop 8) 2 49043001 2597267 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 8) 2 49043001 2597267
    (by decide) (by decide) down5Chunk207 down5Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk210 : scan (hit5) (downCost.drop 7) 1 41262734 10377534 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk211 : scan (hit5) (downCost.drop 6) 2 49043001 2597267 = false := by
  change scan (hit5) (7780267 :: downCost.drop 7) 2 49043001 2597267 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 7) 2 49043001 2597267
    (by decide) (by decide) down5Chunk209 down5Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk212 : scan (hit5) (downCost.drop 6) 1 41521487 10118781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk213 : scan (hit5) (downCost.drop 5) 2 49043001 2597267 = false := by
  change scan (hit5) (7521514 :: downCost.drop 6) 2 49043001 2597267 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 6) 2 49043001 2597267
    (by decide) (by decide) down5Chunk211 down5Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk214 : scan (hit5) (downCost.drop 5) 1 43245988 8394280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk215 : scan (hit5) (downCost.drop 4) 2 49043001 2597267 = false := by
  change scan (hit5) (5797013 :: downCost.drop 5) 2 49043001 2597267 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 5) 2 49043001 2597267
    (by decide) (by decide) down5Chunk213 down5Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk216 : scan (hit5) (downCost.drop 4) 1 45291213 6349055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk217 : scan (hit5) (downCost.drop 3) 2 49043001 2597267 = false := by
  change scan (hit5) (3751788 :: downCost.drop 4) 2 49043001 2597267 = false
  exact scan_reassemble (hit5) 3751788 (downCost.drop 4) 2 49043001 2597267
    (by decide) (by decide) down5Chunk215 down5Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk218 : scan (hit5) (downCost.drop 3) 1 46050648 5589620 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk219 : scan (hit5) (downCost.drop 2) 2 49043001 2597267 = false := by
  change scan (hit5) (2992353 :: downCost.drop 3) 2 49043001 2597267 = false
  exact scan_reassemble (hit5) 2992353 (downCost.drop 3) 2 49043001 2597267
    (by decide) (by decide) down5Chunk217 down5Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk220 : scan (hit5) (downCost.drop 1) 3 51640268 0 = false := by
  change scan (hit5) (2597267 :: downCost.drop 2) 3 51640268 0 = false
  exact scan_reassemble (hit5) 2597267 (downCost.drop 2) 3 51640268 0
    (by decide) (by decide) down5Chunk194 down5Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk221 : scan (hit5) (downCost.drop 14) 2 49864822 1775446 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk222 : scan (hit5) (downCost.drop 14) 1 38750277 12889991 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk223 : scan (hit5) (downCost.drop 13) 2 49864822 1775446 = false := by
  change scan (hit5) (11114545 :: downCost.drop 14) 2 49864822 1775446 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 14) 2 49864822 1775446
    (by decide) (by decide) down5Chunk221 down5Chunk222

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk224 : scan (hit5) (downCost.drop 13) 1 39049796 12590472 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk225 : scan (hit5) (downCost.drop 12) 2 49864822 1775446 = false := by
  change scan (hit5) (10815026 :: downCost.drop 13) 2 49864822 1775446 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 13) 2 49864822 1775446
    (by decide) (by decide) down5Chunk223 down5Chunk224

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk226 : scan (hit5) (downCost.drop 12) 1 39541249 12099019 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk227 : scan (hit5) (downCost.drop 11) 2 49864822 1775446 = false := by
  change scan (hit5) (10323573 :: downCost.drop 12) 2 49864822 1775446 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 12) 2 49864822 1775446
    (by decide) (by decide) down5Chunk225 down5Chunk226

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk228 : scan (hit5) (downCost.drop 11) 1 40086585 11553683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk229 : scan (hit5) (downCost.drop 10) 2 49864822 1775446 = false := by
  change scan (hit5) (9778237 :: downCost.drop 11) 2 49864822 1775446 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 11) 2 49864822 1775446
    (by decide) (by decide) down5Chunk227 down5Chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk230 : scan (hit5) (downCost.drop 10) 1 40280991 11359277 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk231 : scan (hit5) (downCost.drop 9) 2 49864822 1775446 = false := by
  change scan (hit5) (9583831 :: downCost.drop 10) 2 49864822 1775446 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 10) 2 49864822 1775446
    (by decide) (by decide) down5Chunk229 down5Chunk230

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk232 : scan (hit5) (downCost.drop 9) 1 41354242 10286026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk233 : scan (hit5) (downCost.drop 8) 2 49864822 1775446 = false := by
  change scan (hit5) (8510580 :: downCost.drop 9) 2 49864822 1775446 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 9) 2 49864822 1775446
    (by decide) (by decide) down5Chunk231 down5Chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk234 : scan (hit5) (downCost.drop 8) 1 41590178 10050090 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk235 : scan (hit5) (downCost.drop 7) 2 49864822 1775446 = false := by
  change scan (hit5) (8274644 :: downCost.drop 8) 2 49864822 1775446 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 8) 2 49864822 1775446
    (by decide) (by decide) down5Chunk233 down5Chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk236 : scan (hit5) (downCost.drop 7) 1 42084555 9555713 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk237 : scan (hit5) (downCost.drop 6) 2 49864822 1775446 = false := by
  change scan (hit5) (7780267 :: downCost.drop 7) 2 49864822 1775446 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 7) 2 49864822 1775446
    (by decide) (by decide) down5Chunk235 down5Chunk236

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk238 : scan (hit5) (downCost.drop 6) 1 42343308 9296960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk239 : scan (hit5) (downCost.drop 5) 2 49864822 1775446 = false := by
  change scan (hit5) (7521514 :: downCost.drop 6) 2 49864822 1775446 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 6) 2 49864822 1775446
    (by decide) (by decide) down5Chunk237 down5Chunk238

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk240 : scan (hit5) (downCost.drop 5) 1 44067809 7572459 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk241 : scan (hit5) (downCost.drop 4) 2 49864822 1775446 = false := by
  change scan (hit5) (5797013 :: downCost.drop 5) 2 49864822 1775446 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 5) 2 49864822 1775446
    (by decide) (by decide) down5Chunk239 down5Chunk240

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk242 : scan (hit5) (downCost.drop 4) 1 46113034 5527234 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk243 : scan (hit5) (downCost.drop 3) 2 49864822 1775446 = false := by
  change scan (hit5) (3751788 :: downCost.drop 4) 2 49864822 1775446 = false
  exact scan_reassemble (hit5) 3751788 (downCost.drop 4) 2 49864822 1775446
    (by decide) (by decide) down5Chunk241 down5Chunk242

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk244 : scan (hit5) (downCost.drop 3) 1 46872469 4767799 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk245 : scan (hit5) (downCost.drop 2) 2 49864822 1775446 = false := by
  change scan (hit5) (2992353 :: downCost.drop 3) 2 49864822 1775446 = false
  exact scan_reassemble (hit5) 2992353 (downCost.drop 3) 2 49864822 1775446
    (by decide) (by decide) down5Chunk243 down5Chunk244

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk246 : scan (hit5) (downCost.drop 2) 1 47267555 4372713 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk247 : scan (hit5) (downCost.drop 1) 2 49864822 1775446 = false := by
  change scan (hit5) (2597267 :: downCost.drop 2) 2 49864822 1775446 = false
  exact scan_reassemble (hit5) 2597267 (downCost.drop 2) 2 49864822 1775446
    (by decide) (by decide) down5Chunk245 down5Chunk246

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 51640268 0 = false := by
  change scan (hit5) (1775446 :: downCost.drop 1) 3 51640268 0 = false
  exact scan_reassemble (hit5) 1775446 (downCost.drop 1) 3 51640268 0
    (by decide) (by decide) down5Chunk220 down5Chunk247

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 140582102 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 140582102 80301222 3 5 7365066 28660954 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([1775446,2597267,2992353] : List ℕ).toFinset downCost.toFinset 3 2992353 7365066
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := SparseExchangePoints.answer
