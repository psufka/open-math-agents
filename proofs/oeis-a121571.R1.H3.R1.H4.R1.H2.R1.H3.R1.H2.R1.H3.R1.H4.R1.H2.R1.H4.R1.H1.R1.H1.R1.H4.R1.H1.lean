import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def hit5 (q : ℕ) : Bool := (if q < 23796249 then (if q < 20018760 then (if q < 18402927 then (if q < 17686042 then (if q < 17355513 then (if q < 17202437 then (if q < 17129525 then (if q < 17109487 then (if q < 17106321 then (q == 17089572) else (q == 17106321)) else (if q < 17112099 then (q == 17109487) else (q == 17112099))) else (if q < 17180998 then (if q < 17163105 then (q == 17129525) else (q == 17163105)) else (if q < 17184542 then (q == 17180998) else (if q < 17201215 then (q == 17184542) else (q == 17201215))))) else (if q < 17263785 then (if q < 17217964 then (if q < 17203525 then (q == 17202437) else (q == 17203525)) else (if q < 17241258 then (q == 17217964) else (if q < 17253881 then (q == 17241258) else (q == 17253881)))) else (if q < 17337374 then (if q < 17270630 then (q == 17263785) else (q == 17270630)) else (if q < 17352901 then (q == 17337374) else (if q < 17354123 then (q == 17352901) else (q == 17354123)))))) else (if q < 17516217 then (if q < 17408177 then (if q < 17372262 then (if q < 17357986 then (q == 17355513) else (q == 17357986)) else (if q < 17392233 then (q == 17372262) else (if q < 17405567 then (q == 17392233) else (q == 17405567)))) else (if q < 17442628 then (if q < 17420101 then (q == 17408177) else (q == 17420101)) else (if q < 17445851 then (q == 17442628) else (if q < 17480302 then (q == 17445851) else (q == 17480302))))) else (if q < 17554361 then (if q < 17530493 then (if q < 17527881 then (q == 17516217) else (q == 17527881)) else (if q < 17532966 then (q == 17530493) else (if q < 17546531 then (q == 17532966) else (q == 17546531)))) else (if q < 17631988 then (if q < 17615239 then (q == 17554361) else (q == 17615239)) else (if q < 17667903 then (q == 17631988) else (if q < 17682179 then (q == 17667903) else (q == 17682179))))))) else (if q < 18010232 then (if q < 17837107 then (if q < 17772903 then (if q < 17746423 then (if q < 17725374 then (q == 17686042) else (q == 17725374)) else (if q < 17758954 then (q == 17746423) else (q == 17758954))) else (if q < 17776380 then (if q < 17774992 then (q == 17772903) else (q == 17774992)) else (if q < 17789652 then (q == 17776380) else (if q < 17819214 then (q == 17789652) else (q == 17819214))))) else (if q < 17877060 then (if q < 17853856 then (if q < 17840651 then (q == 17837107) else (q == 17840651)) else (if q < 17859634 then (q == 17853856) else (if q < 17861022 then (q == 17859634) else (q == 17861022)))) else (if q < 17914734 then (if q < 17910640 then (q == 17877060) else (q == 17910640)) else (if q < 17949972 then (q == 17914734) else (if q < 17968111 then (q == 17949972) else (q == 17968111)))))) else (if q < 18193386 then (if q < 18103048 then (if q < 18072398 then (if q < 18028371 then (q == 18010232) else (q == 18028371)) else (if q < 18076952 then (q == 18072398) else (if q < 18101960 then (q == 18076952) else (q == 18101960)))) else (if q < 18118709 then (if q < 18103432 then (q == 18103048) else (q == 18103432)) else (if q < 18119797 then (q == 18118709) else (if q < 18184041 then (q == 18119797) else (q == 18184041))))) else (if q < 18288097 then (if q < 18244301 then (if q < 18227837 then (q == 18193386) else (q == 18227837)) else (if q < 18253646 then (q == 18244301) else (if q < 18278028 then (q == 18253646) else (q == 18278028)))) else (if q < 18385501 then (if q < 18338288 then (q == 18288097) else (q == 18338288)) else (if q < 18386178 then (q == 18385501) else (if q < 18402532 then (q == 18386178) else (q == 18402532)))))))) else (if q < 19254174 then (if q < 18827099 then (if q < 18570843 then (if q < 18493958 then (if q < 18432489 then (if q < 18419281 then (q == 18402927) else (q == 18419281)) else (if q < 18445761 then (q == 18432489) else (q == 18445761))) else (if q < 18537187 then (if q < 18520438 then (q == 18493958) else (q == 18520438)) else (if q < 18554218 then (q == 18537187) else (if q < 18566749 then (q == 18554218) else (q == 18566749))))) else (if q < 18733061 then (if q < 18662695 then (if q < 18628915 then (q == 18570843) else (q == 18628915)) else (if q < 18689175 then (q == 18662695) else (if q < 18728507 then (q == 18689175) else (q == 18728507)))) else (if q < 18785291 then (if q < 18775906 then (q == 18733061) else (q == 18775906)) else (if q < 18802040 then (q == 18785291) else (if q < 18819933 then (q == 18802040) else (q == 18819933)))))) else (if q < 18994448 then (if q < 18866244 then (if q < 18849495 then (if q < 18840150 then (q == 18827099) else (q == 18840150)) else (if q < 18853484 then (q == 18849495) else (if q < 18864155 then (q == 18853484) else (q == 18864155)))) else (if q < 18887359 then (if q < 18880193 then (q == 18866244) else (q == 18880193)) else (if q < 18975798 then (q == 18887359) else (if q < 18991836 then (q == 18975798) else (q == 18991836))))) else (if q < 19130096 then (if q < 19059036 then (if q < 19028464 then (q == 18994448) else (q == 19028464)) else (if q < 19084786 then (q == 19059036) else (if q < 19115820 then (q == 19084786) else (q == 19115820)))) else (if q < 19166816 then (if q < 19150067 then (q == 19130096) else (q == 19150067)) else (if q < 19169428 then (q == 19166816) else (if q < 19193296 then (q == 19169428) else (q == 19193296))))))) else (if q < 19549575 then (if q < 19398566 then (if q < 19318804 then (if q < 19285024 then (if q < 19258544 then (q == 19254174) else (q == 19258544)) else (if q < 19301773 then (q == 19285024) else (if q < 19304365 then (q == 19301773) else (q == 19304365)))) else (if q < 19324977 then (if q < 19321114 then (q == 19318804) else (q == 19321114)) else (if q < 19362651 then (q == 19324977) else (if q < 19397889 then (q == 19362651) else (q == 19397889))))) else (if q < 19458149 then (if q < 19412842 then (if q < 19410230 then (q == 19398566) else (q == 19410230)) else (if q < 19415315 then (q == 19412842) else (if q < 19436710 then (q == 19415315) else (q == 19436710)))) else (if q < 19483208 then (if q < 19476042 then (q == 19458149) else (q == 19476042)) else (if q < 19499957 then (q == 19483208) else (if q < 19532826 then (q == 19499957) else (q == 19532826)))))) else (if q < 19786205 then (if q < 19701563 then (if q < 19634894 then (if q < 19611690 then (q == 19549575) else (q == 19611690)) else (if q < 19641303 then (q == 19634894) else (if q < 19672568 then (q == 19641303) else (q == 19672568)))) else (if q < 19740895 then (if q < 19725945 then (q == 19701563) else (q == 19725945)) else (if q < 19741983 then (q == 19740895) else (if q < 19743371 then (q == 19741983) else (q == 19743371))))) else (if q < 19892581 then (if q < 19832321 then (if q < 19830232 then (q == 19786205) else (q == 19830232)) else (if q < 19876543 then (q == 19832321) else (if q < 19877631 then (q == 19876543) else (q == 19877631)))) else (if q < 19941875 then (if q < 19916963 then (q == 19892581) else (q == 19916963)) else (if q < 19977223 then (q == 19941875) else (if q < 20002135 then (q == 19977223) else (q == 20002135))))))))) else (if q < 21793343 then (if q < 20842620 then (if q < 20399480 then (if q < 20205684 then (if q < 20085700 then (if q < 20068951 then (if q < 20066339 then (q == 20018760) else (q == 20066339)) else (if q < 20071424 then (q == 20068951) else (q == 20071424))) else (if q < 20160377 then (if q < 20110186 then (q == 20085700) else (q == 20110186)) else (if q < 20160761 then (q == 20160377) else (if q < 20170446 then (q == 20160761) else (q == 20170446))))) else (if q < 20301630 then (if q < 20267850 then (if q < 20220637 then (q == 20205684) else (q == 20220637)) else (if q < 20284881 then (q == 20267850) else (if q < 20297412 then (q == 20284881) else (q == 20297412)))) else (if q < 20328110 then (if q < 20314161 then (q == 20301630) else (q == 20314161)) else (if q < 20328677 then (q == 20328110) else (if q < 20345426 then (q == 20328677) else (q == 20345426)))))) else (if q < 20624078 then (if q < 20533740 then (if q < 20486341 then (if q < 20449098 then (q == 20399480) else (q == 20449098)) else (if q < 20488430 then (q == 20486341) else (if q < 20503090 then (q == 20488430) else (q == 20503090)))) else (if q < 20597984 then (if q < 20577767 then (q == 20533740) else (q == 20577767)) else (if q < 20614733 then (q == 20597984) else (if q < 20615410 then (q == 20614733) else (q == 20615410))))) else (if q < 20766295 then (if q < 20746504 then (if q < 20638027 then (q == 20624078) else (q == 20638027)) else (if q < 20749670 then (q == 20746504) else (if q < 20752282 then (q == 20749670) else (q == 20752282)))) else (if q < 20816486 then (if q < 20769031 then (q == 20766295) else (q == 20769031)) else (if q < 20816870 then (q == 20816486) else (if q < 20833235 then (q == 20816870) else (q == 20833235))))))) else (if q < 21364880 then (if q < 21075645 then (if q < 20957739 then (if q < 20897479 then (if q < 20858147 then (q == 20842620) else (q == 20858147)) else (if q < 20910813 then (q == 20897479) else (if q < 20923959 then (q == 20910813) else (q == 20923959)))) else (if q < 21049165 then (if q < 21032416 then (q == 20957739) else (q == 21032416)) else (if q < 21051777 then (q == 21049165) else (if q < 21059607 then (q == 21051777) else (q == 21059607))))) else (if q < 21250625 then (if q < 21120485 then (if q < 21082811 then (q == 21075645) else (q == 21082811)) else (if q < 21173149 then (q == 21120485) else (if q < 21233876 then (q == 21173149) else (q == 21233876)))) else (if q < 21311503 then (if q < 21280238 then (q == 21250625) else (q == 21280238)) else (if q < 21340498 then (q == 21311503) else (if q < 21342353 then (q == 21340498) else (q == 21342353)))))) else (if q < 21516566 then (if q < 21494039 then (if q < 21382306 then (if q < 21365557 then (q == 21364880) else (q == 21365557)) else (if q < 21402613 then (q == 21382306) else (if q < 21425140 then (q == 21402613) else (q == 21425140)))) else (if q < 21499817 then (if q < 21498729 then (q == 21494039) else (q == 21498729)) else (if q < 21514256 then (q == 21499817) else (if q < 21515478 then (q == 21514256) else (q == 21515478))))) else (if q < 21668554 then (if q < 21590155 then (if q < 21566922 then (q == 21516566) else (q == 21566922)) else (if q < 21608294 then (q == 21590155) else (if q < 21650415 then (q == 21608294) else (q == 21650415)))) else (if q < 21707886 then (if q < 21705274 then (q == 21668554) else (q == 21705274)) else (if q < 21758892 then (q == 21707886) else (if q < 21776594 then (q == 21758892) else (q == 21776594)))))))) else (if q < 22698542 then (if q < 22211026 then (if q < 22025684 then (if q < 21859572 then (if q < 21829258 then (if q < 21799312 then (q == 21793343) else (q == 21799312)) else (if q < 21843534 then (q == 21829258) else (q == 21843534))) else (if q < 21928280 then (if q < 21868020 then (q == 21859572) else (q == 21868020)) else (if q < 21936347 then (q == 21928280) else (if q < 21967612 then (q == 21936347) else (q == 21967612))))) else (if q < 22085944 then (if q < 22059464 then (if q < 22038415 then (q == 22025684) else (q == 22038415)) else (if q < 22071995 then (q == 22059464) else (if q < 22076089 then (q == 22071995) else (q == 22076089)))) else (if q < 22150148 then (if q < 22088033 then (q == 22085944) else (q == 22088033)) else (if q < 22172675 then (q == 22150148) else (if q < 22210349 then (q == 22172675) else (q == 22210349)))))) else (if q < 22416089 then (if q < 22281152 then (if q < 22246264 then (if q < 22227775 then (q == 22211026) else (q == 22227775)) else (if q < 22263013 then (q == 22246264) else (if q < 22264403 then (q == 22263013) else (q == 22264403)))) else (if q < 22368690 then (if q < 22354741 then (q == 22281152) else (q == 22354741)) else (if q < 22385439 then (q == 22368690) else (if q < 22415001 then (q == 22385439) else (q == 22415001))))) else (if q < 22524129 then (if q < 22480333 then (if q < 22455421 then (q == 22416089) else (q == 22455421)) else (if q < 22497082 then (q == 22480333) else (if q < 22506427 then (q == 22497082) else (q == 22506427)))) else (if q < 22591069 then (if q < 22540878 then (q == 22524129) else (q == 22540878)) else (if q < 22655313 then (q == 22591069) else (if q < 22681793 then (q == 22655313) else (q == 22681793))))))) else (if q < 23307489 then (if q < 22981288 then (if q < 22809611 then (if q < 22715573 then (if q < 22699219 then (q == 22698542) else (q == 22699219)) else (if q < 22759420 then (q == 22715573) else (if q < 22806999 then (q == 22759420) else (q == 22806999)))) else (if q < 22833479 then (if q < 22823624 then (q == 22809611) else (q == 22823624)) else (if q < 22883884 then (q == 22833479) else (if q < 22941956 then (q == 22883884) else (q == 22941956))))) else (if q < 23132974 then (if q < 23041548 then (if q < 23038072 then (q == 22981288) else (q == 23038072)) else (if q < 23098332 then (q == 23041548) else (if q < 23116225 then (q == 23098332) else (q == 23116225)))) else (if q < 23153191 then (if q < 23140140 then (q == 23132974) else (q == 23140140)) else (if q < 23162536 then (q == 23153191) else (if q < 23247229 then (q == 23162536) else (q == 23247229)))))) else (if q < 23571585 then (if q < 23465720 then (if q < 23397827 then (if q < 23381078 then (q == 23307489) else (q == 23381078)) else (if q < 23415529 then (q == 23397827) else (if q < 23463108 then (q == 23415529) else (q == 23463108)))) else (if q < 23506955 then (if q < 23482469 then (q == 23465720) else (q == 23482469)) else (if q < 23557146 then (q == 23506955) else (if q < 23567215 then (q == 23557146) else (q == 23567215))))) else (if q < 23694181 then (if q < 23617406 then (if q < 23598065 then (q == 23571585) else (q == 23598065)) else (if q < 23658943 then (q == 23617406) else (if q < 23675692 then (q == 23658943) else (q == 23675692)))) else (if q < 23711607 then (if q < 23710930 then (q == 23694181) else (q == 23710930)) else (if q < 23725883 then (q == 23711607) else (if q < 23789083 then (q == 23725883) else (q == 23789083)))))))))) else (if q < 29785899 then (if q < 26249388 then (if q < 25005063 then (if q < 24271541 then (if q < 24053936 then (if q < 23903338 then (if q < 23845867 then (if q < 23833923 then (q == 23796249) else (q == 23833923)) else (if q < 23849961 then (q == 23845867) else (q == 23849961))) else (if q < 23985609 then (if q < 23954344 then (q == 23903338) else (q == 23954344)) else (if q < 23993676 then (q == 23985609) else (if q < 24038986 then (q == 23993676) else (q == 24038986))))) else (if q < 24145362 then (if q < 24092698 then (if q < 24055024 then (q == 24053936) else (q == 24055024)) else (if q < 24128613 then (q == 24092698) else (if q < 24143273 then (q == 24128613) else (q == 24143273)))) else (if q < 24213255 then (if q < 24163064 then (q == 24145362) else (q == 24163064)) else (if q < 24230004 then (q == 24213255) else (if q < 24254916 then (q == 24230004) else (q == 24254916)))))) else (if q < 24581458 then (if q < 24423227 then (if q < 24331801 then (if q < 24321732 then (q == 24271541) else (q == 24321732)) else (if q < 24381992 then (q == 24331801) else (if q < 24406478 then (q == 24381992) else (q == 24406478)))) else (if q < 24537662 then (if q < 24473418 then (q == 24423227) else (q == 24473418)) else (if q < 24564142 then (q == 24537662) else (if q < 24580891 then (q == 24564142) else (q == 24580891))))) else (if q < 24748807 then (if q < 24610453 then (if q < 24597922 then (q == 24581458) else (q == 24597922)) else (if q < 24641718 then (q == 24610453) else (if q < 24739122 then (q == 24641718) else (q == 24739122)))) else (if q < 24801471 then (if q < 24799382 then (q == 24748807) else (q == 24799382)) else (if q < 24890808 then (q == 24801471) else (if q < 24911025 then (q == 24890808) else (q == 24911025))))))) else (if q < 25655394 then (if q < 25345457 then (if q < 25155661 then (if q < 25079336 then (if q < 25065323 then (q == 25005063) else (q == 25065323)) else (if q < 25129527 then (q == 25079336) else (q == 25129527))) else (if q < 25210520 then (if q < 25193771 then (q == 25155661) else (q == 25193771)) else (if q < 25237000 then (q == 25210520) else (if q < 25297878 then (q == 25237000) else (q == 25297878))))) else (if q < 25546917 then (if q < 25364818 then (if q < 25348069 then (q == 25345457) else (q == 25348069)) else (if q < 25433526 then (q == 25364818) else (if q < 25472858 then (q == 25433526) else (q == 25472858)))) else (if q < 25593279 then (if q < 25576530 then (q == 25546917) else (q == 25576530)) else (if q < 25607795 then (q == 25593279) else (if q < 25624544 then (q == 25607795) else (q == 25624544)))))) else (if q < 25921335 then (if q < 25751510 then (if q < 25677921 then (if q < 25661172 then (q == 25655394) else (q == 25661172)) else (if q < 25678598 then (q == 25677921) else (if q < 25716272 then (q == 25678598) else (q == 25716272)))) else (if q < 25812858 then (if q < 25811770 then (q == 25751510) else (q == 25811770)) else (if q < 25850532 then (q == 25812858) else (if q < 25903196 then (q == 25850532) else (q == 25903196))))) else (if q < 26089635 then (if q < 26020927 then (if q < 25960667 then (q == 25921335) else (q == 25960667)) else (if q < 26029375 then (q == 26020927) else (if q < 26045413 then (q == 26029375) else (q == 26045413)))) else (if q < 26112353 then (if q < 26095604 then (q == 26089635) else (q == 26095604)) else (if q < 26181061 then (q == 26112353) else (if q < 26220393 then (q == 26181061) else (q == 26220393)))))))) else (if q < 27803247 then (if q < 26994834 then (if q < 26559305 then (if q < 26389130 then (if q < 26338725 then (if q < 26280653 then (q == 26249388) else (q == 26280653)) else (if q < 26372381 then (q == 26338725) else (q == 26372381))) else (if q < 26506641 then (if q < 26463807 then (q == 26389130) else (q == 26463807)) else (if q < 26523390 then (q == 26506641) else (if q < 26524067 then (q == 26523390) else (q == 26524067))))) else (if q < 26768462 then (if q < 26621471 then (if q < 26577444 then (q == 26559305) else (q == 26577444)) else (if q < 26667782 then (q == 26621471) else (if q < 26681731 then (q == 26667782) else (q == 26681731)))) else (if q < 26806136 then (if q < 26793374 then (q == 26768462) else (q == 26793374)) else (if q < 26837170 then (q == 26806136) else (if q < 26968354 then (q == 26837170) else (q == 26968354)))))) else (if q < 27429266 then (if q < 27136665 then (if q < 27072461 then (if q < 27055712 then (q == 26994834) else (q == 27055712)) else (if q < 27119916 then (q == 27072461) else (if q < 27122652 then (q == 27119916) else (q == 27122652)))) else (if q < 27294329 then (if q < 27277580 then (q == 27136665) else (q == 27277580)) else (if q < 27351113 then (q == 27294329) else (if q < 27355207 then (q == 27351113) else (q == 27355207))))) else (if q < 27668310 then (if q < 27543521 then (if q < 27489467 then (q == 27429266) else (q == 27489467)) else (if q < 27560270 then (q == 27543521) else (if q < 27633859 then (q == 27560270) else (q == 27633859)))) else (if q < 27718501 then (if q < 27694119 then (q == 27668310) else (q == 27694119)) else (if q < 27728570 then (q == 27718501) else (if q < 27778761 then (q == 27728570) else (q == 27778761))))))) else (if q < 28563970 then (if q < 28163002 then (if q < 28007222 then (if q < 27870187 then (if q < 27819996 then (q == 27803247) else (q == 27819996)) else (if q < 27911724 then (q == 27870187) else (if q < 27971984 then (q == 27911724) else (q == 27971984)))) else (if q < 28102742 then (if q < 28011316 then (q == 28007222) else (q == 28011316)) else (if q < 28145576 then (q == 28102742) else (if q < 28146964 then (q == 28145576) else (q == 28146964))))) else (if q < 28388990 then (if q < 28254053 then (if q < 28216379 then (q == 28163002) else (q == 28216379)) else (if q < 28289968 then (q == 28254053) else (if q < 28306717 then (q == 28289968) else (q == 28306717)))) else (if q < 28441654 then (if q < 28405739 then (q == 28388990) else (q == 28405739)) else (if q < 28476105 then (q == 28441654) else (if q < 28526296 then (q == 28476105) else (q == 28526296)))))) else (if q < 29052163 then (if q < 28758851 then (if q < 28584582 then (if q < 28567833 then (q == 28563970) else (q == 28567833)) else (if q < 28634773 then (q == 28584582) else (if q < 28719519 then (q == 28634773) else (q == 28719519)))) else (if q < 28877183 then (if q < 28850703 then (q == 28758851) else (q == 28850703)) else (if q < 28894499 then (q == 28877183) else (if q < 29001588 then (q == 28894499) else (q == 29001588))))) else (if q < 29550659 then (if q < 29113041 then (if q < 29061848 then (q == 29052163) else (q == 29061848)) else (if q < 29318104 then (q == 29113041) else (if q < 29506812 then (q == 29318104) else (q == 29506812)))) else (if q < 29610919 then (if q < 29600850 then (q == 29550659) else (q == 29600850)) else (if q < 29661110 then (q == 29610919) else (if q < 29769150 then (q == 29661110) else (q == 29769150))))))))) else (if q < 34570000 then (if q < 31946900 then (if q < 30533434 then (if q < 30163573 then (if q < 29974213 then (if q < 29889571 then (if q < 29860576 then (q == 29785899) else (q == 29860576)) else (if q < 29920836 then (q == 29889571) else (q == 29920836))) else (if q < 30027925 then (if q < 30011887 then (q == 29974213) else (q == 30011887)) else (if q < 30029313 then (q == 30027925) else (if q < 30064551 then (q == 30029313) else (q == 30064551))))) else (if q < 30342416 then (if q < 30206768 then (if q < 30202905 then (q == 30163573) else (q == 30202905)) else (if q < 30256959 then (q == 30206768) else (if q < 30273708 then (q == 30256959) else (q == 30273708)))) else (if q < 30408645 then (if q < 30358454 then (q == 30342416) else (q == 30358454)) else (if q < 30446319 then (q == 30408645) else (if q < 30516685 then (q == 30446319) else (q == 30516685)))))) else (if q < 31368753 then (if q < 30819682 then (if q < 30685422 then (if q < 30625162 then (q == 30533434) else (q == 30625162)) else (if q < 30759422 then (q == 30685422) else (if q < 30776848 then (q == 30759422) else (q == 30776848)))) else (if q < 31102428 then (if q < 30934512 then (q == 30819682) else (q == 30934512)) else (if q < 31119177 then (q == 31102428) else (if q < 31308493 then (q == 31119177) else (q == 31308493))))) else (if q < 31668248 then (if q < 31590621 then (if q < 31432957 then (q == 31368753) else (q == 31432957)) else (if q < 31650822 then (q == 31590621) else (if q < 31651499 then (q == 31650822) else (q == 31651499)))) else (if q < 31802508 then (if q < 31785759 then (q == 31668248) else (q == 31785759)) else (if q < 31856562 then (q == 31802508) else (if q < 31894236 then (q == 31856562) else (q == 31894236))))))) else (if q < 32880874 then (if q < 32399034 then (if q < 32116288 then (if q < 31981351 then (if q < 31964602 then (q == 31946900) else (q == 31964602)) else (if q < 32031542 then (q == 31981351) else (if q < 32085254 then (q == 32031542) else (q == 32085254)))) else (if q < 32264097 then (if q < 32224765 then (q == 32116288) else (q == 32224765)) else (if q < 32324357 then (q == 32264097) else (if q < 32398357 then (q == 32324357) else (q == 32398357))))) else (if q < 32603009 then (if q < 32458617 then (if q < 32415783 then (q == 32399034) else (q == 32415783)) else (if q < 32550345 then (q == 32458617) else (if q < 32567094 then (q == 32550345) else (q == 32567094)))) else (if q < 32702031 then (if q < 32641771 then (q == 32603009) else (q == 32641771)) else (if q < 32741363 then (q == 32702031) else (if q < 32877011 then (q == 32741363) else (q == 32877011)))))) else (if q < 34021931 then (if q < 33533171 then (if q < 33297880 then (if q < 33071892 then (q == 32880874) else (q == 33071892)) else (if q < 33314629 then (q == 33297880) else (if q < 33426082 then (q == 33314629) else (q == 33426082)))) else (if q < 33846951 then (if q < 33843088 then (q == 33533171) else (q == 33843088)) else (if q < 33863700 then (q == 33846951) else (if q < 33913891 then (q == 33863700) else (q == 33913891))))) else (if q < 34324928 then (if q < 34173617 then (if q < 34082191 then (q == 34021931) else (q == 34082191)) else (if q < 34189280 then (q == 34173617) else (if q < 34280706 then (q == 34189280) else (q == 34280706)))) else (if q < 34499197 then (if q < 34340966 then (q == 34324928) else (q == 34340966)) else (if q < 34515946 then (q == 34499197) else (if q < 34519809 then (q == 34515946) else (q == 34519809)))))))) else (if q < 38442061 then (if q < 36277643 then (if q < 35415469 then (if q < 34936815 then (if q < 34759360 then (if q < 34607674 then (q == 34570000) else (q == 34607674)) else (if q < 34829726 then (q == 34759360) else (q == 34829726))) else (if q < 35072463 then (if q < 34938203 then (q == 34936815) else (q == 34938203)) else (if q < 35291005 then (q == 35072463) else (if q < 35355209 then (q == 35291005) else (q == 35355209))))) else (if q < 35964540 then (if q < 35904280 then (if q < 35621534 then (q == 35415469) else (q == 35621534)) else (if q < 35947114 then (q == 35904280) else (if q < 35963863 then (q == 35947114) else (q == 35963863)))) else (if q < 36098800 then (if q < 36038540 then (q == 35964540) else (q == 36038540)) else (if q < 36207277 then (q == 36098800) else (if q < 36246609 then (q == 36207277) else (q == 36246609)))))) else (if q < 36954812 then (if q < 36694649 then (if q < 36398295 then (if q < 36381546 then (q == 36277643) else (q == 36381546)) else (if q < 36560389 then (q == 36398295) else (if q < 36577138 then (q == 36560389) else (q == 36577138)))) else (if q < 36712075 then (if q < 36711398 then (q == 36694649) else (q == 36711398)) else (if q < 36803126 then (q == 36712075) else (if q < 36863386 then (q == 36803126) else (q == 36863386))))) else (if q < 37846212 then (if q < 37054404 then (if q < 36994144 then (q == 36954812) else (q == 36994144)) else (if q < 37610921 then (q == 37054404) else (if q < 37829463 then (q == 37610921) else (q == 37829463)))) else (if q < 38156129 then (if q < 38004443 then (q == 37846212) else (q == 38004443)) else (if q < 38159992 then (q == 38156129) else (if q < 38334972 then (q == 38159992) else (q == 38334972))))))) else (if q < 41007690 then (if q < 39886792 then (if q < 38812238 then (if q < 38576998 then (if q < 38502321 then (q == 38442061) else (q == 38502321)) else (if q < 38593747 then (q == 38576998) else (if q < 38751978 then (q == 38593747) else (q == 38751978)))) else (if q < 39249856 then (if q < 38920715 then (q == 38812238) else (q == 38920715)) else (if q < 39604046 then (q == 39249856) else (if q < 39668250 then (q == 39604046) else (q == 39668250))))) else (if q < 40542901 then (if q < 40217321 then (if q < 40199895 then (q == 39886792) else (q == 40199895)) else (if q < 40260155 then (q == 40217321) else (if q < 40351581 then (q == 40260155) else (q == 40351581)))) else (if q < 40634327 then (if q < 40559650 then (q == 40542901) else (q == 40559650)) else (if q < 40694587 then (q == 40634327) else (if q < 40873430 then (q == 40694587) else (q == 40873430)))))) else (if q < 43065019 then (if q < 42142504 then (if q < 41290436 then (if q < 41116167 then (q == 41007690) else (q == 41116167)) else (if q < 41307185 then (q == 41290436) else (if q < 42082244 then (q == 41307185) else (q == 42082244)))) else (if q < 42738353 then (if q < 42317484 then (q == 42142504) else (q == 42317484)) else (if q < 42755102 then (q == 42738353) else (if q < 42890039 then (q == 42755102) else (q == 42890039))))) else (if q < 44947368 then (if q < 44512936 then (if q < 44199833 then (q == 43065019) else (q == 44199833)) else (if q < 44795682 then (q == 44512936) else (if q < 44855942 then (q == 44795682) else (q == 44855942)))) else (if q < 46395285 then (if q < 45603477 then (q == 44947368) else (q == 45603477)) else (if q < 47051394 then (q == 46395285) else (if q < 49108723 then (q == 47051394) else (q == 49108723)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 143113647 17070315 hit5) (upCost.drop 0) 5 60699362 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 30) 3 49108723 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 30) 2 35136842 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 29) 3 49108723 0 = false := by
  change scan (hit5) (13971881 :: downCost.drop 30) 3 49108723 0 = false
  exact scan_reassemble (hit5) 13971881 (downCost.drop 30) 3 49108723 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 29) 2 35158761 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 28) 3 49108723 0 = false := by
  change scan (hit5) (13949962 :: downCost.drop 29) 3 49108723 0 = false
  exact scan_reassemble (hit5) 13949962 (downCost.drop 29) 3 49108723 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 28) 2 35171205 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 27) 3 49108723 0 = false := by
  change scan (hit5) (13937518 :: downCost.drop 28) 3 49108723 0 = false
  exact scan_reassemble (hit5) 13937518 (downCost.drop 28) 3 49108723 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 27) 2 35215171 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 26) 3 49108723 0 = false := by
  change scan (hit5) (13893552 :: downCost.drop 27) 3 49108723 0 = false
  exact scan_reassemble (hit5) 13893552 (downCost.drop 27) 3 49108723 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 26) 2 35250622 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 25) 3 49108723 0 = false := by
  change scan (hit5) (13858101 :: downCost.drop 26) 3 49108723 0 = false
  exact scan_reassemble (hit5) 13858101 (downCost.drop 26) 3 49108723 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 25) 2 35314305 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 24) 3 49108723 0 = false := by
  change scan (hit5) (13794418 :: downCost.drop 25) 3 49108723 0 = false
  exact scan_reassemble (hit5) 13794418 (downCost.drop 25) 3 49108723 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 24) 2 35421751 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 23) 3 49108723 0 = false := by
  change scan (hit5) (13686972 :: downCost.drop 24) 3 49108723 0 = false
  exact scan_reassemble (hit5) 13686972 (downCost.drop 24) 3 49108723 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 23) 2 35486464 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 22) 3 49108723 0 = false := by
  change scan (hit5) (13622259 :: downCost.drop 23) 3 49108723 0 = false
  exact scan_reassemble (hit5) 13622259 (downCost.drop 23) 3 49108723 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 22) 2 35521841 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 21) 3 49108723 0 = false := by
  change scan (hit5) (13586882 :: downCost.drop 22) 3 49108723 0 = false
  exact scan_reassemble (hit5) 13586882 (downCost.drop 22) 3 49108723 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 21) 2 35599044 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 20) 3 49108723 0 = false := by
  change scan (hit5) (13509679 :: downCost.drop 21) 3 49108723 0 = false
  exact scan_reassemble (hit5) 13509679 (downCost.drop 21) 3 49108723 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 20) 2 35641038 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 19) 3 49108723 0 = false := by
  change scan (hit5) (13467685 :: downCost.drop 20) 3 49108723 0 = false
  exact scan_reassemble (hit5) 13467685 (downCost.drop 20) 3 49108723 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 19) 2 35732243 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 18) 3 49108723 0 = false := by
  change scan (hit5) (13376480 :: downCost.drop 19) 3 49108723 0 = false
  exact scan_reassemble (hit5) 13376480 (downCost.drop 19) 3 49108723 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 18) 2 36136815 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 17) 3 49108723 0 = false := by
  change scan (hit5) (12971908 :: downCost.drop 18) 3 49108723 0 = false
  exact scan_reassemble (hit5) 12971908 (downCost.drop 18) 3 49108723 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 17) 2 36279962 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 16) 3 49108723 0 = false := by
  change scan (hit5) (12828761 :: downCost.drop 17) 3 49108723 0 = false
  exact scan_reassemble (hit5) 12828761 (downCost.drop 17) 3 49108723 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 16) 2 36520693 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 15) 3 49108723 0 = false := by
  change scan (hit5) (12588030 :: downCost.drop 16) 3 49108723 0 = false
  exact scan_reassemble (hit5) 12588030 (downCost.drop 16) 3 49108723 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 15) 2 36608300 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 14) 3 49108723 0 = false := by
  change scan (hit5) (12500423 :: downCost.drop 15) 3 49108723 0 = false
  exact scan_reassemble (hit5) 12500423 (downCost.drop 15) 3 49108723 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 14) 2 37106564 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 13) 3 49108723 0 = false := by
  change scan (hit5) (12002159 :: downCost.drop 14) 3 49108723 0 = false
  exact scan_reassemble (hit5) 12002159 (downCost.drop 14) 3 49108723 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 13) 2 37219069 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 12) 3 49108723 0 = false := by
  change scan (hit5) (11889654 :: downCost.drop 13) 3 49108723 0 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 13) 3 49108723 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 12) 2 37584434 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 11) 3 49108723 0 = false := by
  change scan (hit5) (11524289 :: downCost.drop 12) 3 49108723 0 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 12) 3 49108723 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 11) 2 37994178 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 10) 3 49108723 0 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 3 49108723 0 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 3 49108723 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 11) 2 38293697 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 11) 1 27179152 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 10) 2 38293697 10815026 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 38293697 10815026 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 38293697 10815026
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 9) 3 49108723 0 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 3 49108723 0 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 3 49108723 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 11) 2 38785150 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 11) 1 27670605 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 10) 2 38785150 10323573 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 38785150 10323573 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 38785150 10323573
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 10) 1 27970124 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 9) 2 38785150 10323573 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 38785150 10323573 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 38785150 10323573
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 8) 3 49108723 0 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 3 49108723 0 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 3 49108723 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 11) 2 39330486 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 11) 1 28215941 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 10) 2 39330486 9778237 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 39330486 9778237 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 39330486 9778237
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 10) 1 28515460 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 9) 2 39330486 9778237 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 39330486 9778237 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 39330486 9778237
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 9) 1 29006913 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 8) 2 39330486 9778237 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 2 39330486 9778237 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 2 39330486 9778237
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 7) 3 49108723 0 = false := by
  change scan (hit5) (9778237 :: downCost.drop 8) 3 49108723 0 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 8) 3 49108723 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 11) 2 39524892 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 11) 1 28410347 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 10) 2 39524892 9583831 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 39524892 9583831 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 39524892 9583831
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 10) 1 28709866 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 9) 2 39524892 9583831 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 39524892 9583831 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 39524892 9583831
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 9) 1 29201319 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 8) 2 39524892 9583831 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 2 39524892 9583831 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 2 39524892 9583831
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 8) 1 29746655 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 7) 2 39524892 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 8) 2 39524892 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 8) 2 39524892 9583831
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 6) 3 49108723 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 7) 3 49108723 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 7) 3 49108723 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 11) 2 40598143 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 11) 1 29483598 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 10) 2 40598143 8510580 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 40598143 8510580 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 40598143 8510580
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 10) 1 29783117 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 9) 2 40598143 8510580 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 40598143 8510580 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 40598143 8510580
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 9) 1 30274570 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 8) 2 40598143 8510580 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 2 40598143 8510580 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 2 40598143 8510580
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 8) 1 30819906 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 7) 2 40598143 8510580 = false := by
  change scan (hit5) (9778237 :: downCost.drop 8) 2 40598143 8510580 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 8) 2 40598143 8510580
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 7) 1 31014312 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 6) 2 40598143 8510580 = false := by
  change scan (hit5) (9583831 :: downCost.drop 7) 2 40598143 8510580 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 7) 2 40598143 8510580
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 5) 3 49108723 0 = false := by
  change scan (hit5) (8510580 :: downCost.drop 6) 3 49108723 0 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 6) 3 49108723 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 11) 2 40834079 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 11) 1 29719534 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 10) 2 40834079 8274644 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 40834079 8274644 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 40834079 8274644
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 10) 1 30019053 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 9) 2 40834079 8274644 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 40834079 8274644 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 40834079 8274644
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 9) 1 30510506 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 8) 2 40834079 8274644 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 2 40834079 8274644 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 2 40834079 8274644
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 8) 1 31055842 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 7) 2 40834079 8274644 = false := by
  change scan (hit5) (9778237 :: downCost.drop 8) 2 40834079 8274644 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 8) 2 40834079 8274644
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 7) 1 31250248 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 6) 2 40834079 8274644 = false := by
  change scan (hit5) (9583831 :: downCost.drop 7) 2 40834079 8274644 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 7) 2 40834079 8274644
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 6) 1 32323499 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 5) 2 40834079 8274644 = false := by
  change scan (hit5) (8510580 :: downCost.drop 6) 2 40834079 8274644 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 6) 2 40834079 8274644
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 4) 3 49108723 0 = false := by
  change scan (hit5) (8274644 :: downCost.drop 5) 3 49108723 0 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 5) 3 49108723 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 11) 2 41328456 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 11) 1 30213911 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 10) 2 41328456 7780267 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 41328456 7780267 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 41328456 7780267
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 10) 1 30513430 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 9) 2 41328456 7780267 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 41328456 7780267 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 41328456 7780267
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 9) 1 31004883 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 8) 2 41328456 7780267 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 2 41328456 7780267 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 2 41328456 7780267
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 8) 1 31550219 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 7) 2 41328456 7780267 = false := by
  change scan (hit5) (9778237 :: downCost.drop 8) 2 41328456 7780267 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 8) 2 41328456 7780267
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 7) 1 31744625 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 6) 2 41328456 7780267 = false := by
  change scan (hit5) (9583831 :: downCost.drop 7) 2 41328456 7780267 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 7) 2 41328456 7780267
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 6) 1 32817876 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 5) 2 41328456 7780267 = false := by
  change scan (hit5) (8510580 :: downCost.drop 6) 2 41328456 7780267 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 6) 2 41328456 7780267
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 5) 1 33053812 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 4) 2 41328456 7780267 = false := by
  change scan (hit5) (8274644 :: downCost.drop 5) 2 41328456 7780267 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 5) 2 41328456 7780267
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 3) 3 49108723 0 = false := by
  change scan (hit5) (7780267 :: downCost.drop 4) 3 49108723 0 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 4) 3 49108723 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 11) 2 41587209 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 11) 1 30472664 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 10) 2 41587209 7521514 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 41587209 7521514 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 41587209 7521514
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 10) 1 30772183 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 9) 2 41587209 7521514 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 41587209 7521514 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 41587209 7521514
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 9) 1 31263636 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 8) 2 41587209 7521514 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 2 41587209 7521514 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 2 41587209 7521514
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 8) 1 31808972 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 7) 2 41587209 7521514 = false := by
  change scan (hit5) (9778237 :: downCost.drop 8) 2 41587209 7521514 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 8) 2 41587209 7521514
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 7) 1 32003378 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 6) 2 41587209 7521514 = false := by
  change scan (hit5) (9583831 :: downCost.drop 7) 2 41587209 7521514 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 7) 2 41587209 7521514
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 6) 1 33076629 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 5) 2 41587209 7521514 = false := by
  change scan (hit5) (8510580 :: downCost.drop 6) 2 41587209 7521514 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 6) 2 41587209 7521514
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 5) 1 33312565 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 4) 2 41587209 7521514 = false := by
  change scan (hit5) (8274644 :: downCost.drop 5) 2 41587209 7521514 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 5) 2 41587209 7521514
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 4) 1 33806942 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 3) 2 41587209 7521514 = false := by
  change scan (hit5) (7780267 :: downCost.drop 4) 2 41587209 7521514 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 4) 2 41587209 7521514
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 2) 3 49108723 0 = false := by
  change scan (hit5) (7521514 :: downCost.drop 3) 3 49108723 0 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 3) 3 49108723 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 11) 2 43311710 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 11) 1 32197165 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 10) 2 43311710 5797013 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 43311710 5797013 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 43311710 5797013
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 10) 1 32496684 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 9) 2 43311710 5797013 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 43311710 5797013 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 43311710 5797013
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 9) 1 32988137 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 8) 2 43311710 5797013 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 2 43311710 5797013 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 2 43311710 5797013
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 8) 1 33533473 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 7) 2 43311710 5797013 = false := by
  change scan (hit5) (9778237 :: downCost.drop 8) 2 43311710 5797013 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 8) 2 43311710 5797013
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 7) 1 33727879 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 6) 2 43311710 5797013 = false := by
  change scan (hit5) (9583831 :: downCost.drop 7) 2 43311710 5797013 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 7) 2 43311710 5797013
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 6) 1 34801130 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 5) 2 43311710 5797013 = false := by
  change scan (hit5) (8510580 :: downCost.drop 6) 2 43311710 5797013 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 6) 2 43311710 5797013
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 5) 1 35037066 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 4) 2 43311710 5797013 = false := by
  change scan (hit5) (8274644 :: downCost.drop 5) 2 43311710 5797013 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 5) 2 43311710 5797013
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 4) 1 35531443 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 3) 2 43311710 5797013 = false := by
  change scan (hit5) (7780267 :: downCost.drop 4) 2 43311710 5797013 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 4) 2 43311710 5797013
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 3) 1 35790196 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 2) 2 43311710 5797013 = false := by
  change scan (hit5) (7521514 :: downCost.drop 3) 2 43311710 5797013 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 3) 2 43311710 5797013
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 1) 3 49108723 0 = false := by
  change scan (hit5) (5797013 :: downCost.drop 2) 3 49108723 0 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 2) 3 49108723 0
    (by decide) (by decide) down5Chunk128 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 11) 2 45356935 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 11) 1 34242390 14866333 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 10) 2 45356935 3751788 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 45356935 3751788 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 45356935 3751788
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 10) 1 34541909 14566814 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 9) 2 45356935 3751788 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 45356935 3751788 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 45356935 3751788
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 9) 1 35033362 14075361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 8) 2 45356935 3751788 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 2 45356935 3751788 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 2 45356935 3751788
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 8) 1 35578698 13530025 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 7) 2 45356935 3751788 = false := by
  change scan (hit5) (9778237 :: downCost.drop 8) 2 45356935 3751788 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 8) 2 45356935 3751788
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 7) 1 35773104 13335619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 6) 2 45356935 3751788 = false := by
  change scan (hit5) (9583831 :: downCost.drop 7) 2 45356935 3751788 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 7) 2 45356935 3751788
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 6) 1 36846355 12262368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 5) 2 45356935 3751788 = false := by
  change scan (hit5) (8510580 :: downCost.drop 6) 2 45356935 3751788 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 6) 2 45356935 3751788
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 5) 1 37082291 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 4) 2 45356935 3751788 = false := by
  change scan (hit5) (8274644 :: downCost.drop 5) 2 45356935 3751788 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 5) 2 45356935 3751788
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 4) 1 37576668 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 3) 2 45356935 3751788 = false := by
  change scan (hit5) (7780267 :: downCost.drop 4) 2 45356935 3751788 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 4) 2 45356935 3751788
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 3) 1 37835421 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 2) 2 45356935 3751788 = false := by
  change scan (hit5) (7521514 :: downCost.drop 3) 2 45356935 3751788 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 3) 2 45356935 3751788
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 2) 1 39559922 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 1) 2 45356935 3751788 = false := by
  change scan (hit5) (5797013 :: downCost.drop 2) 2 45356935 3751788 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 2) 2 45356935 3751788
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 49108723 0 = false := by
  change scan (hit5) (3751788 :: downCost.drop 1) 3 49108723 0 = false
  exact scan_reassemble (hit5) 3751788 (downCost.drop 1) 3 49108723 0
    (by decide) (by decide) down5Chunk148 down5Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 143113647 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 143113647 77769677 3 5 17070315 28660954 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([3751788,5797013,7521514] : List ℕ).toFinset downCost.toFinset 3 7521514 17070315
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := SparseExchangePoints.answer
