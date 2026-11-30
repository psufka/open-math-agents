import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1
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



private def downCost : List ℕ := [2992353,3751788,5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 142718561+78164763 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 24346434 then (if q < 17871064 then (if q < 15077864 then (if q < 13708188 then (if q < 13133273 then (if q < 12876206 then (if q < 12710278 then (if q < 12632792 then (if q < 12593460 then (if q < 12591946 then (q == 12548150) else (q == 12591946)) else (if q < 12595935 then (q == 12593460) else (q == 12595935))) else (if q < 12646126 then (if q < 12644727 then (q == 12632792) else (q == 12644727)) else (if q < 12683798 then (q == 12646126) else (if q < 12683800 then (q == 12683798) else (q == 12683800))))) else (if q < 12791916 then (if q < 12749610 then (if q < 12714372 then (q == 12710278) else (q == 12714372)) else (if q < 12784478 then (q == 12749610) else (q == 12784478))) else (if q < 12826015 then (if q < 12822152 then (q == 12791916) else (q == 12822152)) else (if q < 12848632 then (q == 12826015) else (if q < 12852176 then (q == 12848632) else (q == 12852176)))))) else (if q < 13009773 then (if q < 12916380 then (if q < 12892955 then (if q < 12878681 then (q == 12876206) else (q == 12878681)) else (if q < 12901296 then (q == 12892955) else (q == 12901296))) else (if q < 12975042 then (if q < 12919435 then (q == 12916380) else (q == 12919435)) else (if q < 12993024 then (q == 12975042) else (if q < 13000995 then (q == 12993024) else (q == 13000995))))) else (if q < 13027475 then (if q < 13014329 then (if q < 13012941 then (q == 13009773) else (q == 13012941)) else (if q < 13015551 then (q == 13014329) else (q == 13015551))) else (if q < 13077666 then (if q < 13061255 then (q == 13027475) else (q == 13061255)) else (if q < 13094415 then (q == 13077666) else (if q < 13121418 then (q == 13094415) else (q == 13121418))))))) else (if q < 13383754 then (if q < 13229352 then (if q < 13152681 then (if q < 13135932 then (if q < 13134922 then (q == 13133273) else (q == 13134922)) else (if q < 13150022 then (q == 13135932) else (q == 13150022))) else (if q < 13158499 then (if q < 13155293 then (q == 13152681) else (q == 13155293)) else (if q < 13179161 then (q == 13158499) else (if q < 13181678 then (q == 13179161) else (q == 13181678))))) else (if q < 13310345 then (if q < 13284959 then (if q < 13270570 then (q == 13229352) else (q == 13270570)) else (if q < 13293596 then (q == 13284959) else (q == 13293596))) else (if q < 13339907 then (if q < 13328058 then (q == 13310345) else (q == 13328058)) else (if q < 13339909 then (q == 13339907) else (if q < 13356658 then (q == 13339909) else (q == 13356658)))))) else (if q < 13491595 then (if q < 13444014 then (if q < 13431335 then (if q < 13393436 then (q == 13383754) else (q == 13393436)) else (if q < 13433945 then (q == 13431335) else (q == 13433945))) else (if q < 13461907 then (if q < 13448025 then (q == 13444014) else (q == 13448025)) else (if q < 13465451 then (q == 13461907) else (if q < 13478261 then (q == 13465451) else (q == 13478261))))) else (if q < 13610804 then (if q < 13549064 then (if q < 13494205 then (q == 13491595) else (q == 13494205)) else (if q < 13599711 then (q == 13549064) else (q == 13599711))) else (if q < 13665882 then (if q < 13627553 then (q == 13610804) else (q == 13627553)) else (if q < 13670438 then (q == 13665882) else (if q < 13691439 then (q == 13670438) else (q == 13691439)))))))) else (if q < 14474295 then (if q < 14060492 then (if q < 13926679 then (if q < 13811402 then (if q < 13777527 then (if q < 13726760 then (q == 13708188) else (q == 13726760)) else (if q < 13808790 then (q == 13777527) else (q == 13808790))) else (if q < 13866419 then (if q < 13861020 then (q == 13811402) else (q == 13861020)) else (if q < 13882457 then (q == 13866419) else (if q < 13902828 then (q == 13882457) else (q == 13902828))))) else (if q < 13966454 then (if q < 13931823 then (if q < 13929213 then (q == 13926679) else (q == 13929213)) else (if q < 13963088 then (q == 13931823) else (q == 13963088))) else (if q < 14027332 then (if q < 14018105 then (q == 13966454) else (q == 14018105)) else (if q < 14039863 then (q == 14027332) else (if q < 14049545 then (q == 14039863) else (q == 14049545)))))) else (if q < 14241740 then (if q < 14106803 then (if q < 14090054 then (if q < 14087444 then (q == 14060492) else (q == 14087444)) else (if q < 14104193 then (q == 14090054) else (q == 14104193))) else (if q < 14191549 then (if q < 14120752 then (q == 14106803) else (q == 14120752)) else (if q < 14209868 then (q == 14191549) else (if q < 14232395 then (q == 14209868) else (q == 14232395))))) else (if q < 14322733 then (if q < 14283662 then (if q < 14270069 then (q == 14241740) else (q == 14270069)) else (if q < 14305984 then (q == 14283662) else (q == 14305984))) else (if q < 14349213 then (if q < 14322735 then (q == 14322733) else (q == 14322735)) else (if q < 14364297 then (q == 14349213) else (if q < 14472206 then (q == 14364297) else (q == 14472206))))))) else (if q < 14883344 then (if q < 14653264 then (if q < 14583849 then (if q < 14515141 then (if q < 14488955 then (q == 14474295) else (q == 14488955)) else (if q < 14558937 then (q == 14515141) else (q == 14558937))) else (if q < 14631959 then (if q < 14600598 then (q == 14583849) else (q == 14600598)) else (if q < 14636515 then (q == 14631959) else (if q < 14650789 then (q == 14636515) else (q == 14650789))))) else (if q < 14732876 then (if q < 14677269 then (if q < 14674214 then (q == 14653264) else (q == 14674214)) else (if q < 14716601 then (q == 14677269) else (q == 14716601))) else (if q < 14774867 then (if q < 14767607 then (q == 14732876) else (q == 14767607)) else (if q < 14868287 then (q == 14774867) else (if q < 14879252 then (q == 14868287) else (q == 14879252)))))) else (if q < 14976764 then (if q < 14909824 then (if q < 14905961 then (if q < 14892756 then (q == 14883344) else (q == 14892756)) else (if q < 14909505 then (q == 14905961) else (q == 14909505))) else (if q < 14939512 then (if q < 14926178 then (q == 14909824) else (q == 14926178)) else (if q < 14943604 then (q == 14939512) else (if q < 14960015 then (q == 14943604) else (q == 14960015))))) else (if q < 15017604 then (if q < 14978844 then (if q < 14978842 then (q == 14976764) else (q == 14978842)) else (if q < 15015622 then (q == 14978844) else (q == 15015622))) else (if q < 15040848 then (if q < 15032371 then (q == 15017604) else (q == 15032371)) else (if q < 15070270 then (q == 15040848) else (if q < 15072880 then (q == 15070270) else (q == 15072880))))))))) else (if q < 16406542 then (if q < 15689657 then (if q < 15411005 then (if q < 15236490 then (if q < 15145064 then (if q < 15130530 then (if q < 15084804 then (q == 15077864) else (q == 15084804)) else (if q < 15133140 then (q == 15130530) else (q == 15133140))) else (if q < 15222256 then (if q < 15219741 then (q == 15145064) else (q == 15219741)) else (if q < 15222258 then (q == 15222256) else (if q < 15223285 then (q == 15222258) else (q == 15223285))))) else (if q < 15309373 then (if q < 15256707 then (if q < 15239007 then (q == 15236490) else (q == 15239007)) else (if q < 15306898 then (q == 15256707) else (q == 15306898))) else (if q < 15350745 then (if q < 15330374 then (q == 15309373) else (q == 15330374)) else (if q < 15360610 then (q == 15350745) else (if q < 15385387 then (q == 15360610) else (q == 15385387)))))) else (if q < 15552787 then (if q < 15501343 then (if q < 15466022 then (if q < 15423716 then (q == 15411005) else (q == 15423716)) else (if q < 15484594 then (q == 15466022) else (q == 15484594))) else (if q < 15535361 then (if q < 15505354 then (q == 15501343) else (q == 15505354)) else (if q < 15539453 then (q == 15535361) else (if q < 15552110 then (q == 15539453) else (q == 15552110))))) else (if q < 15640291 then (if q < 15565614 then (if q < 15562070 then (q == 15552787) else (q == 15562070)) else (if q < 15632873 then (q == 15565614) else (q == 15632873))) else (if q < 15673713 then (if q < 15657040 then (q == 15640291) else (q == 15657040)) else (if q < 15687047 then (q == 15673713) else (if q < 15688480 then (q == 15687047) else (q == 15688480))))))) else (if q < 15989152 then (if q < 15848803 then (if q < 15728989 then (if q < 15693751 then (if q < 15691139 then (q == 15689657) else (q == 15691139)) else (if q < 15726379 then (q == 15693751) else (q == 15726379))) else (if q < 15809028 then (if q < 15748768 then (q == 15728989) else (q == 15748768)) else (if q < 15828011 then (q == 15809028) else (if q < 15834856 then (q == 15828011) else (q == 15834856))))) else (if q < 15918349 then (if q < 15892599 then (if q < 15880675 then (q == 15848803) else (q == 15880675)) else (if q < 15895116 then (q == 15892599) else (q == 15895116))) else (if q < 15969793 then (if q < 15922212 then (q == 15918349) else (q == 15922212)) else (if q < 15972403 then (q == 15969793) else (if q < 15986542 then (q == 15972403) else (q == 15986542)))))) else (if q < 16232129 then (if q < 16111141 then (if q < 16041496 then (if q < 16006854 then (q == 15989152) else (q == 16006854)) else (if q < 16097192 then (q == 16041496) else (q == 16097192))) else (if q < 16157452 then (if q < 16122131 then (q == 16111141) else (q == 16122131)) else (if q < 16158540 then (q == 16157452) else (if q < 16222784 then (q == 16158540) else (q == 16222784))))) else (if q < 16313149 then (if q < 16272975 then (if q < 16248878 then (q == 16232129) else (q == 16248878)) else (if q < 16289724 then (q == 16272975) else (q == 16289724))) else (if q < 16353878 then (if q < 16316204 then (q == 16313149) else (q == 16316204)) else (if q < 16389793 then (q == 16353878) else (if q < 16404877 then (q == 16389793) else (q == 16404877)))))))) else (if q < 17174296 then (if q < 16861191 then (if q < 16642651 then (if q < 16556563 then (if q < 16441286 then (if q < 16421626 then (q == 16406542) else (q == 16421626)) else (if q < 16518187 then (q == 16441286) else (q == 16518187))) else (if q < 16578447 then (if q < 16574458 then (q == 16556563) else (q == 16574458)) else (if q < 16598950 then (q == 16578447) else (if q < 16641178 then (q == 16598950) else (q == 16641178))))) else (if q < 16701438 then (if q < 16667658 then (if q < 16645261 then (q == 16642651) else (q == 16645261)) else (if q < 16684407 then (q == 16667658) else (q == 16684407))) else (if q < 16790205 then (if q < 16734598 then (q == 16701438) else (q == 16734598)) else (if q < 16808527 then (q == 16790205) else (if q < 16858676 then (q == 16808527) else (q == 16858676)))))) else (if q < 17062651 then (if q < 16967153 then (if q < 16904987 then (if q < 16861193 then (q == 16861191) else (q == 16861193)) else (if q < 16945833 then (q == 16904987) else (q == 16945833))) else (if q < 16996841 then (if q < 16983507 then (q == 16967153) else (q == 16983507)) else (if q < 17009987 then (q == 16996841) else (if q < 17027413 then (q == 17009987) else (q == 17027413))))) else (if q < 17118444 then (if q < 17101413 then (if q < 17088208 then (q == 17062651) else (q == 17088208)) else (if q < 17104957 then (q == 17101413) else (q == 17104957))) else (if q < 17135193 then (if q < 17123529 then (q == 17118444) else (q == 17123529)) else (if q < 17139056 then (q == 17135193) else (if q < 17161673 then (q == 17139056) else (q == 17161673))))))) else (if q < 17451585 then (if q < 17366266 then (if q < 17306065 then (if q < 17191722 then (if q < 17189247 then (q == 17174296) else (q == 17189247)) else (if q < 17297287 then (q == 17191722) else (q == 17297287))) else (if q < 17325982 then (if q < 17314036 then (q == 17306065) else (q == 17314036)) else (if q < 17328592 then (q == 17325982) else (if q < 17340516 then (q == 17328592) else (q == 17340516))))) else (if q < 17434459 then (if q < 17390707 then (if q < 17387703 then (q == 17366266) else (q == 17387703)) else (if q < 17417710 then (q == 17390707) else (q == 17417710))) else (if q < 17446314 then (if q < 17444419 then (q == 17434459) else (q == 17444419)) else (if q < 17447963 then (q == 17446314) else (if q < 17448973 then (q == 17447963) else (q == 17448973)))))) else (if q < 17680046 then (if q < 17606637 then (if q < 17556062 then (if q < 17468334 then (q == 17451585) else (q == 17468334)) else (if q < 17592690 then (q == 17556062) else (q == 17592690))) else (if q < 17611338 then (if q < 17608728 then (q == 17606637) else (q == 17608728)) else (if q < 17623262 then (q == 17611338) else (if q < 17652950 then (q == 17623262) else (q == 17652950))))) else (if q < 17746986 then (if q < 17731042 then (if q < 17696795 then (q == 17680046) else (q == 17696795)) else (if q < 17744376 then (q == 17731042) else (q == 17744376))) else (if q < 17761066 then (if q < 17757522 then (q == 17746986) else (q == 17757522)) else (if q < 17774948 then (q == 17761066) else (if q < 17791302 then (q == 17774948) else (q == 17791302)))))))))) else (if q < 20980699 then (if q < 19381096 then (if q < 18769910 then (if q < 18280113 then (if q < 18064183 then (if q < 17979541 then (if q < 17889203 then (if q < 17885340 then (q == 17871064) else (q == 17885340)) else (if q < 17923845 then (q == 17889203) else (q == 17923845))) else (if q < 18022375 then (if q < 18004480 then (q == 17979541) else (q == 18004480)) else (if q < 18039801 then (q == 18022375) else (if q < 18043812 then (q == 18039801) else (q == 18043812))))) else (if q < 18174061 then (if q < 18113801 then (if q < 18090568 then (q == 18064183) else (q == 18090568)) else (if q < 18124443 then (q == 18113801) else (q == 18124443))) else (if q < 18195498 then (if q < 18179460 then (q == 18174061) else (q == 18179460)) else (if q < 18199120 then (q == 18195498) else (if q < 18215869 then (q == 18199120) else (q == 18215869)))))) else (if q < 18541449 then (if q < 18356784 then (if q < 18340373 then (if q < 18306593 then (q == 18280113) else (q == 18306593)) else (if q < 18352904 then (q == 18340373) else (q == 18352904))) else (if q < 18400485 then (if q < 18373533 then (q == 18356784) else (q == 18373533)) else (if q < 18403095 then (q == 18400485) else (if q < 18456807 then (q == 18403095) else (q == 18456807))))) else (if q < 18619027 then (if q < 18583110 then (if q < 18566361 then (q == 18541449) else (q == 18566361)) else (if q < 18619025 then (q == 18583110) else (q == 18619025))) else (if q < 18635776 then (if q < 18635650 then (q == 18619027) else (q == 18635650)) else (if q < 18724987 then (q == 18635776) else (if q < 18757379 then (q == 18724987) else (q == 18757379))))))) else (if q < 19179636 then (if q < 18945000 then (if q < 18865856 then (if q < 18787336 then (if q < 18785247 then (q == 18769910) else (q == 18785247)) else (if q < 18828182 then (q == 18787336) else (q == 18828182))) else (if q < 18892336 then (if q < 18871978 then (q == 18865856) else (q == 18871978)) else (if q < 18896890 then (q == 18892336) else (if q < 18936222 then (q == 18896890) else (q == 18936222))))) else (if q < 19067316 then (if q < 19029642 then (if q < 18949556 then (q == 18945000) else (q == 18949556)) else (if q < 19056645 then (q == 19029642) else (q == 19056645))) else (if q < 19090520 then (if q < 19087908 then (q == 19067316) else (q == 19087908)) else (if q < 19145537 then (q == 19090520) else (if q < 19178959 then (q == 19145537) else (q == 19178959)))))) else (if q < 19273056 then (if q < 19205797 then (if q < 19196385 then (if q < 19192293 then (q == 19179636) else (q == 19192293)) else (if q < 19202253 then (q == 19196385) else (q == 19202253))) else (if q < 19222865 then (if q < 19219002 then (q == 19205797) else (q == 19219002)) else (if q < 19231625 then (q == 19222865) else (if q < 19239219 then (q == 19231625) else (q == 19239219))))) else (if q < 19328663 then (if q < 19313896 then (if q < 19291885 then (q == 19273056) else (q == 19291885)) else (if q < 19318981 then (q == 19313896) else (q == 19318981))) else (if q < 19333257 then (if q < 19330645 then (q == 19328663) else (q == 19330645)) else (if q < 19366562 then (q == 19333257) else (if q < 19369172 then (q == 19366562) else (q == 19369172)))))))) else (if q < 20147897 then (if q < 19818395 then (if q < 19639871 then (if q < 19475039 then (if q < 19385921 then (if q < 19383311 then (q == 19381096) else (q == 19383311)) else (if q < 19397845 then (q == 19385921) else (q == 19397845))) else (if q < 19532782 then (if q < 19521965 then (q == 19475039) else (q == 19521965)) else (if q < 19535299 then (q == 19532782) else (if q < 19613391 then (q == 19535299) else (q == 19613391))))) else (if q < 19673651 then (if q < 19647037 then (if q < 19643415 then (q == 19639871) else (q == 19643415)) else (if q < 19663786 then (q == 19647037) else (q == 19663786))) else (if q < 19797635 then (if q < 19737375 then (q == 19673651) else (q == 19737375)) else (if q < 19801646 then (q == 19797635) else (if q < 19814851 then (q == 19801646) else (q == 19814851)))))) else (if q < 19989366 then (if q < 19875111 then (if q < 19848402 then (if q < 19838055 then (q == 19818395) else (q == 19838055)) else (if q < 19852494 then (q == 19848402) else (q == 19852494))) else (if q < 19946532 then (if q < 19904724 then (q == 19875111) else (q == 19904724)) else (if q < 19953332 then (q == 19946532) else (if q < 19986754 then (q == 19953332) else (q == 19986754))))) else (if q < 20061809 then (if q < 20039420 then (if q < 20006792 then (q == 19989366) else (q == 20006792)) else (if q < 20042030 then (q == 20039420) else (q == 20042030))) else (if q < 20080792 then (if q < 20079704 then (q == 20061809) else (q == 20079704)) else (if q < 20131148 then (q == 20080792) else (if q < 20141052 then (q == 20131148) else (q == 20141052))))))) else (if q < 20623690 then (if q < 20363922 then (if q < 20235253 then (if q < 20214641 then (if q < 20205296 then (q == 20147897) else (q == 20205296)) else (if q < 20231390 then (q == 20214641) else (q == 20231390))) else (if q < 20282834 then (if q < 20269500 then (q == 20235253) else (q == 20269500)) else (if q < 20285444 then (q == 20282834) else (if q < 20319895 then (q == 20285444) else (q == 20319895))))) else (if q < 20424182 then (if q < 20410233 then (if q < 20393484 then (q == 20363922) else (q == 20393484)) else (if q < 20423798 then (q == 20410233) else (q == 20423798))) else (if q < 20545170 then (if q < 20535825 then (q == 20424182) else (q == 20535825)) else (if q < 20586016 then (q == 20545170) else (if q < 20602641 then (q == 20586016) else (q == 20602641)))))) else (if q < 20818571 then (if q < 20702834 then (if q < 20652259 then (if q < 20650170 then (q == 20623690) else (q == 20650170)) else (if q < 20666919 then (q == 20652259) else (q == 20666919))) else (if q < 20736901 then (if q < 20717918 then (q == 20702834) else (q == 20717918)) else (if q < 20754327 then (q == 20736901) else (if q < 20814479 then (q == 20754327) else (q == 20814479))))) else (if q < 20887499 then (if q < 20831228 then (if q < 20827239 then (q == 20818571) else (q == 20827239)) else (if q < 20841188 then (q == 20831228) else (q == 20841188))) else (if q < 20949665 then (if q < 20911991 then (q == 20887499) else (q == 20911991)) else (if q < 20952831 then (q == 20949665) else (if q < 20954219 then (q == 20952831) else (q == 20954219))))))))) else (if q < 22669825 then (if q < 21869103 then (if q < 21414454 then (if q < 21279799 then (if q < 21121568 then (if q < 21061308 then (if q < 21020031 then (q == 20980699) else (q == 21020031)) else (if q < 21113974 then (q == 21061308) else (q == 21113974))) else (if q < 21174234 then (if q < 21171717 then (q == 21121568) else (q == 21171717)) else (if q < 21262768 then (q == 21174234) else (if q < 21263445 then (q == 21262768) else (q == 21263445))))) else (if q < 21323028 then (if q < 21285972 then (if q < 21280194 then (q == 21279799) else (q == 21280194)) else (if q < 21296548 then (q == 21285972) else (q == 21296548))) else (if q < 21376310 then (if q < 21371225 then (q == 21323028) else (q == 21371225)) else (if q < 21397705 then (q == 21376310) else (if q < 21401249 then (q == 21397705) else (q == 21401249)))))) else (if q < 21697200 then (if q < 21605774 then (if q < 21436570 then (if q < 21431485 then (q == 21414454) else (q == 21431485)) else (if q < 21487337 then (q == 21436570) else (q == 21487337))) else (if q < 21662558 then (if q < 21610328 then (q == 21605774) else (q == 21610328)) else (if q < 21679307 then (q == 21662558) else (if q < 21683995 then (q == 21679307) else (q == 21683995))))) else (if q < 21730751 then (if q < 21704366 then (if q < 21700744 then (q == 21697200) else (q == 21700744)) else (if q < 21717417 then (q == 21704366) else (q == 21717417))) else (if q < 21764626 then (if q < 21757460 then (q == 21730751) else (q == 21757460)) else (if q < 21770083 then (q == 21764626) else (if q < 21853576 then (q == 21770083) else (q == 21853576))))))) else (if q < 22262625 then (if q < 22032419 then (if q < 21924379 then (if q < 21905731 then (if q < 21871715 then (q == 21869103) else (q == 21871715)) else (if q < 21921769 then (q == 21905731) else (q == 21921769))) else (if q < 21962053 then (if q < 21936303 then (q == 21924379) else (q == 21936303)) else (if q < 21993087 then (q == 21962053) else (if q < 22027334 then (q == 21993087) else (q == 22027334))))) else (if q < 22131441 then (if q < 22046695 then (if q < 22044083 then (q == 22032419) else (q == 22044083)) else (if q < 22070563 then (q == 22046695) else (q == 22070563))) else (if q < 22184105 then (if q < 22181632 then (q == 22131441) else (q == 22181632)) else (if q < 22198381 then (q == 22184105) else (if q < 22202244 then (q == 22198381) else (q == 22202244)))))) else (if q < 22377224 then (if q < 22292582 then (if q < 22275833 then (if q < 22275156 then (q == 22262625) else (q == 22275156)) else (if q < 22289105 then (q == 22275833) else (q == 22289105))) else (if q < 22353309 then (if q < 22335416 then (q == 22292582) else (q == 22335416)) else (if q < 22356853 then (q == 22353309) else (if q < 22360475 then (q == 22356853) else (q == 22360475))))) else (if q < 22576405 then (if q < 22426842 then (if q < 22410093 then (q == 22377224) else (q == 22410093)) else (if q < 22512161 then (q == 22426842) else (q == 22512161))) else (if q < 22618162 then (if q < 22593154 then (q == 22576405) else (q == 22593154)) else (if q < 22619250 then (q == 22618162) else (if q < 22619634 then (q == 22619250) else (q == 22619634)))))))) else (if q < 23527917 then (if q < 23145117 then (if q < 22902380 then (if q < 22794230 then (if q < 22709588 then (if q < 22707499 then (q == 22669825) else (q == 22707499)) else (if q < 22769848 then (q == 22709588) else (q == 22769848))) else (if q < 22854490 then (if q < 22819142 then (q == 22794230) else (q == 22819142)) else (if q < 22871808 then (q == 22854490) else (if q < 22879402 then (q == 22871808) else (q == 22879402))))) else (if q < 23010160 then (if q < 22932068 then (if q < 22918734 then (q == 22902380) else (q == 22918734)) else (if q < 22948691 then (q == 22932068) else (q == 22948691))) else (if q < 23038028 then (if q < 23036640 then (q == 23010160) else (q == 23036640)) else (if q < 23070420 then (q == 23038028) else (if q < 23082951 then (q == 23070420) else (q == 23082951)))))) else (if q < 23369686 then (if q < 23249263 then (if q < 23178897 then (if q < 23162148 then (q == 23145117) else (q == 23162148)) else (if q < 23205377 then (q == 23178897) else (q == 23205377))) else (if q < 23343301 then (if q < 23301493 then (q == 23249263) else (q == 23301493)) else (if q < 23363608 then (q == 23343301) else (if q < 23365697 then (q == 23363608) else (q == 23365697))))) else (if q < 23458578 then (if q < 23403561 then (if q < 23380357 then (q == 23369686) else (q == 23380357)) else (if q < 23455034 then (q == 23403561) else (q == 23455034))) else (if q < 23492000 then (if q < 23475251 then (q == 23458578) else (q == 23475251)) else (if q < 23492677 then (q == 23492000) else (if q < 23515294 then (q == 23492677) else (q == 23515294))))))) else (if q < 23926432 then (if q < 23694137 then (if q < 23632022 then (if q < 23626937 then (if q < 23544666 then (q == 23527917) else (q == 23544666)) else (if q < 23629549 then (q == 23626937) else (q == 23629549))) else (if q < 23666269 then (if q < 23646298 then (q == 23632022) else (q == 23646298)) else (if q < 23679603 then (q == 23666269) else (if q < 23682213 then (q == 23679603) else (q == 23682213))))) else (if q < 23801226 then (if q < 23774746 then (if q < 23719887 then (q == 23694137) else (q == 23719887)) else (if q < 23788080 then (q == 23774746) else (q == 23788080))) else (if q < 23835006 then (if q < 23820567 then (q == 23801226) else (q == 23820567)) else (if q < 23909683 then (q == 23835006) else (if q < 23914768 then (q == 23909683) else (q == 23914768)))))) else (if q < 24127892 then (if q < 23999410 then (if q < 23952912 then (if q < 23929044 then (q == 23926432) else (q == 23929044)) else (if q < 23960078 then (q == 23952912) else (q == 23960078))) else (if q < 24050416 then (if q < 24049028 then (q == 23999410) else (q == 24049028)) else (if q < 24111143 then (q == 24050416) else (if q < 24114687 then (q == 24111143) else (q == 24114687))))) else (if q < 24217765 then (if q < 24157505 then (if q < 24151096 then (q == 24127892) else (q == 24151096)) else (if q < 24188770 then (q == 24157505) else (q == 24188770))) else (if q < 24242824 then (if q < 24242147 then (q == 24217765) else (q == 24242147)) else (if q < 24259573 then (q == 24242824) else (if q < 24302407 then (q == 24259573) else (q == 24302407))))))))))) else (if q < 32488186 then (if q < 28073348 then (if q < 26106357 then (if q < 25265872 then (if q < 24813614 then (if q < 24527682 then (if q < 24393833 then (if q < 24377084 then (if q < 24375996 then (q == 24346434) else (q == 24375996)) else (if q < 24392745 then (q == 24377084) else (q == 24392745))) else (if q < 24458077 then (if q < 24444189 then (q == 24393833) else (q == 24444189)) else (if q < 24467422 then (q == 24458077) else (if q < 24518337 then (q == 24467422) else (q == 24518337))))) else (if q < 24676579 then (if q < 24585153 then (if q < 24582541 then (q == 24527682) else (q == 24582541)) else (if q < 24660214 then (q == 24585153) else (q == 24660214))) else (if q < 24706525 then (if q < 24676963 then (q == 24676579) else (q == 24676963)) else (if q < 24736839 then (q == 24706525) else (if q < 24801083 then (q == 24736839) else (q == 24801083)))))) else (if q < 25093969 then (if q < 24936731 then (if q < 24902951 then (if q < 24844879 then (q == 24813614) else (q == 24844879)) else (if q < 24915682 then (q == 24902951) else (q == 24915682))) else (if q < 24965300 then (if q < 24963211 then (q == 24936731) else (q == 24963211)) else (if q < 25002543 then (q == 24965300) else (if q < 25049942 then (q == 25002543) else (q == 25049942))))) else (if q < 25131612 then (if q < 25123531 then (if q < 25114186 then (q == 25093969) else (q == 25114186)) else (if q < 25127520 then (q == 25123531) else (q == 25127520))) else (if q < 25154229 then (if q < 25140280 then (q == 25131612) else (q == 25140280)) else (if q < 25245957 then (q == 25154229) else (if q < 25262706 then (q == 25245957) else (q == 25262706))))))) else (if q < 25684266 then (if q < 25532580 then (if q < 25357600 then (if q < 25332688 then (if q < 25268484 then (q == 25265872) else (q == 25268484)) else (if q < 25333072 then (q == 25332688) else (q == 25333072))) else (if q < 25374349 then (if q < 25358822 then (q == 25357600) else (q == 25358822)) else (if q < 25410266 then (q == 25374349) else (if q < 25427015 then (q == 25410266) else (q == 25427015))))) else (if q < 25576486 then (if q < 25559060 then (if q < 25548618 then (q == 25532580) else (q == 25548618)) else (if q < 25575809 then (q == 25559060) else (q == 25575809))) else (if q < 25599013 then (if q < 25592840 then (q == 25576486) else (q == 25592840)) else (if q < 25636687 then (q == 25599013) else (if q < 25672602 then (q == 25636687) else (q == 25672602)))))) else (if q < 25975599 then (if q < 25750078 then (if q < 25689351 then (if q < 25686878 then (q == 25684266) else (q == 25686878)) else (if q < 25710746 then (q == 25689351) else (q == 25710746))) else (if q < 25881759 then (if q < 25858555 then (q == 25750078) else (q == 25858555)) else (if q < 25915339 then (q == 25881759) else (if q < 25918815 then (q == 25915339) else (q == 25918815))))) else (if q < 26014931 then (if q < 25997036 then (if q < 25993492 then (q == 25975599) else (q == 25993492)) else (if q < 26010241 then (q == 25997036) else (q == 26010241))) else (if q < 26017407 then (if q < 26016019 then (q == 26014931) else (q == 26016019)) else (if q < 26030458 then (q == 26017407) else (if q < 26083124 then (q == 26030458) else (q == 26083124)))))))) else (if q < 27022629 then (if q < 26575666 then (if q < 26345460 then (if q < 26258345 then (if q < 26166617 then (if q < 26124496 then (q == 26106357) else (q == 26124496)) else (if q < 26184756 then (q == 26166617) else (q == 26184756))) else (if q < 26292796 then (if q < 26275094 then (q == 26258345) else (q == 26275094)) else (if q < 26340375 then (q == 26292796) else (if q < 26342987 then (q == 26340375) else (q == 26342987))))) else (if q < 26444482 then (if q < 26384222 then (if q < 26359736 then (q == 26345460) else (q == 26359736)) else (if q < 26434413 then (q == 26384222) else (q == 26434413))) else (if q < 26541886 then (if q < 26494673 then (q == 26444482) else (q == 26494673)) else (if q < 26558917 then (q == 26541886) else (if q < 26571448 then (q == 26558917) else (q == 26571448)))))) else (if q < 26780605 then (if q < 26666350 then (if q < 26588874 then (if q < 26588197 then (q == 26575666) else (q == 26588197)) else (if q < 26602146 then (q == 26588874) else (q == 26602146))) else (if q < 26723134 then (if q < 26673516 then (q == 26666350) else (q == 26673516)) else (if q < 26727228 then (q == 26723134) else (if q < 26762466 then (q == 26727228) else (q == 26762466))))) else (if q < 26931203 then (if q < 26884892 then (if q < 26870943 then (q == 26780605) else (q == 26870943)) else (if q < 26889446 then (q == 26884892) else (q == 26889446))) else (if q < 26996535 then (if q < 26932291 then (q == 26931203) else (q == 26932291)) else (if q < 27005880 then (q == 26996535) else (if q < 27020540 then (q == 27005880) else (q == 27020540))))))) else (if q < 27554274 then (if q < 27231775 then (if q < 27132183 then (if q < 27090522 then (if q < 27040331 then (q == 27022629) else (q == 27040331)) else (if q < 27107271 then (q == 27090522) else (q == 27107271))) else (if q < 27184849 then (if q < 27171515 then (q == 27132183) else (q == 27171515)) else (if q < 27197995 then (q == 27184849) else (if q < 27215421 then (q == 27197995) else (q == 27215421))))) else (if q < 27349681 then (if q < 27323201 then (if q < 27306452 then (q == 27231775) else (q == 27306452)) else (if q < 27325813 then (q == 27323201) else (q == 27325813))) else (if q < 27441409 then (if q < 27414929 then (q == 27349681) else (q == 27414929)) else (if q < 27458158 then (q == 27441409) else (if q < 27475189 then (q == 27458158) else (q == 27475189)))))) else (if q < 27788292 then (if q < 27639593 then (if q < 27616389 then (if q < 27614534 then (q == 27554274) else (q == 27614534)) else (if q < 27632427 then (q == 27616389) else (q == 27632427))) else (if q < 27676649 then (if q < 27656342 then (q == 27639593) else (q == 27656342)) else (if q < 27678738 then (q == 27676649) else (if q < 27768075 then (q == 27678738) else (q == 27768075))))) else (if q < 27942590 then (if q < 27882330 then (if q < 27840958 then (q == 27788292) else (q == 27840958)) else (if q < 27897280 then (q == 27882330) else (q == 27897280))) else (if q < 27981922 then (if q < 27979310 then (q == 27942590) else (q == 27979310)) else (if q < 28032928 then (q == 27981922) else (if q < 28071038 then (q == 28032928) else (q == 28071038))))))))) else (if q < 30171596 then (if q < 28989620 then (if q < 28538439 then (if q < 28242085 then (if q < 28175145 then (if q < 28114267 then (if q < 28087787 then (q == 28073348) else (q == 28087787)) else (if q < 28133608 then (q == 28114267) else (q == 28133608))) else (if q < 28222724 then (if q < 28210383 then (q == 28175145) else (q == 28210383)) else (if q < 28225336 then (q == 28222724) else (if q < 28227809 then (q == 28225336) else (q == 28227809))))) else (if q < 28424184 then (if q < 28350125 then (if q < 28312451 then (q == 28242085) else (q == 28312451)) else (if q < 28362069 then (q == 28350125) else (q == 28362069))) else (if q < 28470546 then (if q < 28453797 then (q == 28424184) else (q == 28453797)) else (if q < 28485062 then (q == 28470546) else (if q < 28501811 then (q == 28485062) else (q == 28501811)))))) else (if q < 28729457 then (if q < 28642726 then (if q < 28555865 then (if q < 28555188 then (q == 28538439) else (q == 28555188)) else (if q < 28628777 then (q == 28555865) else (q == 28628777))) else (if q < 28659475 then (if q < 28644815 then (q == 28642726) else (q == 28644815)) else (if q < 28689037 then (q == 28659475) else (if q < 28690125 then (q == 28689037) else (q == 28690125))))) else (if q < 28837934 then (if q < 28771118 then (if q < 28754369 then (q == 28729457) else (q == 28754369)) else (if q < 28780463 then (q == 28771118) else (q == 28780463))) else (if q < 28922680 then (if q < 28898194 then (q == 28837934) else (q == 28898194)) else (if q < 28972871 then (q == 28922680) else (if q < 28973255 then (q == 28972871) else (q == 28973255))))))) else (if q < 29645729 then (if q < 29315584 then (if q < 29114124 then (if q < 29080344 then (if q < 29053864 then (q == 28989620) else (q == 29053864)) else (if q < 29097660 then (q == 29080344) else (q == 29097660))) else (if q < 29157920 then (if q < 29126655 then (q == 29114124) else (q == 29126655)) else (if q < 29215992 then (q == 29157920) else (if q < 29255324 then (q == 29215992) else (q == 29255324))))) else (if q < 29436572 then (if q < 29407010 then (if q < 29390261 then (q == 29315584) else (q == 29390261)) else (if q < 29427227 then (q == 29407010) else (q == 29427227))) else (if q < 29521265 then (if q < 29498738 then (q == 29436572) else (q == 29498738)) else (if q < 29558998 then (q == 29521265) else (if q < 29581525 then (q == 29558998) else (q == 29581525)))))) else (if q < 29872101 then (if q < 29709973 then (if q < 29670641 then (if q < 29655114 then (q == 29645729) else (q == 29655114)) else (if q < 29671863 then (q == 29670641) else (q == 29671863))) else (if q < 29845621 then (if q < 29723307 then (q == 29709973) else (q == 29723307)) else (if q < 29861659 then (q == 29845621) else (if q < 29864271 then (q == 29861659) else (q == 29864271))))) else (if q < 29999919 then (if q < 29949728 then (if q < 29932979 then (q == 29872101) else (q == 29932979)) else (if q < 29985643 then (q == 29949728) else (q == 29985643))) else (if q < 30092732 then (if q < 30063119 then (q == 29999919) else (q == 30063119)) else (if q < 30123997 then (q == 30092732) else (if q < 30154847 then (q == 30123997) else (q == 30154847)))))))) else (if q < 31167235 then (if q < 30605837 then (if q < 30366734 then (if q < 30232474 then (if q < 30194800 then (if q < 30177374 then (q == 30171596) else (q == 30177374)) else (if q < 30228380 then (q == 30194800) else (q == 30228380))) else (if q < 30306533 then (if q < 30267712 then (q == 30232474) else (q == 30267712)) else (if q < 30327972 then (q == 30306533) else (if q < 30329060 then (q == 30327972) else (q == 30329060))))) else (if q < 30437537 then (if q < 30419398 then (if q < 30402649 then (q == 30366734) else (q == 30402649)) else (if q < 30420788 then (q == 30419398) else (q == 30420788))) else (if q < 30545577 then (if q < 30511126 then (q == 30437537) else (q == 30511126)) else (if q < 30571386 then (q == 30545577) else (if q < 30595768 then (q == 30571386) else (q == 30595768)))))) else (if q < 30871958 then (if q < 30697263 then (if q < 30656028 then (if q < 30611806 then (q == 30605837) else (q == 30611806)) else (if q < 30680514 then (q == 30656028) else (q == 30680514))) else (if q < 30811698 then (if q < 30747454 then (q == 30697263) else (q == 30747454)) else (if q < 30838178 then (q == 30811698) else (if q < 30854927 then (q == 30838178) else (q == 30854927))))) else (if q < 31022843 then (if q < 30888583 then (if q < 30884489 then (q == 30871958) else (q == 30884489)) else (if q < 30980009 then (q == 30888583) else (q == 30980009))) else (if q < 31075507 then (if q < 31040269 then (q == 31022843) else (q == 31040269)) else (if q < 31093646 then (q == 31075507) else (if q < 31137673 then (q == 31093646) else (q == 31137673))))))) else (if q < 31850566 then (if q < 31511036 then (if q < 31318921 then (if q < 31197933 then (if q < 31183984 then (q == 31167235) else (q == 31183984)) else (if q < 31309576 then (q == 31197933) else (q == 31309576))) else (if q < 31403563 then (if q < 31353372 then (q == 31318921) else (q == 31353372)) else (if q < 31467807 then (q == 31403563) else (if q < 31484556 then (q == 31467807) else (q == 31484556))))) else (if q < 31636118 then (if q < 31619493 then (if q < 31571914 then (q == 31511036) else (q == 31571914)) else (if q < 31622105 then (q == 31619493) else (q == 31622105))) else (if q < 31727970 then (if q < 31638854 then (q == 31636118) else (q == 31638854)) else (if q < 31754450 then (q == 31727970) else (if q < 31793782 then (q == 31754450) else (q == 31793782)))))) else (if q < 32210321 then (if q < 31952634 then (if q < 31929430 then (if q < 31867315 then (q == 31850566) else (q == 31867315)) else (if q < 31945468 then (q == 31929430) else (q == 31945468))) else (if q < 32059723 then (if q < 31990308 then (q == 31952634) else (q == 31990308)) else (if q < 32150061 then (q == 32059723) else (if q < 32195371 then (q == 32150061) else (q == 32195371))))) else (if q < 32369640 then (if q < 32294963 then (if q < 32234703 then (q == 32210321) else (q == 32234703)) else (if q < 32319449 then (q == 32294963) else (q == 32319449))) else (if q < 32386389 then (if q < 32384079 then (q == 32369640) else (q == 32384079)) else (if q < 32427926 then (q == 32386389) else (if q < 32478117 then (q == 32427926) else (q == 32478117)))))))))) else (if q < 39258813 then (if q < 35293050 then (if q < 33968155 then (if q < 33084035 then (if q < 32851480 then (if q < 32663166 then (if q < 32538377 then (if q < 32523424 then (q == 32488186) else (q == 32523424)) else (if q < 32646417 then (q == 32538377) else (q == 32646417))) else (if q < 32766838 then (if q < 32737843 then (q == 32663166) else (q == 32737843)) else (if q < 32798103 then (q == 32766838) else (if q < 32806170 then (q == 32798103) else (q == 32806170))))) else (if q < 32955767 then (if q < 32905192 then (if q < 32895507 then (q == 32851480) else (q == 32895507)) else (if q < 32941818 then (q == 32905192) else (q == 32941818))) else (if q < 33042498 then (if q < 32957856 then (q == 32955767) else (q == 32957856)) else (if q < 33067410 then (q == 33042498) else (if q < 33080172 then (q == 33067410) else (q == 33080172)))))) else (if q < 33410701 then (if q < 33285912 then (if q < 33150975 then (if q < 33134226 then (q == 33084035) else (q == 33134226)) else (if q < 33235721 then (q == 33150975) else (q == 33235721))) else (if q < 33366905 then (if q < 33350156 then (q == 33285912) else (q == 33350156)) else (if q < 33393385 then (q == 33366905) else (if q < 33393952 then (q == 33393385) else (q == 33393952))))) else (if q < 33703302 then (if q < 33568365 then (if q < 33551616 then (q == 33410701) else (q == 33551616)) else (if q < 33629243 then (q == 33568365) else (q == 33629243))) else (if q < 33817557 then (if q < 33811779 then (q == 33703302) else (q == 33811779)) else (if q < 33834306 then (q == 33817557) else (if q < 33907895 then (q == 33834306) else (q == 33907895))))))) else (if q < 34679775 then (if q < 34437038 then (if q < 34185760 then (if q < 34117052 then (if q < 34023014 then (q == 33968155) else (q == 34023014)) else (if q < 34177312 then (q == 34117052) else (q == 34177312))) else (if q < 34285352 then (if q < 34246020 then (q == 34185760) else (q == 34246020)) else (if q < 34376778 then (q == 34285352) else (if q < 34405773 then (q == 34376778) else (q == 34405773))))) else (if q < 34528766 then (if q < 34490415 then (if q < 34467888 then (q == 34437038) else (q == 34467888)) else (if q < 34528089 then (q == 34490415) else (q == 34528089))) else (if q < 34564004 then (if q < 34545515 then (q == 34528766) else (q == 34545515)) else (if q < 34580753 then (q == 34564004) else (if q < 34663026 then (q == 34580753) else (q == 34663026)))))) else (if q < 34962521 then (if q < 34824167 then (if q < 34733829 then (if q < 34715690 then (q == 34679775) else (q == 34715690)) else (if q < 34773161 then (q == 34733829) else (q == 34773161))) else (if q < 34858618 then (if q < 34841869 then (q == 34824167) else (q == 34841869)) else (if q < 34908809 then (q == 34858618) else (if q < 34924847 then (q == 34908809) else (q == 34924847))))) else (if q < 35141364 then (if q < 35032887 then (if q < 34993555 then (q == 34962521) else (q == 34993555)) else (if q < 35124739 then (q == 35032887) else (q == 35124739))) else (if q < 35201624 then (if q < 35151219 then (q == 35141364) else (q == 35151219)) else (if q < 35275624 then (q == 35201624) else (if q < 35276301 then (q == 35275624) else (q == 35276301)))))))) else (if q < 37157973 then (if q < 36410438 then (if q < 35884955 then (if q < 35480276 then (if q < 35433965 then (if q < 35335884 then (q == 35293050) else (q == 35335884)) else (if q < 35450714 then (q == 35433965) else (q == 35450714))) else (if q < 35780848 then (if q < 35618630 then (q == 35480276) else (q == 35618630)) else (if q < 35824695 then (q == 35780848) else (if q < 35874886 then (q == 35824695) else (q == 35874886))))) else (if q < 36163607 then (if q < 35949159 then (if q < 35935146 then (q == 35884955) else (q == 35935146)) else (if q < 36106823 then (q == 35949159) else (q == 36106823))) else (if q < 36301961 then (if q < 36167701 then (q == 36163607) else (q == 36167701)) else (if q < 36303349 then (q == 36301961) else (if q < 36372764 then (q == 36303349) else (q == 36372764)))))) else (if q < 36724218 then (if q < 36530995 then (if q < 36463102 then (if q < 36446353 then (q == 36410438) else (q == 36446353)) else (if q < 36480804 then (q == 36463102) else (q == 36480804))) else (if q < 36632490 then (if q < 36547744 then (q == 36530995) else (q == 36547744)) else (if q < 36682681 then (q == 36632490) else (if q < 36720355 then (q == 36682681) else (q == 36720355))))) else (if q < 36915236 then (if q < 36791158 then (if q < 36740967 then (q == 36724218) else (q == 36740967)) else (if q < 36899198 then (q == 36791158) else (q == 36899198))) else (if q < 37050884 then (if q < 36959458 then (q == 36915236) else (q == 36959458)) else (if q < 37066547 then (q == 37050884) else (if q < 37119211 then (q == 37066547) else (q == 37119211))))))) else (if q < 38413344 then (if q < 37814082 then (if q < 37393213 then (if q < 37218233 then (if q < 37208548 then (q == 37157973) else (q == 37208548)) else (if q < 37376464 then (q == 37218233) else (q == 37376464))) else (if q < 37447267 then (if q < 37397076 then (q == 37393213) else (q == 37397076)) else (if q < 37663197 then (q == 37447267) else (if q < 37706993 then (q == 37663197) else (q == 37706993))))) else (if q < 38130598 then (if q < 37925535 then (if q < 37864657 then (q == 37814082) else (q == 37864657)) else (if q < 37942284 then (q == 37925535) else (q == 37942284))) else (if q < 38220936 then (if q < 38168272 then (q == 38130598) else (q == 38168272)) else (if q < 38359290 then (q == 38220936) else (if q < 38363153 then (q == 38359290) else (q == 38363153)))))) else (if q < 38841130 then (if q < 38598393 then (if q < 38498801 then (if q < 38430093 then (q == 38413344) else (q == 38430093)) else (if q < 38538133 then (q == 38498801) else (q == 38538133))) else (if q < 38689819 then (if q < 38673070 then (q == 38598393) else (q == 38673070)) else (if q < 38781547 then (q == 38689819) else (if q < 38824381 then (q == 38781547) else (q == 38824381))))) else (if q < 38976067 then (if q < 38877045 then (if q < 38841807 then (q == 38841130) else (q == 38841807)) else (if q < 38915807 then (q == 38877045) else (q == 38915807))) else (if q < 39086202 then (if q < 39015399 then (q == 38976067) else (q == 39015399)) else (if q < 39123876 then (q == 39086202) else (if q < 39154910 then (q == 39123876) else (q == 39154910))))))))) else (if q < 44716097 then (if q < 41471014 then (if q < 40554742 then (if q < 39807207 then (if q < 39454405 then (if q < 39345928 then (if q < 39275562 then (q == 39258813) else (q == 39275562)) else (if q < 39437656 then (q == 39345928) else (q == 39437656))) else (if q < 39588665 then (if q < 39571916 then (q == 39454405) else (q == 39571916)) else (if q < 39589342 then (q == 39588665) else (if q < 39747006 then (q == 39589342) else (q == 39747006))))) else (if q < 40137736 then (if q < 39931671 then (if q < 39871411 then (q == 39807207) else (q == 39871411)) else (if q < 40120987 then (q == 39931671) else (q == 40120987))) else (if q < 40420482 then (if q < 40187927 then (q == 40137736) else (q == 40187927)) else (if q < 40463316 then (q == 40420482) else (if q < 40480742 then (q == 40463316) else (q == 40480742)))))) else (if q < 41033396 then (if q < 40759394 then (if q < 40706730 then (if q < 40615002 then (q == 40554742) else (q == 40615002)) else (if q < 40723479 then (q == 40706730) else (q == 40723479))) else (if q < 40844036 then (if q < 40793845 then (q == 40759394) else (q == 40793845)) else (if q < 40881710 then (q == 40844036) else (if q < 40897748 then (q == 40881710) else (q == 40897748))))) else (if q < 41212239 then (if q < 41076591 then (if q < 41037259 then (q == 41033396) else (q == 41037259)) else (if q < 41210851 then (q == 41076591) else (q == 41210851))) else (if q < 41319328 then (if q < 41228277 then (q == 41212239) else (q == 41228277)) else (if q < 41379588 then (q == 41319328) else (if q < 41454265 then (q == 41379588) else (q == 41454265))))))) else (if q < 43093200 then (if q < 42655582 then (if q < 42178316 then (if q < 41689505 then (if q < 41629245 then (q == 41471014) else (q == 41629245)) else (if q < 42127123 then (q == 41689505) else (q == 42127123))) else (if q < 42345665 then (if q < 42238576 then (q == 42178316) else (q == 42238576)) else (if q < 42481313 then (q == 42345665) else (if q < 42520645 then (q == 42481313) else (q == 42520645))))) else (if q < 42764059 then (if q < 42676194 then (if q < 42672331 then (q == 42655582) else (q == 42672331)) else (if q < 42726385 then (q == 42676194) else (q == 42726385))) else (if q < 42851174 then (if q < 42834425 then (q == 42764059) else (q == 42834425)) else (if q < 42986111 then (q == 42851174) else (if q < 43077162 then (q == 42986111) else (q == 43077162)))))) else (if q < 43571854 then (if q < 43268180 then (if q < 43137422 then (if q < 43094588 then (q == 43093200) else (q == 43094588)) else (if q < 43228848 then (q == 43137422) else (q == 43228848))) else (if q < 43420168 then (if q < 43328440 then (q == 43268180) else (q == 43328440)) else (if q < 43436917 then (q == 43420168) else (if q < 43511594 then (q == 43436917) else (q == 43511594))))) else (if q < 44120248 then (if q < 43884957 then (if q < 43750697 then (q == 43571854) else (q == 43750697)) else (if q < 44103499 then (q == 43884957) else (q == 44103499))) else (if q < 44184452 then (if q < 44167703 then (q == 44120248) else (q == 44167703)) else (if q < 44402994 then (q == 44184452) else (if q < 44434028 then (q == 44402994) else (q == 44434028)))))))) else (if q < 47824635 then (if q < 45942286 then (if q < 45150529 then (if q < 44851034 then (if q < 44733523 then (if q < 44716774 then (q == 44716097) else (q == 44716774)) else (if q < 44776357 then (q == 44733523) else (q == 44776357))) else (if q < 44959511 then (if q < 44867783 then (q == 44851034) else (q == 44867783)) else (if q < 45019771 then (q == 44959511) else (if q < 45059103 then (q == 45019771) else (q == 45059103))))) else (if q < 45523892 then (if q < 45210789 then (if q < 45194751 then (q == 45150529) else (q == 45194751)) else (if q < 45389632 then (q == 45210789) else (q == 45389632))) else (if q < 45632369 then (if q < 45615620 then (q == 45523892) else (q == 45615620)) else (if q < 45767306 then (q == 45632369) else (if q < 45806638 then (q == 45767306) else (q == 45806638)))))) else (if q < 47077100 then (if q < 46658706 then (if q < 46491357 then (if q < 46160828 then (q == 45942286) else (q == 46160828)) else (if q < 46598446 then (q == 46491357) else (q == 46598446))) else (if q < 46833686 then (if q < 46816937 then (q == 46658706) else (q == 46816937)) else (if q < 46908363 then (q == 46833686) else (if q < 46968623 then (q == 46908363) else (q == 46968623))))) else (if q < 47406241 then (if q < 47254555 then (if q < 47147466 then (q == 47077100) else (q == 47147466)) else (if q < 47390203 then (q == 47254555) else (q == 47390203))) else (if q < 47581221 then (if q < 47564472 then (q == 47406241) else (q == 47564472)) else (if q < 47672949 then (q == 47581221) else (if q < 47733209 then (q == 47672949) else (q == 47733209))))))) else (if q < 50894738 then (if q < 49164075 then (if q < 48699286 then (if q < 48416540 then (if q < 48356280 then (q == 47824635) else (q == 48356280)) else (if q < 48480744 then (q == 48416540) else (q == 48480744))) else (if q < 49012389 then (if q < 48716035 then (q == 48699286) else (q == 48716035)) else (if q < 49029138 then (q == 49012389) else (if q < 49029815 then (q == 49029138) else (q == 49029815))))) else (if q < 49446821 then (if q < 49311884 then (if q < 49272552 then (q == 49164075) else (q == 49272552)) else (if q < 49372144 then (q == 49311884) else (q == 49372144))) else (if q < 49928661 then (if q < 49463570 then (q == 49446821) else (q == 49463570)) else (if q < 50119679 then (q == 49928661) else (if q < 50473869 then (q == 50119679) else (q == 50473869)))))) else (if q < 52952067 then (if q < 51221404 then (if q < 51069718 then (if q < 50911487 then (q == 50894738) else (q == 50911487)) else (if q < 51129978 then (q == 51069718) else (q == 51129978))) else (if q < 51877513 then (if q < 51567596 then (q == 51221404) else (q == 51567596)) else (if q < 51985990 then (q == 51877513) else (if q < 52669321 then (q == 51985990) else (q == 52669321))))) else (if q < 53759862 then (if q < 53325430 then (if q < 53012327 then (q == 52952067) else (q == 53012327)) else (if q < 53608176 then (q == 53325430) else (if q < 53624925 then (q == 53608176) else (q == 53624925)))) else (if q < 55382759 then (if q < 55207779 then (q == 53759862) else (q == 55207779)) else (if q < 57265108 then (q == 55382759) else (if q < 57921217 then (q == 57265108) else (q == 57921217))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4Chunk0 : scan (rejectedDemand queries 142718561 12541154 hit4) (upCost.drop 1) 4 65623609 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4Chunk1 : scan (rejectedDemand queries 142718561 12541154 hit4) (upCost.drop 1) 3 63141428 2482181 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 142718561 12541154 hit4) (upCost.drop 0) 4 65623609 0 = false := by
  change scan (rejectedDemand queries 142718561 12541154 hit4) (2482181 :: upCost.drop 1) 4 65623609 0 = false
  exact scan_reassemble (rejectedDemand queries 142718561 12541154 hit4) 2482181 (upCost.drop 1) 4 65623609 0
    (by decide) (by decide) up4Chunk0 up4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 31) 3 57921217 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 31) 2 43949336 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 30) 3 57921217 0 = false := by
  change scan (hit4) (13971881 :: downCost.drop 31) 3 57921217 0 = false
  exact scan_reassemble (hit4) 13971881 (downCost.drop 31) 3 57921217 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 30) 2 43971255 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 29) 3 57921217 0 = false := by
  change scan (hit4) (13949962 :: downCost.drop 30) 3 57921217 0 = false
  exact scan_reassemble (hit4) 13949962 (downCost.drop 30) 3 57921217 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 29) 2 43983699 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 28) 3 57921217 0 = false := by
  change scan (hit4) (13937518 :: downCost.drop 29) 3 57921217 0 = false
  exact scan_reassemble (hit4) 13937518 (downCost.drop 29) 3 57921217 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 28) 2 44027665 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 27) 3 57921217 0 = false := by
  change scan (hit4) (13893552 :: downCost.drop 28) 3 57921217 0 = false
  exact scan_reassemble (hit4) 13893552 (downCost.drop 28) 3 57921217 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 27) 2 44063116 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 26) 3 57921217 0 = false := by
  change scan (hit4) (13858101 :: downCost.drop 27) 3 57921217 0 = false
  exact scan_reassemble (hit4) 13858101 (downCost.drop 27) 3 57921217 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 26) 2 44126799 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 25) 3 57921217 0 = false := by
  change scan (hit4) (13794418 :: downCost.drop 26) 3 57921217 0 = false
  exact scan_reassemble (hit4) 13794418 (downCost.drop 26) 3 57921217 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 25) 2 44234245 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 24) 3 57921217 0 = false := by
  change scan (hit4) (13686972 :: downCost.drop 25) 3 57921217 0 = false
  exact scan_reassemble (hit4) 13686972 (downCost.drop 25) 3 57921217 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 24) 2 44298958 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 23) 3 57921217 0 = false := by
  change scan (hit4) (13622259 :: downCost.drop 24) 3 57921217 0 = false
  exact scan_reassemble (hit4) 13622259 (downCost.drop 24) 3 57921217 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 23) 2 44334335 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 22) 3 57921217 0 = false := by
  change scan (hit4) (13586882 :: downCost.drop 23) 3 57921217 0 = false
  exact scan_reassemble (hit4) 13586882 (downCost.drop 23) 3 57921217 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 22) 2 44411538 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 21) 3 57921217 0 = false := by
  change scan (hit4) (13509679 :: downCost.drop 22) 3 57921217 0 = false
  exact scan_reassemble (hit4) 13509679 (downCost.drop 22) 3 57921217 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 21) 2 44453532 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 20) 3 57921217 0 = false := by
  change scan (hit4) (13467685 :: downCost.drop 21) 3 57921217 0 = false
  exact scan_reassemble (hit4) 13467685 (downCost.drop 21) 3 57921217 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 20) 2 44544737 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 19) 3 57921217 0 = false := by
  change scan (hit4) (13376480 :: downCost.drop 20) 3 57921217 0 = false
  exact scan_reassemble (hit4) 13376480 (downCost.drop 20) 3 57921217 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 19) 2 44949309 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 18) 3 57921217 0 = false := by
  change scan (hit4) (12971908 :: downCost.drop 19) 3 57921217 0 = false
  exact scan_reassemble (hit4) 12971908 (downCost.drop 19) 3 57921217 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 18) 2 45092456 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 17) 3 57921217 0 = false := by
  change scan (hit4) (12828761 :: downCost.drop 18) 3 57921217 0 = false
  exact scan_reassemble (hit4) 12828761 (downCost.drop 18) 3 57921217 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 17) 2 45333187 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 16) 3 57921217 0 = false := by
  change scan (hit4) (12588030 :: downCost.drop 17) 3 57921217 0 = false
  exact scan_reassemble (hit4) 12588030 (downCost.drop 17) 3 57921217 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 16) 2 45420794 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 15) 3 57921217 0 = false := by
  change scan (hit4) (12500423 :: downCost.drop 16) 3 57921217 0 = false
  exact scan_reassemble (hit4) 12500423 (downCost.drop 16) 3 57921217 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 15) 2 45919058 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 14) 3 57921217 0 = false := by
  change scan (hit4) (12002159 :: downCost.drop 15) 3 57921217 0 = false
  exact scan_reassemble (hit4) 12002159 (downCost.drop 15) 3 57921217 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 14) 2 46031563 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 13) 3 57921217 0 = false := by
  change scan (hit4) (11889654 :: downCost.drop 14) 3 57921217 0 = false
  exact scan_reassemble (hit4) 11889654 (downCost.drop 14) 3 57921217 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 13) 2 46396928 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 12) 3 57921217 0 = false := by
  change scan (hit4) (11524289 :: downCost.drop 13) 3 57921217 0 = false
  exact scan_reassemble (hit4) 11524289 (downCost.drop 13) 3 57921217 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 12) 2 46806672 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 11) 3 57921217 0 = false := by
  change scan (hit4) (11114545 :: downCost.drop 12) 3 57921217 0 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 12) 3 57921217 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 12) 2 47106191 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 12) 1 35991646 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 11) 2 47106191 10815026 = false := by
  change scan (hit4) (11114545 :: downCost.drop 12) 2 47106191 10815026 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 12) 2 47106191 10815026
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 10) 3 57921217 0 = false := by
  change scan (hit4) (10815026 :: downCost.drop 11) 3 57921217 0 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 11) 3 57921217 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 12) 2 47597644 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 12) 1 36483099 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 11) 2 47597644 10323573 = false := by
  change scan (hit4) (11114545 :: downCost.drop 12) 2 47597644 10323573 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 12) 2 47597644 10323573
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 11) 1 36782618 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 10) 2 47597644 10323573 = false := by
  change scan (hit4) (10815026 :: downCost.drop 11) 2 47597644 10323573 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 11) 2 47597644 10323573
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 9) 3 57921217 0 = false := by
  change scan (hit4) (10323573 :: downCost.drop 10) 3 57921217 0 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 10) 3 57921217 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 12) 2 48142980 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 12) 1 37028435 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 11) 2 48142980 9778237 = false := by
  change scan (hit4) (11114545 :: downCost.drop 12) 2 48142980 9778237 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 12) 2 48142980 9778237
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 11) 1 37327954 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 10) 2 48142980 9778237 = false := by
  change scan (hit4) (10815026 :: downCost.drop 11) 2 48142980 9778237 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 11) 2 48142980 9778237
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 10) 1 37819407 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 9) 2 48142980 9778237 = false := by
  change scan (hit4) (10323573 :: downCost.drop 10) 2 48142980 9778237 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 10) 2 48142980 9778237
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 8) 3 57921217 0 = false := by
  change scan (hit4) (9778237 :: downCost.drop 9) 3 57921217 0 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 9) 3 57921217 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 12) 2 48337386 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 12) 1 37222841 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 11) 2 48337386 9583831 = false := by
  change scan (hit4) (11114545 :: downCost.drop 12) 2 48337386 9583831 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 12) 2 48337386 9583831
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 11) 1 37522360 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 10) 2 48337386 9583831 = false := by
  change scan (hit4) (10815026 :: downCost.drop 11) 2 48337386 9583831 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 11) 2 48337386 9583831
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 10) 1 38013813 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 9) 2 48337386 9583831 = false := by
  change scan (hit4) (10323573 :: downCost.drop 10) 2 48337386 9583831 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 10) 2 48337386 9583831
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 9) 1 38559149 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 8) 2 48337386 9583831 = false := by
  change scan (hit4) (9778237 :: downCost.drop 9) 2 48337386 9583831 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 9) 2 48337386 9583831
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 7) 3 57921217 0 = false := by
  change scan (hit4) (9583831 :: downCost.drop 8) 3 57921217 0 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 8) 3 57921217 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 12) 2 49410637 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 12) 1 38296092 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 11) 2 49410637 8510580 = false := by
  change scan (hit4) (11114545 :: downCost.drop 12) 2 49410637 8510580 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 12) 2 49410637 8510580
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 11) 1 38595611 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 10) 2 49410637 8510580 = false := by
  change scan (hit4) (10815026 :: downCost.drop 11) 2 49410637 8510580 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 11) 2 49410637 8510580
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 10) 1 39087064 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 9) 2 49410637 8510580 = false := by
  change scan (hit4) (10323573 :: downCost.drop 10) 2 49410637 8510580 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 10) 2 49410637 8510580
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 9) 1 39632400 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 8) 2 49410637 8510580 = false := by
  change scan (hit4) (9778237 :: downCost.drop 9) 2 49410637 8510580 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 9) 2 49410637 8510580
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 8) 1 39826806 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 7) 2 49410637 8510580 = false := by
  change scan (hit4) (9583831 :: downCost.drop 8) 2 49410637 8510580 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 8) 2 49410637 8510580
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 6) 3 57921217 0 = false := by
  change scan (hit4) (8510580 :: downCost.drop 7) 3 57921217 0 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 7) 3 57921217 0
    (by decide) (by decide) down4Chunk68 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 12) 2 49646573 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 12) 1 38532028 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 11) 2 49646573 8274644 = false := by
  change scan (hit4) (11114545 :: downCost.drop 12) 2 49646573 8274644 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 12) 2 49646573 8274644
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 11) 1 38831547 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 10) 2 49646573 8274644 = false := by
  change scan (hit4) (10815026 :: downCost.drop 11) 2 49646573 8274644 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 11) 2 49646573 8274644
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 10) 1 39323000 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 9) 2 49646573 8274644 = false := by
  change scan (hit4) (10323573 :: downCost.drop 10) 2 49646573 8274644 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 10) 2 49646573 8274644
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 9) 1 39868336 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 8) 2 49646573 8274644 = false := by
  change scan (hit4) (9778237 :: downCost.drop 9) 2 49646573 8274644 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 9) 2 49646573 8274644
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 8) 1 40062742 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 7) 2 49646573 8274644 = false := by
  change scan (hit4) (9583831 :: downCost.drop 8) 2 49646573 8274644 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 8) 2 49646573 8274644
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 7) 1 41135993 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 6) 2 49646573 8274644 = false := by
  change scan (hit4) (8510580 :: downCost.drop 7) 2 49646573 8274644 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 7) 2 49646573 8274644
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 5) 3 57921217 0 = false := by
  change scan (hit4) (8274644 :: downCost.drop 6) 3 57921217 0 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 6) 3 57921217 0
    (by decide) (by decide) down4Chunk80 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 12) 2 50140950 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 12) 1 39026405 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 11) 2 50140950 7780267 = false := by
  change scan (hit4) (11114545 :: downCost.drop 12) 2 50140950 7780267 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 12) 2 50140950 7780267
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 11) 1 39325924 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 10) 2 50140950 7780267 = false := by
  change scan (hit4) (10815026 :: downCost.drop 11) 2 50140950 7780267 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 11) 2 50140950 7780267
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 10) 1 39817377 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 9) 2 50140950 7780267 = false := by
  change scan (hit4) (10323573 :: downCost.drop 10) 2 50140950 7780267 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 10) 2 50140950 7780267
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 9) 1 40362713 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 8) 2 50140950 7780267 = false := by
  change scan (hit4) (9778237 :: downCost.drop 9) 2 50140950 7780267 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 9) 2 50140950 7780267
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 8) 1 40557119 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 7) 2 50140950 7780267 = false := by
  change scan (hit4) (9583831 :: downCost.drop 8) 2 50140950 7780267 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 8) 2 50140950 7780267
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 7) 1 41630370 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 6) 2 50140950 7780267 = false := by
  change scan (hit4) (8510580 :: downCost.drop 7) 2 50140950 7780267 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 7) 2 50140950 7780267
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 6) 1 41866306 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 5) 2 50140950 7780267 = false := by
  change scan (hit4) (8274644 :: downCost.drop 6) 2 50140950 7780267 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 6) 2 50140950 7780267
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 4) 3 57921217 0 = false := by
  change scan (hit4) (7780267 :: downCost.drop 5) 3 57921217 0 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 5) 3 57921217 0
    (by decide) (by decide) down4Chunk94 down4Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 12) 2 50399703 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 12) 1 39285158 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 11) 2 50399703 7521514 = false := by
  change scan (hit4) (11114545 :: downCost.drop 12) 2 50399703 7521514 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 12) 2 50399703 7521514
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 11) 1 39584677 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 10) 2 50399703 7521514 = false := by
  change scan (hit4) (10815026 :: downCost.drop 11) 2 50399703 7521514 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 11) 2 50399703 7521514
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 10) 1 40076130 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 9) 2 50399703 7521514 = false := by
  change scan (hit4) (10323573 :: downCost.drop 10) 2 50399703 7521514 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 10) 2 50399703 7521514
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 9) 1 40621466 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 8) 2 50399703 7521514 = false := by
  change scan (hit4) (9778237 :: downCost.drop 9) 2 50399703 7521514 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 9) 2 50399703 7521514
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 8) 1 40815872 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 7) 2 50399703 7521514 = false := by
  change scan (hit4) (9583831 :: downCost.drop 8) 2 50399703 7521514 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 8) 2 50399703 7521514
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan (hit4) (downCost.drop 7) 1 41889123 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan (hit4) (downCost.drop 6) 2 50399703 7521514 = false := by
  change scan (hit4) (8510580 :: downCost.drop 7) 2 50399703 7521514 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 7) 2 50399703 7521514
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan (hit4) (downCost.drop 6) 1 42125059 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan (hit4) (downCost.drop 5) 2 50399703 7521514 = false := by
  change scan (hit4) (8274644 :: downCost.drop 6) 2 50399703 7521514 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 6) 2 50399703 7521514
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan (hit4) (downCost.drop 5) 1 42619436 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan (hit4) (downCost.drop 4) 2 50399703 7521514 = false := by
  change scan (hit4) (7780267 :: downCost.drop 5) 2 50399703 7521514 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 5) 2 50399703 7521514
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk128 : scan (hit4) (downCost.drop 3) 3 57921217 0 = false := by
  change scan (hit4) (7521514 :: downCost.drop 4) 3 57921217 0 = false
  exact scan_reassemble (hit4) 7521514 (downCost.drop 4) 3 57921217 0
    (by decide) (by decide) down4Chunk110 down4Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk129 : scan (hit4) (downCost.drop 12) 2 52124204 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk130 : scan (hit4) (downCost.drop 12) 1 41009659 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk131 : scan (hit4) (downCost.drop 11) 2 52124204 5797013 = false := by
  change scan (hit4) (11114545 :: downCost.drop 12) 2 52124204 5797013 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 12) 2 52124204 5797013
    (by decide) (by decide) down4Chunk129 down4Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk132 : scan (hit4) (downCost.drop 11) 1 41309178 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk133 : scan (hit4) (downCost.drop 10) 2 52124204 5797013 = false := by
  change scan (hit4) (10815026 :: downCost.drop 11) 2 52124204 5797013 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 11) 2 52124204 5797013
    (by decide) (by decide) down4Chunk131 down4Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk134 : scan (hit4) (downCost.drop 10) 1 41800631 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk135 : scan (hit4) (downCost.drop 9) 2 52124204 5797013 = false := by
  change scan (hit4) (10323573 :: downCost.drop 10) 2 52124204 5797013 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 10) 2 52124204 5797013
    (by decide) (by decide) down4Chunk133 down4Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk136 : scan (hit4) (downCost.drop 9) 1 42345967 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk137 : scan (hit4) (downCost.drop 8) 2 52124204 5797013 = false := by
  change scan (hit4) (9778237 :: downCost.drop 9) 2 52124204 5797013 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 9) 2 52124204 5797013
    (by decide) (by decide) down4Chunk135 down4Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk138 : scan (hit4) (downCost.drop 8) 1 42540373 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk139 : scan (hit4) (downCost.drop 7) 2 52124204 5797013 = false := by
  change scan (hit4) (9583831 :: downCost.drop 8) 2 52124204 5797013 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 8) 2 52124204 5797013
    (by decide) (by decide) down4Chunk137 down4Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk140 : scan (hit4) (downCost.drop 7) 1 43613624 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk141 : scan (hit4) (downCost.drop 6) 2 52124204 5797013 = false := by
  change scan (hit4) (8510580 :: downCost.drop 7) 2 52124204 5797013 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 7) 2 52124204 5797013
    (by decide) (by decide) down4Chunk139 down4Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk142 : scan (hit4) (downCost.drop 6) 1 43849560 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk143 : scan (hit4) (downCost.drop 5) 2 52124204 5797013 = false := by
  change scan (hit4) (8274644 :: downCost.drop 6) 2 52124204 5797013 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 6) 2 52124204 5797013
    (by decide) (by decide) down4Chunk141 down4Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk144 : scan (hit4) (downCost.drop 5) 1 44343937 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk145 : scan (hit4) (downCost.drop 4) 2 52124204 5797013 = false := by
  change scan (hit4) (7780267 :: downCost.drop 5) 2 52124204 5797013 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 5) 2 52124204 5797013
    (by decide) (by decide) down4Chunk143 down4Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk146 : scan (hit4) (downCost.drop 4) 1 44602690 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk147 : scan (hit4) (downCost.drop 3) 2 52124204 5797013 = false := by
  change scan (hit4) (7521514 :: downCost.drop 4) 2 52124204 5797013 = false
  exact scan_reassemble (hit4) 7521514 (downCost.drop 4) 2 52124204 5797013
    (by decide) (by decide) down4Chunk145 down4Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk148 : scan (hit4) (downCost.drop 2) 3 57921217 0 = false := by
  change scan (hit4) (5797013 :: downCost.drop 3) 3 57921217 0 = false
  exact scan_reassemble (hit4) 5797013 (downCost.drop 3) 3 57921217 0
    (by decide) (by decide) down4Chunk128 down4Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk149 : scan (hit4) (downCost.drop 12) 2 54169429 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk150 : scan (hit4) (downCost.drop 12) 1 43054884 14866333 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk151 : scan (hit4) (downCost.drop 11) 2 54169429 3751788 = false := by
  change scan (hit4) (11114545 :: downCost.drop 12) 2 54169429 3751788 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 12) 2 54169429 3751788
    (by decide) (by decide) down4Chunk149 down4Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk152 : scan (hit4) (downCost.drop 11) 1 43354403 14566814 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk153 : scan (hit4) (downCost.drop 10) 2 54169429 3751788 = false := by
  change scan (hit4) (10815026 :: downCost.drop 11) 2 54169429 3751788 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 11) 2 54169429 3751788
    (by decide) (by decide) down4Chunk151 down4Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk154 : scan (hit4) (downCost.drop 10) 1 43845856 14075361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk155 : scan (hit4) (downCost.drop 9) 2 54169429 3751788 = false := by
  change scan (hit4) (10323573 :: downCost.drop 10) 2 54169429 3751788 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 10) 2 54169429 3751788
    (by decide) (by decide) down4Chunk153 down4Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk156 : scan (hit4) (downCost.drop 9) 1 44391192 13530025 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk157 : scan (hit4) (downCost.drop 8) 2 54169429 3751788 = false := by
  change scan (hit4) (9778237 :: downCost.drop 9) 2 54169429 3751788 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 9) 2 54169429 3751788
    (by decide) (by decide) down4Chunk155 down4Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk158 : scan (hit4) (downCost.drop 8) 1 44585598 13335619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk159 : scan (hit4) (downCost.drop 7) 2 54169429 3751788 = false := by
  change scan (hit4) (9583831 :: downCost.drop 8) 2 54169429 3751788 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 8) 2 54169429 3751788
    (by decide) (by decide) down4Chunk157 down4Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk160 : scan (hit4) (downCost.drop 7) 1 45658849 12262368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk161 : scan (hit4) (downCost.drop 6) 2 54169429 3751788 = false := by
  change scan (hit4) (8510580 :: downCost.drop 7) 2 54169429 3751788 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 7) 2 54169429 3751788
    (by decide) (by decide) down4Chunk159 down4Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk162 : scan (hit4) (downCost.drop 6) 1 45894785 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk163 : scan (hit4) (downCost.drop 5) 2 54169429 3751788 = false := by
  change scan (hit4) (8274644 :: downCost.drop 6) 2 54169429 3751788 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 6) 2 54169429 3751788
    (by decide) (by decide) down4Chunk161 down4Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk164 : scan (hit4) (downCost.drop 5) 1 46389162 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk165 : scan (hit4) (downCost.drop 4) 2 54169429 3751788 = false := by
  change scan (hit4) (7780267 :: downCost.drop 5) 2 54169429 3751788 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 5) 2 54169429 3751788
    (by decide) (by decide) down4Chunk163 down4Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk166 : scan (hit4) (downCost.drop 4) 1 46647915 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk167 : scan (hit4) (downCost.drop 3) 2 54169429 3751788 = false := by
  change scan (hit4) (7521514 :: downCost.drop 4) 2 54169429 3751788 = false
  exact scan_reassemble (hit4) 7521514 (downCost.drop 4) 2 54169429 3751788
    (by decide) (by decide) down4Chunk165 down4Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk168 : scan (hit4) (downCost.drop 3) 1 48372416 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk169 : scan (hit4) (downCost.drop 2) 2 54169429 3751788 = false := by
  change scan (hit4) (5797013 :: downCost.drop 3) 2 54169429 3751788 = false
  exact scan_reassemble (hit4) 5797013 (downCost.drop 3) 2 54169429 3751788
    (by decide) (by decide) down4Chunk167 down4Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk170 : scan (hit4) (downCost.drop 1) 3 57921217 0 = false := by
  change scan (hit4) (3751788 :: downCost.drop 2) 3 57921217 0 = false
  exact scan_reassemble (hit4) 3751788 (downCost.drop 2) 3 57921217 0
    (by decide) (by decide) down4Chunk148 down4Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk171 : scan (hit4) (downCost.drop 12) 2 54928864 2992353 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk172 : scan (hit4) (downCost.drop 12) 1 43814319 14106898 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk173 : scan (hit4) (downCost.drop 11) 2 54928864 2992353 = false := by
  change scan (hit4) (11114545 :: downCost.drop 12) 2 54928864 2992353 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 12) 2 54928864 2992353
    (by decide) (by decide) down4Chunk171 down4Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk174 : scan (hit4) (downCost.drop 11) 1 44113838 13807379 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk175 : scan (hit4) (downCost.drop 10) 2 54928864 2992353 = false := by
  change scan (hit4) (10815026 :: downCost.drop 11) 2 54928864 2992353 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 11) 2 54928864 2992353
    (by decide) (by decide) down4Chunk173 down4Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk176 : scan (hit4) (downCost.drop 10) 1 44605291 13315926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk177 : scan (hit4) (downCost.drop 9) 2 54928864 2992353 = false := by
  change scan (hit4) (10323573 :: downCost.drop 10) 2 54928864 2992353 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 10) 2 54928864 2992353
    (by decide) (by decide) down4Chunk175 down4Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk178 : scan (hit4) (downCost.drop 9) 1 45150627 12770590 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk179 : scan (hit4) (downCost.drop 8) 2 54928864 2992353 = false := by
  change scan (hit4) (9778237 :: downCost.drop 9) 2 54928864 2992353 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 9) 2 54928864 2992353
    (by decide) (by decide) down4Chunk177 down4Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk180 : scan (hit4) (downCost.drop 8) 1 45345033 12576184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk181 : scan (hit4) (downCost.drop 7) 2 54928864 2992353 = false := by
  change scan (hit4) (9583831 :: downCost.drop 8) 2 54928864 2992353 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 8) 2 54928864 2992353
    (by decide) (by decide) down4Chunk179 down4Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk182 : scan (hit4) (downCost.drop 7) 1 46418284 11502933 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk183 : scan (hit4) (downCost.drop 6) 2 54928864 2992353 = false := by
  change scan (hit4) (8510580 :: downCost.drop 7) 2 54928864 2992353 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 7) 2 54928864 2992353
    (by decide) (by decide) down4Chunk181 down4Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk184 : scan (hit4) (downCost.drop 6) 1 46654220 11266997 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk185 : scan (hit4) (downCost.drop 5) 2 54928864 2992353 = false := by
  change scan (hit4) (8274644 :: downCost.drop 6) 2 54928864 2992353 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 6) 2 54928864 2992353
    (by decide) (by decide) down4Chunk183 down4Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk186 : scan (hit4) (downCost.drop 5) 1 47148597 10772620 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk187 : scan (hit4) (downCost.drop 4) 2 54928864 2992353 = false := by
  change scan (hit4) (7780267 :: downCost.drop 5) 2 54928864 2992353 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 5) 2 54928864 2992353
    (by decide) (by decide) down4Chunk185 down4Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk188 : scan (hit4) (downCost.drop 4) 1 47407350 10513867 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk189 : scan (hit4) (downCost.drop 3) 2 54928864 2992353 = false := by
  change scan (hit4) (7521514 :: downCost.drop 4) 2 54928864 2992353 = false
  exact scan_reassemble (hit4) 7521514 (downCost.drop 4) 2 54928864 2992353
    (by decide) (by decide) down4Chunk187 down4Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk190 : scan (hit4) (downCost.drop 3) 1 49131851 8789366 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk191 : scan (hit4) (downCost.drop 2) 2 54928864 2992353 = false := by
  change scan (hit4) (5797013 :: downCost.drop 3) 2 54928864 2992353 = false
  exact scan_reassemble (hit4) 5797013 (downCost.drop 3) 2 54928864 2992353
    (by decide) (by decide) down4Chunk189 down4Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk192 : scan (hit4) (downCost.drop 2) 1 51177076 6744141 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk193 : scan (hit4) (downCost.drop 1) 2 54928864 2992353 = false := by
  change scan (hit4) (3751788 :: downCost.drop 2) 2 54928864 2992353 = false
  exact scan_reassemble (hit4) 3751788 (downCost.drop 2) 2 54928864 2992353
    (by decide) (by decide) down4Chunk191 down4Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 57921217 0 = false := by
  change scan (hit4) (2992353 :: downCost.drop 1) 3 57921217 0 = false
  exact scan_reassemble (hit4) 2992353 (downCost.drop 1) 3 57921217 0
    (by decide) (by decide) down4Chunk170 down4Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 142718561 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 142718561 78164763 3 4 12541154 20243546 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([2992353,3751788,5797013] : List ℕ).toFinset downCost.toFinset 3 5797013 12541154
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1.H1 := SparseExchangePoints.answer
