import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 144494007+76389317 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 20118369 then (if q < 15973763 then (if q < 14183142 then (if q < 13335063 then (if q < 12969294 then (if q < 12739214 then (if q < 12661636 then (if q < 12594696 then (if q < 12560245 then (q == 12550900) else (if q < 12576994 then (q == 12560245) else (q == 12576994))) else (if q < 12644887 then (q == 12594696) else (if q < 12647360 then (q == 12644887) else (q == 12647360)))) else (if q < 12709526 then (if q < 12665499 then (q == 12661636) else (if q < 12686548 then (q == 12665499) else (q == 12686548))) else (if q < 12725880 then (q == 12709526) else (if q < 12739088 then (q == 12725880) else (q == 12739088))))) else (if q < 12873348 then (if q < 12769786 then (if q < 12752360 then (q == 12739214) else (if q < 12755837 then (q == 12752360) else (q == 12755837))) else (if q < 12843786 then (q == 12769786) else (if q < 12860817 then (q == 12843786) else (q == 12860817)))) else (if q < 12890097 then (if q < 12877566 then (q == 12873348) else (if q < 12881429 then (q == 12877566) else (q == 12881429))) else (if q < 12904046 then (if q < 12890774 then (q == 12890097) else (q == 12890774)) else (if q < 12931620 then (q == 12904046) else (q == 12931620)))))) else (if q < 13170754 then (if q < 13056409 then (if q < 13012523 then (if q < 12975416 then (q == 12969294) else (if q < 12995774 then (q == 12975416) else (q == 12995774))) else (if q < 13039660 then (q == 13012523) else (if q < 13048438 then (q == 13039660) else (q == 13048438)))) else (if q < 13108639 then (if q < 13082505 then (q == 13056409) else (if q < 13082889 then (q == 13082505) else (q == 13082889))) else (if q < 13133080 then (q == 13108639) else (if q < 13160083 then (q == 13133080) else (q == 13160083))))) else (if q < 13210707 then (if q < 13186792 then (if q < 13172843 then (q == 13170754) else (if q < 13176832 then (q == 13172843) else (q == 13176832))) else (if q < 13191346 then (q == 13186792) else (if q < 13193958 then (q == 13191346) else (q == 13193958)))) else (if q < 13298435 then (if q < 13233103 then (q == 13210707) else (if q < 13282397 then (q == 13233103) else (q == 13282397))) else (if q < 13322440 then (if q < 13299823 then (q == 13298435) else (q == 13299823)) else (if q < 13326303 then (q == 13322440) else (q == 13326303))))))) else (if q < 13760058 then (if q < 13501283 then (if q < 13436695 then (if q < 13395323 then (if q < 13342657 then (q == 13335063) else (if q < 13365635 then (q == 13342657) else (q == 13365635))) else (if q < 13422419 then (q == 13395323) else (if q < 13434083 then (q == 13422419) else (q == 13434083)))) else (if q < 13486749 then (if q < 13439168 then (q == 13436695) else (if q < 13473415 then (q == 13439168) else (q == 13473415))) else (if q < 13489359 then (q == 13486749) else (if q < 13499895 then (q == 13489359) else (q == 13499895))))) else (if q < 13631576 then (if q < 13608372 then (if q < 13517321 then (q == 13501283) else (if q < 13533675 then (q == 13517321) else (q == 13533675))) else (if q < 13625403 then (q == 13608372) else (if q < 13627713 then (q == 13625403) else (q == 13627713)))) else (if q < 13716829 then (if q < 13642152 then (q == 13631576) else (if q < 13668632 then (q == 13642152) else (q == 13668632))) else (if q < 13743309 then (if q < 13721914 then (q == 13716829) else (q == 13721914)) else (if q < 13746853 then (q == 13743309) else (q == 13746853)))))) else (if q < 13955932 then (if q < 13832941 then (if q < 13777089 then (if q < 13764748 then (q == 13760058) else (if q < 13767224 then (q == 13764748) else (q == 13767224))) else (if q < 13782174 then (q == 13777089) else (if q < 13806556 then (q == 13782174) else (q == 13806556)))) else (if q < 13916434 then (if q < 13856174 then (q == 13832941) else (if q < 13866816 then (q == 13856174) else (q == 13866816))) else (if q < 13921833 then (if q < 13918289 then (q == 13916434) else (q == 13918289)) else (if q < 13941493 then (q == 13921833) else (q == 13941493))))) else (if q < 14090192 then (if q < 14008162 then (if q < 13958242 then (q == 13955932) else (if q < 13978549 then (q == 13958242) else (q == 13978549))) else (if q < 14024911 then (q == 14008162) else (if q < 14049970 then (q == 14024911) else (q == 14049970)))) else (if q < 14109553 then (if q < 14092804 then (q == 14090192) else (if q < 14095277 then (q == 14092804) else (q == 14095277))) else (if q < 14142858 then (if q < 14110230 then (q == 14109553) else (q == 14110230)) else (if q < 14145468 then (q == 14142858) else (q == 14145468)))))))) else (if q < 15053103 then (if q < 14614351 then (if q < 14389687 then (if q < 14308734 then (if q < 14244490 then (if q < 14184230 then (q == 14183142) else (if q < 14199180 then (q == 14184230) else (q == 14199180))) else (if q < 14251335 then (q == 14244490) else (if q < 14283822 then (q == 14251335) else (q == 14283822)))) else (if q < 14338691 then (if q < 14325483 then (q == 14308734) else (if q < 14334828 then (q == 14325483) else (q == 14334828))) else (if q < 14372938 then (q == 14338691) else (if q < 14378023 then (q == 14372938) else (q == 14378023))))) else (if q < 14512283 then (if q < 14423333 then (if q < 14392299 then (q == 14389687) else (if q < 14416167 then (q == 14392299) else (q == 14416167))) else (if q < 14467360 then (q == 14423333) else (if q < 14477045 then (q == 14467360) else (q == 14477045)))) else (if q < 14527620 then (if q < 14513671 then (q == 14512283) else (if q < 14527236 then (q == 14513671) else (q == 14527236))) else (if q < 14543985 then (if q < 14529709 then (q == 14527620) else (q == 14529709)) else (if q < 14608229 then (q == 14543985) else (q == 14608229)))))) else (if q < 14857088 then (if q < 14706079 then (if q < 14639263 then (if q < 14620760 then (q == 14614351) else (if q < 14634709 then (q == 14620760) else (q == 14634709))) else (if q < 14652025 then (q == 14639263) else (if q < 14681020 then (q == 14652025) else (q == 14681020)))) else (if q < 14770357 then (if q < 14722828 then (q == 14706079) else (if q < 14755697 then (q == 14722828) else (q == 14755697))) else (if q < 14809689 then (if q < 14772446 then (q == 14770357) else (q == 14772446)) else (if q < 14840339 then (q == 14809689) else (q == 14840339))))) else (if q < 14938758 then (if q < 14922009 then (if q < 14857765 then (q == 14857088) else (if q < 14921332 then (q == 14857765) else (q == 14921332))) else (if q < 14930677 then (q == 14922009) else (if q < 14934666 then (q == 14930677) else (q == 14934666)))) else (if q < 14965238 then (if q < 14944626 then (q == 14938758) else (if q < 14961375 then (q == 14944626) else (q == 14961375))) else (if q < 14990937 then (if q < 14981592 then (q == 14965238) else (q == 14981592)) else (if q < 15015429 then (q == 14990937) else (q == 15015429))))))) else (if q < 15517892 then (if q < 15275155 then (if q < 15140218 then (if q < 15075630 then (if q < 15056269 then (q == 15053103) else (if q < 15073018 then (q == 15056269) else (q == 15073018))) else (if q < 15123469 then (q == 15075630) else (if q < 15139834 then (q == 15123469) else (q == 15139834)))) else (if q < 15217412 then (if q < 15164746 then (q == 15140218) else (if q < 15200094 then (q == 15164746) else (q == 15200094))) else (if q < 15225006 then (q == 15217412) else (if q < 15264338 then (q == 15225006) else (q == 15264338))))) else (if q < 15389410 then (if q < 15366206 then (if q < 15277672 then (q == 15275155) else (if q < 15355764 then (q == 15277672) else (q == 15355764))) else (if q < 15382244 then (q == 15366206) else (if q < 15383632 then (q == 15382244) else (q == 15383632)))) else (if q < 15416024 then (if q < 15399986 then (q == 15389410) else (if q < 15406159 then (q == 15399986) else (q == 15406159))) else (if q < 15428555 then (if q < 15426466 then (q == 15416024) else (q == 15426466)) else (if q < 15479748 then (q == 15428555) else (q == 15479748)))))) else (if q < 15782745 then (if q < 15647097 then (if q < 15590775 then (if q < 15540008 then (q == 15517892) else (if q < 15557224 then (q == 15540008) else (q == 15557224))) else (if q < 15594867 then (q == 15590775) else (if q < 15617484 then (q == 15594867) else (q == 15617484)))) else (if q < 15725961 then (if q < 15688905 then (q == 15647097) else (if q < 15709212 then (q == 15688905) else (q == 15709212))) else (if q < 15731739 then (if q < 15729127 then (q == 15725961) else (q == 15729127)) else (if q < 15749165 then (q == 15731739) else (q == 15749165))))) else (if q < 15837604 then (if q < 15820855 then (if q < 15800638 then (q == 15782745) else (if q < 15804182 then (q == 15800638) else (q == 15804182))) else (if q < 15822077 then (q == 15820855) else (if q < 15823165 then (q == 15822077) else (q == 15823165)))) else (if q < 15883425 then (if q < 15860898 then (q == 15837604) else (if q < 15873521 then (q == 15860898) else (q == 15873521))) else (if q < 15957014 then (if q < 15890270 then (q == 15883425) else (q == 15890270)) else (if q < 15972541 then (q == 15957014) else (q == 15972541))))))))) else (if q < 17921413 then (if q < 16847477 then (if q < 16392543 then (if q < 16147521 then (if q < 16027817 then (if q < 15991902 then (if q < 15975153 then (q == 15973763) else (if q < 15977626 then (q == 15975153) else (q == 15977626))) else (if q < 16011873 then (q == 15991902) else (if q < 16025207 then (q == 16011873) else (q == 16025207)))) else (if q < 16065491 then (if q < 16039741 then (q == 16027817) else (if q < 16062268 then (q == 16039741) else (q == 16062268))) else (if q < 16099942 then (q == 16065491) else (if q < 16135857 then (q == 16099942) else (q == 16135857))))) else (if q < 16251628 then (if q < 16166171 then (if q < 16150133 then (q == 16147521) else (if q < 16152606 then (q == 16150133) else (q == 16152606))) else (if q < 16174001 then (q == 16166171) else (if q < 16234879 then (q == 16174001) else (q == 16234879)))) else (if q < 16305682 then (if q < 16287543 then (q == 16251628) else (if q < 16301819 then (q == 16287543) else (q == 16301819))) else (if q < 16366063 then (if q < 16345014 then (q == 16305682) else (q == 16345014)) else (if q < 16378594 then (q == 16366063) else (q == 16378594)))))) else (if q < 16569612 then (if q < 16460291 then (if q < 16409292 then (if q < 16394632 then (q == 16392543) else (if q < 16396020 then (q == 16394632) else (q == 16396020))) else (if q < 16438854 then (q == 16409292) else (if q < 16456747 then (q == 16438854) else (q == 16456747)))) else (if q < 16480662 then (if q < 16473496 then (q == 16460291) else (if q < 16479274 then (q == 16473496) else (q == 16479274))) else (if q < 16530280 then (if q < 16496700 then (q == 16480662) else (q == 16496700)) else (if q < 16534374 then (q == 16530280) else (q == 16534374))))) else (if q < 16721600 then (if q < 16648011 then (if q < 16587751 then (q == 16569612) else (if q < 16629872 then (q == 16587751) else (q == 16629872))) else (if q < 16692038 then (q == 16648011) else (if q < 16696592 then (q == 16692038) else (q == 16696592)))) else (if q < 16738349 then (if q < 16722688 then (q == 16721600) else (if q < 16723072 then (q == 16722688) else (q == 16723072))) else (if q < 16803681 then (if q < 16739437 then (q == 16738349) else (q == 16739437)) else (if q < 16813026 then (q == 16803681) else (q == 16813026))))))) else (if q < 17404931 then (if q < 17065401 then (if q < 17005141 then (if q < 16897668 then (if q < 16863941 then (q == 16847477) else (if q < 16873286 then (q == 16863941) else (q == 16873286))) else (if q < 16907737 then (q == 16897668) else (if q < 16957928 then (q == 16907737) else (q == 16957928)))) else (if q < 17022567 then (if q < 17005818 then (q == 17005141) else (if q < 17022172 then (q == 17005818) else (q == 17022172))) else (if q < 17038921 then (q == 17022567) else (if q < 17052129 then (q == 17038921) else (q == 17052129))))) else (if q < 17190483 then (if q < 17156827 then (if q < 17113598 then (q == 17065401) else (if q < 17140078 then (q == 17113598) else (q == 17140078))) else (if q < 17173858 then (q == 17156827) else (if q < 17186389 then (q == 17173858) else (q == 17186389)))) else (if q < 17308815 then (if q < 17248555 then (q == 17190483) else (if q < 17282335 then (q == 17248555) else (q == 17282335))) else (if q < 17352701 then (if q < 17348147 then (q == 17308815) else (q == 17348147)) else (if q < 17395546 then (q == 17352701) else (q == 17395546)))))) else (if q < 17614088 then (if q < 17473124 then (if q < 17446739 then (if q < 17421680 then (q == 17404931) else (if q < 17439573 then (q == 17421680) else (q == 17439573))) else (if q < 17459790 then (q == 17446739) else (if q < 17469135 then (q == 17459790) else (q == 17469135)))) else (if q < 17499833 then (if q < 17483795 then (q == 17473124) else (if q < 17485884 then (q == 17483795) else (q == 17485884))) else (if q < 17595438 then (if q < 17506999 then (q == 17499833) else (q == 17506999)) else (if q < 17611476 then (q == 17595438) else (q == 17611476))))) else (if q < 17769707 then (if q < 17704426 then (if q < 17648104 then (q == 17614088) else (if q < 17678676 then (q == 17648104) else (q == 17678676))) else (if q < 17735460 then (q == 17704426) else (if q < 17749736 then (q == 17735460) else (q == 17749736)))) else (if q < 17812936 then (if q < 17786456 then (q == 17769707) else (if q < 17789068 then (q == 17786456) else (q == 17789068))) else (if q < 17878184 then (if q < 17873814 then (q == 17812936) else (q == 17873814)) else (if q < 17904664 then (q == 17878184) else (q == 17904664)))))))) else (if q < 18921270 then (if q < 18361623 then (if q < 18077789 then (if q < 18017529 then (if q < 17940754 then (if q < 17924005 then (q == 17921413) else (if q < 17938444 then (q == 17924005) else (q == 17938444))) else (if q < 17944617 then (q == 17940754) else (if q < 17982291 then (q == 17944617) else (q == 17982291)))) else (if q < 18032482 then (if q < 18018206 then (q == 18017529) else (if q < 18029870 then (q == 18018206) else (q == 18029870))) else (if q < 18034955 then (q == 18032482) else (if q < 18056350 then (q == 18034955) else (q == 18056350))))) else (if q < 18231330 then (if q < 18119597 then (if q < 18095682 then (q == 18077789) else (if q < 18102848 then (q == 18095682) else (q == 18102848))) else (if q < 18152466 then (q == 18119597) else (if q < 18169215 then (q == 18152466) else (q == 18169215)))) else (if q < 18292208 then (if q < 18254534 then (q == 18231330) else (if q < 18260943 then (q == 18254534) else (q == 18260943))) else (if q < 18345585 then (if q < 18321203 then (q == 18292208) else (q == 18321203)) else (if q < 18360535 then (q == 18345585) else (q == 18360535)))))) else (if q < 18685979 then (if q < 18497271 then (if q < 18449872 then (if q < 18363011 then (q == 18361623) else (if q < 18405845 then (q == 18363011) else (q == 18405845))) else (if q < 18451961 then (q == 18449872) else (if q < 18496183 then (q == 18451961) else (q == 18496183)))) else (if q < 18561515 then (if q < 18512221 then (q == 18497271) else (if q < 18536603 then (q == 18512221) else (q == 18536603))) else (if q < 18621775 then (if q < 18596863 then (q == 18561515) else (q == 18596863)) else (if q < 18638400 then (q == 18621775) else (q == 18638400))))) else (if q < 18780401 then (if q < 18705340 then (if q < 18688591 then (q == 18685979) else (if q < 18691064 then (q == 18688591) else (q == 18691064))) else (if q < 18729826 then (q == 18705340) else (if q < 18780017 then (q == 18729826) else (q == 18780017)))) else (if q < 18840277 then (if q < 18790086 then (q == 18780401) else (if q < 18825324 then (q == 18790086) else (q == 18825324))) else (if q < 18904521 then (if q < 18887490 then (q == 18840277) else (q == 18887490)) else (if q < 18917052 then (q == 18904521) else (q == 18917052))))))) else (if q < 19462260 then (if q < 19217624 then (if q < 19068738 then (if q < 18948317 then (if q < 18933801 then (q == 18921270) else (if q < 18947750 then (q == 18933801) else (q == 18947750))) else (if q < 18965066 then (q == 18948317) else (if q < 19019120 then (q == 18965066) else (q == 19019120)))) else (if q < 19122730 then (if q < 19105981 then (q == 19068738) else (if q < 19108070 then (q == 19105981) else (q == 19108070))) else (if q < 19153380 then (q == 19122730) else (if q < 19197407 then (q == 19153380) else (q == 19197407))))) else (if q < 19369310 then (if q < 19243718 then (if q < 19234373 then (q == 19217624) else (if q < 19235050 then (q == 19234373) else (q == 19235050))) else (if q < 19257667 then (q == 19243718) else (if q < 19366144 then (q == 19257667) else (q == 19366144)))) else (if q < 19388671 then (if q < 19371922 then (q == 19369310) else (if q < 19385935 then (q == 19371922) else (q == 19385935))) else (if q < 19436510 then (if q < 19436126 then (q == 19388671) else (q == 19436126)) else (if q < 19452875 then (q == 19436510) else (q == 19452875)))))) else (if q < 19792789 then (if q < 19652056 then (if q < 19530453 then (if q < 19477787 then (q == 19462260) else (if q < 19517119 then (q == 19477787) else (q == 19517119))) else (if q < 19543599 then (q == 19530453) else (if q < 19577379 then (q == 19543599) else (q == 19577379)))) else (if q < 19679247 then (if q < 19668805 then (q == 19652056) else (if q < 19671417 then (q == 19668805) else (q == 19671417))) else (if q < 19702451 then (if q < 19695285 then (q == 19679247) else (q == 19695285)) else (if q < 19740125 then (q == 19702451) else (q == 19740125))))) else (if q < 19961993 then (if q < 19899878 then (if q < 19853516 then (q == 19792789) else (if q < 19870265 then (q == 19853516) else (q == 19870265))) else (if q < 19931143 then (q == 19899878) else (if q < 19960138 then (q == 19931143) else (q == 19960138)))) else (if q < 20001946 then (if q < 19984520 then (q == 19961993) else (if q < 19985197 then (q == 19984520) else (q == 19985197))) else (if q < 20044780 then (if q < 20022253 then (q == 20001946) else (q == 20022253)) else (if q < 20113679 then (q == 20044780) else (q == 20113679)))))))))) else (if q < 26253499 then (if q < 22673576 then (if q < 21274953 then (if q < 20679104 then (if q < 20378532 then (if q < 20209795 then (if q < 20135118 then (if q < 20119457 then (q == 20118369) else (if q < 20133896 then (q == 20119457) else (q == 20133896))) else (if q < 20136206 then (q == 20135118) else (if q < 20186562 then (q == 20136206) else (q == 20186562)))) else (if q < 20288194 then (if q < 20227934 then (q == 20209795) else (if q < 20270055 then (q == 20227934) else (q == 20270055))) else (if q < 20324914 then (q == 20288194) else (if q < 20327526 then (q == 20324914) else (q == 20327526))))) else (if q < 20479212 then (if q < 20418952 then (if q < 20396234 then (q == 20378532) else (if q < 20412983 then (q == 20396234) else (q == 20412983))) else (if q < 20448898 then (q == 20418952) else (if q < 20463174 then (q == 20448898) else (q == 20463174)))) else (if q < 20555987 then (if q < 20487660 then (q == 20479212) else (if q < 20547920 then (q == 20487660) else (q == 20547920))) else (if q < 20645324 then (if q < 20587252 then (q == 20555987) else (q == 20587252)) else (if q < 20658055 then (q == 20645324) else (q == 20658055)))))) else (if q < 20900792 then (if q < 20792315 then (if q < 20705584 then (if q < 20691635 then (q == 20679104) else (if q < 20695729 then (q == 20691635) else (q == 20695729))) else (if q < 20707673 then (q == 20705584) else (if q < 20769788 then (q == 20707673) else (q == 20769788)))) else (if q < 20847415 then (if q < 20829989 then (q == 20792315) else (if q < 20830666 then (q == 20829989) else (q == 20830666))) else (if q < 20882653 then (if q < 20865904 then (q == 20847415) else (q == 20865904)) else (if q < 20884043 then (q == 20882653) else (q == 20884043))))) else (if q < 21075061 then (if q < 21005079 then (if q < 20974381 then (q == 20900792) else (if q < 20988330 then (q == 20974381) else (q == 20988330))) else (if q < 21034641 then (q == 21005079) else (if q < 21035729 then (q == 21034641) else (q == 21035729)))) else (if q < 21126067 then (if q < 21099973 then (q == 21075061) else (if q < 21116722 then (q == 21099973) else (q == 21116722))) else (if q < 21160518 then (if q < 21143769 then (q == 21126067) else (q == 21143769)) else (if q < 21210709 then (q == 21160518) else (q == 21210709))))))) else (if q < 22035169 then (if q < 21600928 then (if q < 21426639 then (if q < 21318859 then (if q < 21301433 then (q == 21274953) else (if q < 21318182 then (q == 21301433) else (q == 21318182))) else (if q < 21335213 then (q == 21318859) else (if q < 21379060 then (q == 21335213) else (q == 21379060)))) else (if q < 21453119 then (if q < 21429251 then (q == 21426639) else (if q < 21443264 then (q == 21429251) else (q == 21443264))) else (if q < 21503524 then (q == 21453119) else (if q < 21561596 then (q == 21503524) else (q == 21561596))))) else (if q < 21759780 then (if q < 21717972 then (if q < 21657712 then (q == 21600928) else (if q < 21661188 then (q == 21657712) else (q == 21661188))) else (if q < 21735865 then (q == 21717972) else (if q < 21752614 then (q == 21735865) else (q == 21752614)))) else (if q < 21866869 then (if q < 21772831 then (q == 21759780) else (if q < 21782176 then (q == 21772831) else (q == 21782176))) else (if q < 22000718 then (if q < 21927129 then (q == 21866869) else (q == 21927129)) else (if q < 22017467 then (q == 22000718) else (q == 22017467)))))) else (if q < 22330570 then (if q < 22186855 then (if q < 22102109 then (if q < 22082748 then (q == 22035169) else (if q < 22085360 then (q == 22082748) else (q == 22085360))) else (if q < 22126595 then (q == 22102109) else (if q < 22176786 then (q == 22126595) else (q == 22176786)))) else (if q < 22237046 then (if q < 22191225 then (q == 22186855) else (if q < 22217705 then (q == 22191225) else (q == 22217705))) else (if q < 22295332 then (if q < 22278583 then (q == 22237046) else (q == 22278583)) else (if q < 22313821 then (q == 22295332) else (q == 22313821))))) else (if q < 22465507 then (if q < 22408723 then (if q < 22331247 then (q == 22330570) else (if q < 22345523 then (q == 22331247) else (q == 22345523))) else (if q < 22415889 then (q == 22408723) else (if q < 22453563 then (q == 22415889) else (q == 22453563)))) else (if q < 22573984 then (if q < 22469601 then (q == 22465507) else (if q < 22522978 then (q == 22469601) else (q == 22522978))) else (if q < 22613316 then (if q < 22605249 then (q == 22573984) else (q == 22605249)) else (if q < 22658626 then (q == 22613316) else (q == 22658626)))))))) else (if q < 24297561 then (if q < 23368447 then (if q < 22951441 then (if q < 22782704 then (if q < 22748253 then (if q < 22674664 then (q == 22673576) else (if q < 22712338 then (q == 22674664) else (q == 22712338))) else (if q < 22762913 then (q == 22748253) else (if q < 22765002 then (q == 22762913) else (q == 22765002)))) else (if q < 22874556 then (if q < 22832895 then (q == 22782704) else (if q < 22849644 then (q == 22832895) else (q == 22849644))) else (if q < 22891181 then (q == 22874556) else (if q < 22941372 then (q == 22891181) else (q == 22941372))))) else (if q < 23183782 then (if q < 23042867 then (if q < 23001632 then (q == 22951441) else (if q < 23026118 then (q == 23001632) else (q == 23026118))) else (if q < 23093058 then (q == 23042867) else (if q < 23157302 then (q == 23093058) else (q == 23157302)))) else (if q < 23217562 then (if q < 23200531 then (q == 23183782) else (if q < 23201098 then (q == 23200531) else (q == 23201098))) else (if q < 23261358 then (if q < 23230093 then (q == 23217562) else (q == 23230093)) else (if q < 23358762 then (q == 23261358) else (q == 23358762)))))) else (if q < 23917518 then (if q < 23684963 then (if q < 23510448 then (if q < 23419022 then (q == 23368447) else (if q < 23421111 then (q == 23419022) else (q == 23421111))) else (if q < 23530665 then (q == 23510448) else (if q < 23624703 then (q == 23530665) else (q == 23624703)))) else (if q < 23775301 then (if q < 23698976 then (q == 23684963) else (if q < 23749167 then (q == 23698976) else (q == 23749167))) else (if q < 23830160 then (if q < 23813411 then (q == 23775301) else (q == 23813411)) else (if q < 23856640 then (q == 23830160) else (q == 23856640))))) else (if q < 24166557 then (if q < 23984458 then (if q < 23965097 then (q == 23917518) else (if q < 23967709 then (q == 23965097) else (q == 23967709))) else (if q < 24053166 then (q == 23984458) else (if q < 24092498 then (q == 24053166) else (q == 24092498)))) else (if q < 24227435 then (if q < 24196170 then (q == 24166557) else (if q < 24212919 then (q == 24196170) else (q == 24212919))) else (if q < 24275034 then (if q < 24244184 then (q == 24227435) else (q == 24244184)) else (if q < 24280812 then (q == 24275034) else (q == 24280812))))))) else (if q < 25143030 then (if q < 24665053 then (if q < 24470172 then (if q < 24371150 then (if q < 24298238 then (q == 24297561) else (if q < 24335912 then (q == 24298238) else (q == 24335912))) else (if q < 24431410 then (q == 24371150) else (if q < 24432498 then (q == 24431410) else (q == 24432498)))) else (if q < 24580307 then (if q < 24522836 then (q == 24470172) else (if q < 24540975 then (q == 24522836) else (q == 24540975))) else (if q < 24640567 then (q == 24580307) else (if q < 24649015 then (q == 24640567) else (q == 24649015))))) else (if q < 24869028 then (if q < 24731993 then (if q < 24709275 then (q == 24665053) else (if q < 24715244 then (q == 24709275) else (q == 24715244))) else (if q < 24800701 then (q == 24731993) else (if q < 24840033 then (q == 24800701) else (q == 24840033)))) else (if q < 24992021 then (if q < 24900293 then (q == 24869028) else (if q < 24958365 then (q == 24900293) else (q == 24958365))) else (if q < 25083447 then (if q < 25008770 then (q == 24992021) else (q == 25008770)) else (if q < 25126281 then (q == 25083447) else (q == 25126281)))))) else (if q < 25675352 then (if q < 25301371 then (if q < 25197084 then (if q < 25143707 then (q == 25143030) else (if q < 25178945 then (q == 25143707) else (q == 25178945))) else (if q < 25241111 then (q == 25197084) else (if q < 25287422 then (q == 25241111) else (q == 25287422)))) else (if q < 25425776 then (if q < 25388102 then (q == 25301371) else (if q < 25413014 then (q == 25388102) else (q == 25413014))) else (if q < 25587994 then (if q < 25456810 then (q == 25425776) else (q == 25456810)) else (if q < 25614474 then (q == 25587994) else (q == 25614474))))) else (if q < 25913969 then (if q < 25742292 then (if q < 25692101 then (q == 25675352) else (if q < 25739556 then (q == 25692101) else (q == 25739556))) else (if q < 25756305 then (q == 25742292) else (if q < 25897220 then (q == 25756305) else (q == 25897220)))) else (if q < 26048906 then (if q < 25970753 then (q == 25913969) else (if q < 25974847 then (q == 25970753) else (q == 25974847))) else (if q < 26163161 then (if q < 26109107 then (q == 26048906) else (q == 26109107)) else (if q < 26179910 then (q == 26163161) else (q == 26179910))))))))) else (if q < 31321671 then (if q < 28631527 then (if q < 27145936 then (if q < 26630956 then (if q < 26422887 then (if q < 26338141 then (if q < 26287950 then (q == 26253499) else (if q < 26313759 then (q == 26287950) else (q == 26313759))) else (if q < 26348210 then (q == 26338141) else (if q < 26398401 then (q == 26348210) else (q == 26398401)))) else (if q < 26531364 then (if q < 26439636 then (q == 26422887) else (if q < 26489827 then (q == 26439636) else (q == 26489827))) else (if q < 26591624 then (q == 26531364) else (if q < 26626862 then (q == 26591624) else (q == 26626862))))) else (if q < 26873693 then (if q < 26766604 then (if q < 26722382 then (q == 26630956) else (if q < 26765216 then (q == 26722382) else (q == 26765216))) else (if q < 26782642 then (q == 26766604) else (if q < 26836019 then (q == 26782642) else (q == 26836019)))) else (if q < 27008630 then (if q < 26909608 then (q == 26873693) else (if q < 26926357 then (q == 26909608) else (q == 26926357))) else (if q < 27061294 then (if q < 27025379 then (q == 27008630) else (q == 27025379)) else (if q < 27095745 then (q == 27061294) else (q == 27095745)))))) else (if q < 27732681 then (if q < 27378491 then (if q < 27204222 then (if q < 27183610 then (q == 27145936) else (if q < 27187473 then (q == 27183610) else (q == 27187473))) else (if q < 27254413 then (q == 27204222) else (if q < 27339159 then (q == 27254413) else (q == 27339159)))) else (if q < 27514139 then (if q < 27470343 then (q == 27378491) else (if q < 27496823 then (q == 27470343) else (q == 27496823))) else (if q < 27671803 then (if q < 27621228 then (q == 27514139) else (q == 27621228)) else (if q < 27681488 then (q == 27671803) else (q == 27681488))))) else (if q < 28280750 then (if q < 28170299 then (if q < 27937744 then (q == 27732681) else (if q < 28126452 then (q == 27937744) else (q == 28126452))) else (if q < 28220490 then (q == 28170299) else (if q < 28230559 then (q == 28220490) else (q == 28230559)))) else (if q < 28480216 then (if q < 28388790 then (q == 28280750) else (if q < 28405539 then (q == 28388790) else (q == 28405539))) else (if q < 28540476 then (if q < 28509211 then (q == 28480216) else (q == 28509211)) else (if q < 28593853 then (q == 28540476) else (q == 28593853))))))) else (if q < 30052597 then (if q < 29065959 then (if q < 28826408 then (if q < 28684191 then (if q < 28647565 then (q == 28631527) else (if q < 28648953 then (q == 28647565) else (q == 28648953))) else (if q < 28783213 then (q == 28684191) else (if q < 28822545 then (q == 28783213) else (q == 28822545)))) else (if q < 28962056 then (if q < 28876599 then (q == 28826408) else (if q < 28893348 then (q == 28876599) else (q == 28893348))) else (if q < 28978094 then (q == 28962056) else (if q < 29028285 then (q == 28978094) else (q == 29028285))))) else (if q < 29396488 then (if q < 29244802 then (if q < 29136325 then (q == 29065959) else (if q < 29153074 then (q == 29136325) else (q == 29153074))) else (if q < 29305062 then (q == 29244802) else (if q < 29379062 then (q == 29305062) else (q == 29379062)))) else (if q < 29722068 then (if q < 29439322 then (q == 29396488) else (if q < 29554152 then (q == 29439322) else (q == 29554152))) else (if q < 29928133 then (if q < 29738817 then (q == 29722068) else (q == 29738817)) else (if q < 29988393 then (q == 29928133) else (q == 29988393)))))) else (if q < 30704894 then (if q < 30422148 then (if q < 30271139 then (if q < 30210261 then (q == 30052597) else (if q < 30270462 then (q == 30210261) else (q == 30270462))) else (if q < 30287888 then (q == 30271139) else (if q < 30405399 then (q == 30287888) else (q == 30405399)))) else (if q < 30566540 then (if q < 30476202 then (q == 30422148) else (if q < 30513876 then (q == 30476202) else (q == 30513876))) else (if q < 30600991 then (if q < 30584242 then (q == 30566540) else (q == 30584242)) else (if q < 30651182 then (q == 30600991) else (q == 30651182))))) else (if q < 31018674 then (if q < 30883737 then (if q < 30735928 then (q == 30704894) else (if q < 30844405 then (q == 30735928) else (q == 30844405))) else (if q < 30943997 then (q == 30883737) else (if q < 31017997 then (q == 30943997) else (q == 31017997)))) else (if q < 31169985 then (if q < 31035423 then (q == 31018674) else (if q < 31078257 then (q == 31035423) else (q == 31078257))) else (if q < 31222649 then (if q < 31186734 then (q == 31169985) else (q == 31186734)) else (if q < 31261411 then (q == 31222649) else (q == 31261411)))))))) else (if q < 35483026 then (if q < 33379000 then (if q < 32533531 then (if q < 31934269 then (if q < 31500514 then (if q < 31361003 then (q == 31321671) else (if q < 31496651 then (q == 31361003) else (q == 31496651))) else (if q < 31691532 then (q == 31500514) else (if q < 31917520 then (q == 31691532) else (q == 31917520)))) else (if q < 32462728 then (if q < 32045722 then (q == 31934269) else (if q < 32152811 then (q == 32045722) else (q == 32152811))) else (if q < 32466591 then (q == 32462728) else (if q < 32483340 then (q == 32466591) else (q == 32483340))))) else (if q < 32944568 then (if q < 32793257 then (if q < 32641571 then (q == 32533531) else (if q < 32701831 then (q == 32641571) else (q == 32701831))) else (if q < 32808920 then (q == 32793257) else (if q < 32900346 then (q == 32808920) else (q == 32900346)))) else (if q < 33135586 then (if q < 32960606 then (q == 32944568) else (if q < 33118837 then (q == 32960606) else (q == 33118837))) else (if q < 33189640 then (if q < 33139449 then (q == 33135586) else (q == 33139449)) else (if q < 33227314 then (q == 33189640) else (q == 33227314)))))) else (if q < 34658180 then (if q < 33974849 then (if q < 33557843 then (if q < 33449366 then (q == 33379000) else (if q < 33556455 then (q == 33449366) else (q == 33556455))) else (if q < 33692103 then (q == 33557843) else (if q < 33910645 then (q == 33692103) else (q == 33910645)))) else (if q < 34523920 then (if q < 34035109 then (q == 33974849) else (if q < 34241174 then (q == 34035109) else (q == 34241174))) else (if q < 34583503 then (if q < 34566754 then (q == 34523920) else (q == 34566754)) else (if q < 34584180 then (q == 34583503) else (q == 34584180))))) else (if q < 35017935 then (if q < 34866249 then (if q < 34718440 then (q == 34658180) else (if q < 34826917 then (q == 34718440) else (q == 34826917))) else (if q < 34897283 then (q == 34866249) else (if q < 35001186 then (q == 34897283) else (q == 35001186)))) else (if q < 35314289 then (if q < 35180029 then (q == 35017935) else (if q < 35196778 then (q == 35180029) else (q == 35196778))) else (if q < 35331715 then (if q < 35331038 then (q == 35314289) else (q == 35331038)) else (if q < 35422766 then (q == 35331715) else (q == 35422766))))))) else (if q < 38971221 then (if q < 37121961 then (if q < 36465852 then (if q < 35674044 then (if q < 35574452 then (q == 35483026) else (if q < 35613784 then (q == 35574452) else (q == 35613784))) else (if q < 36230561 then (q == 35674044) else (if q < 36449103 then (q == 36230561) else (q == 36449103)))) else (if q < 36779632 then (if q < 36624083 then (q == 36465852) else (if q < 36775769 then (q == 36624083) else (q == 36775769))) else (if q < 36954612 then (q == 36779632) else (if q < 37061701 then (q == 36954612) else (q == 37061701))))) else (if q < 37869496 then (if q < 37371618 then (if q < 37196638 then (q == 37121961) else (if q < 37213387 then (q == 37196638) else (q == 37213387))) else (if q < 37431878 then (q == 37371618) else (if q < 37540355 then (q == 37431878) else (q == 37540355)))) else (if q < 38506432 then (if q < 38223686 then (q == 37869496) else (if q < 38287890 then (q == 38223686) else (q == 38287890))) else (if q < 38836961 then (if q < 38819535 then (q == 38506432) else (q == 38819535)) else (if q < 38879795 then (q == 38836961) else (q == 38879795)))))) else (if q < 41357993 then (if q < 39627330 then (if q < 39253967 then (if q < 39162541 then (q == 38971221) else (if q < 39179290 then (q == 39162541) else (q == 39179290))) else (if q < 39314227 then (q == 39253967) else (if q < 39493070 then (q == 39314227) else (q == 39493070)))) else (if q < 39926825 then (if q < 39735807 then (q == 39627330) else (if q < 39910076 then (q == 39735807) else (q == 39910076))) else (if q < 40762144 then (if q < 40701884 then (q == 39926825) else (q == 40701884)) else (if q < 40937124 then (q == 40762144) else (q == 40937124))))) else (if q < 43415322 then (if q < 41684659 then (if q < 41374742 then (q == 41357993) else (if q < 41509679 then (q == 41374742) else (q == 41509679))) else (if q < 42819473 then (q == 41684659) else (if q < 43132576 then (q == 42819473) else (q == 43132576)))) else (if q < 44223117 then (if q < 43475582 then (q == 43415322) else (if q < 43567008 then (q == 43475582) else (q == 43567008))) else (if q < 45671034 then (if q < 45014925 then (q == 44223117) else (q == 45014925)) else (if q < 47728363 then (q == 45671034) else (q == 47728363)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5Chunk0 : scan (rejectedDemand queries 144494007 12541154 hit5) (upCost.drop 1) 5 63848163 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5Chunk1 : scan (rejectedDemand queries 144494007 12541154 hit5) (upCost.drop 1) 4 61365982 2482181 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 144494007 12541154 hit5) (upCost.drop 0) 5 63848163 0 = false := by
  change scan (rejectedDemand queries 144494007 12541154 hit5) (2482181 :: upCost.drop 1) 5 63848163 0 = false
  exact scan_reassemble (rejectedDemand queries 144494007 12541154 hit5) 2482181 (upCost.drop 1) 5 63848163 0
    (by decide) (by decide) up5Chunk0 up5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 31) 3 47728363 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 31) 2 33756482 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 30) 3 47728363 0 = false := by
  change scan (hit5) (13971881 :: downCost.drop 31) 3 47728363 0 = false
  exact scan_reassemble (hit5) 13971881 (downCost.drop 31) 3 47728363 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 30) 2 33778401 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 29) 3 47728363 0 = false := by
  change scan (hit5) (13949962 :: downCost.drop 30) 3 47728363 0 = false
  exact scan_reassemble (hit5) 13949962 (downCost.drop 30) 3 47728363 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 29) 2 33790845 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 28) 3 47728363 0 = false := by
  change scan (hit5) (13937518 :: downCost.drop 29) 3 47728363 0 = false
  exact scan_reassemble (hit5) 13937518 (downCost.drop 29) 3 47728363 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 28) 2 33834811 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 27) 3 47728363 0 = false := by
  change scan (hit5) (13893552 :: downCost.drop 28) 3 47728363 0 = false
  exact scan_reassemble (hit5) 13893552 (downCost.drop 28) 3 47728363 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 27) 2 33870262 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 26) 3 47728363 0 = false := by
  change scan (hit5) (13858101 :: downCost.drop 27) 3 47728363 0 = false
  exact scan_reassemble (hit5) 13858101 (downCost.drop 27) 3 47728363 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 26) 2 33933945 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 25) 3 47728363 0 = false := by
  change scan (hit5) (13794418 :: downCost.drop 26) 3 47728363 0 = false
  exact scan_reassemble (hit5) 13794418 (downCost.drop 26) 3 47728363 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 25) 2 34041391 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 24) 3 47728363 0 = false := by
  change scan (hit5) (13686972 :: downCost.drop 25) 3 47728363 0 = false
  exact scan_reassemble (hit5) 13686972 (downCost.drop 25) 3 47728363 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 24) 2 34106104 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 23) 3 47728363 0 = false := by
  change scan (hit5) (13622259 :: downCost.drop 24) 3 47728363 0 = false
  exact scan_reassemble (hit5) 13622259 (downCost.drop 24) 3 47728363 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 23) 2 34141481 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 22) 3 47728363 0 = false := by
  change scan (hit5) (13586882 :: downCost.drop 23) 3 47728363 0 = false
  exact scan_reassemble (hit5) 13586882 (downCost.drop 23) 3 47728363 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 22) 2 34218684 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 21) 3 47728363 0 = false := by
  change scan (hit5) (13509679 :: downCost.drop 22) 3 47728363 0 = false
  exact scan_reassemble (hit5) 13509679 (downCost.drop 22) 3 47728363 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 21) 2 34260678 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 20) 3 47728363 0 = false := by
  change scan (hit5) (13467685 :: downCost.drop 21) 3 47728363 0 = false
  exact scan_reassemble (hit5) 13467685 (downCost.drop 21) 3 47728363 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 20) 2 34351883 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 19) 3 47728363 0 = false := by
  change scan (hit5) (13376480 :: downCost.drop 20) 3 47728363 0 = false
  exact scan_reassemble (hit5) 13376480 (downCost.drop 20) 3 47728363 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 19) 2 34756455 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 18) 3 47728363 0 = false := by
  change scan (hit5) (12971908 :: downCost.drop 19) 3 47728363 0 = false
  exact scan_reassemble (hit5) 12971908 (downCost.drop 19) 3 47728363 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 18) 2 34899602 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 17) 3 47728363 0 = false := by
  change scan (hit5) (12828761 :: downCost.drop 18) 3 47728363 0 = false
  exact scan_reassemble (hit5) 12828761 (downCost.drop 18) 3 47728363 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 17) 2 35140333 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 16) 3 47728363 0 = false := by
  change scan (hit5) (12588030 :: downCost.drop 17) 3 47728363 0 = false
  exact scan_reassemble (hit5) 12588030 (downCost.drop 17) 3 47728363 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 16) 2 35227940 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 15) 3 47728363 0 = false := by
  change scan (hit5) (12500423 :: downCost.drop 16) 3 47728363 0 = false
  exact scan_reassemble (hit5) 12500423 (downCost.drop 16) 3 47728363 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 15) 2 35726204 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 14) 3 47728363 0 = false := by
  change scan (hit5) (12002159 :: downCost.drop 15) 3 47728363 0 = false
  exact scan_reassemble (hit5) 12002159 (downCost.drop 15) 3 47728363 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 14) 2 35838709 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 13) 3 47728363 0 = false := by
  change scan (hit5) (11889654 :: downCost.drop 14) 3 47728363 0 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 14) 3 47728363 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 13) 2 36204074 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 12) 3 47728363 0 = false := by
  change scan (hit5) (11524289 :: downCost.drop 13) 3 47728363 0 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 13) 3 47728363 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 12) 2 36613818 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 11) 3 47728363 0 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 3 47728363 0 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 3 47728363 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 12) 2 36913337 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 12) 1 25798792 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 11) 2 36913337 10815026 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 2 36913337 10815026 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 2 36913337 10815026
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 10) 3 47728363 0 = false := by
  change scan (hit5) (10815026 :: downCost.drop 11) 3 47728363 0 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 11) 3 47728363 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 12) 2 37404790 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 12) 1 26290245 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 11) 2 37404790 10323573 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 2 37404790 10323573 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 2 37404790 10323573
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 11) 1 26589764 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 10) 2 37404790 10323573 = false := by
  change scan (hit5) (10815026 :: downCost.drop 11) 2 37404790 10323573 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 11) 2 37404790 10323573
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 9) 3 47728363 0 = false := by
  change scan (hit5) (10323573 :: downCost.drop 10) 3 47728363 0 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 10) 3 47728363 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 12) 2 37950126 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 12) 1 26835581 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 11) 2 37950126 9778237 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 2 37950126 9778237 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 2 37950126 9778237
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 11) 1 27135100 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 10) 2 37950126 9778237 = false := by
  change scan (hit5) (10815026 :: downCost.drop 11) 2 37950126 9778237 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 11) 2 37950126 9778237
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 10) 1 27626553 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 9) 2 37950126 9778237 = false := by
  change scan (hit5) (10323573 :: downCost.drop 10) 2 37950126 9778237 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 10) 2 37950126 9778237
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 8) 3 47728363 0 = false := by
  change scan (hit5) (9778237 :: downCost.drop 9) 3 47728363 0 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 9) 3 47728363 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 12) 2 38144532 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 12) 1 27029987 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 11) 2 38144532 9583831 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 2 38144532 9583831 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 2 38144532 9583831
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 11) 1 27329506 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 10) 2 38144532 9583831 = false := by
  change scan (hit5) (10815026 :: downCost.drop 11) 2 38144532 9583831 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 11) 2 38144532 9583831
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 10) 1 27820959 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 9) 2 38144532 9583831 = false := by
  change scan (hit5) (10323573 :: downCost.drop 10) 2 38144532 9583831 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 10) 2 38144532 9583831
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 9) 1 28366295 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 8) 2 38144532 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 9) 2 38144532 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 9) 2 38144532 9583831
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 7) 3 47728363 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 8) 3 47728363 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 8) 3 47728363 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 12) 2 39217783 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 12) 1 28103238 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 11) 2 39217783 8510580 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 2 39217783 8510580 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 2 39217783 8510580
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 11) 1 28402757 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 10) 2 39217783 8510580 = false := by
  change scan (hit5) (10815026 :: downCost.drop 11) 2 39217783 8510580 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 11) 2 39217783 8510580
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 10) 1 28894210 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 9) 2 39217783 8510580 = false := by
  change scan (hit5) (10323573 :: downCost.drop 10) 2 39217783 8510580 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 10) 2 39217783 8510580
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 9) 1 29439546 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 8) 2 39217783 8510580 = false := by
  change scan (hit5) (9778237 :: downCost.drop 9) 2 39217783 8510580 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 9) 2 39217783 8510580
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 8) 1 29633952 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 7) 2 39217783 8510580 = false := by
  change scan (hit5) (9583831 :: downCost.drop 8) 2 39217783 8510580 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 8) 2 39217783 8510580
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 6) 3 47728363 0 = false := by
  change scan (hit5) (8510580 :: downCost.drop 7) 3 47728363 0 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 7) 3 47728363 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 12) 2 39453719 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 12) 1 28339174 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 11) 2 39453719 8274644 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 2 39453719 8274644 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 2 39453719 8274644
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 11) 1 28638693 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 10) 2 39453719 8274644 = false := by
  change scan (hit5) (10815026 :: downCost.drop 11) 2 39453719 8274644 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 11) 2 39453719 8274644
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 10) 1 29130146 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 9) 2 39453719 8274644 = false := by
  change scan (hit5) (10323573 :: downCost.drop 10) 2 39453719 8274644 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 10) 2 39453719 8274644
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 9) 1 29675482 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 8) 2 39453719 8274644 = false := by
  change scan (hit5) (9778237 :: downCost.drop 9) 2 39453719 8274644 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 9) 2 39453719 8274644
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 8) 1 29869888 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 7) 2 39453719 8274644 = false := by
  change scan (hit5) (9583831 :: downCost.drop 8) 2 39453719 8274644 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 8) 2 39453719 8274644
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 7) 1 30943139 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 6) 2 39453719 8274644 = false := by
  change scan (hit5) (8510580 :: downCost.drop 7) 2 39453719 8274644 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 7) 2 39453719 8274644
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 5) 3 47728363 0 = false := by
  change scan (hit5) (8274644 :: downCost.drop 6) 3 47728363 0 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 6) 3 47728363 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 12) 2 39948096 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 12) 1 28833551 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 11) 2 39948096 7780267 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 2 39948096 7780267 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 2 39948096 7780267
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 11) 1 29133070 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 10) 2 39948096 7780267 = false := by
  change scan (hit5) (10815026 :: downCost.drop 11) 2 39948096 7780267 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 11) 2 39948096 7780267
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 10) 1 29624523 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 9) 2 39948096 7780267 = false := by
  change scan (hit5) (10323573 :: downCost.drop 10) 2 39948096 7780267 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 10) 2 39948096 7780267
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 9) 1 30169859 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 8) 2 39948096 7780267 = false := by
  change scan (hit5) (9778237 :: downCost.drop 9) 2 39948096 7780267 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 9) 2 39948096 7780267
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 8) 1 30364265 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 7) 2 39948096 7780267 = false := by
  change scan (hit5) (9583831 :: downCost.drop 8) 2 39948096 7780267 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 8) 2 39948096 7780267
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 7) 1 31437516 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 6) 2 39948096 7780267 = false := by
  change scan (hit5) (8510580 :: downCost.drop 7) 2 39948096 7780267 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 7) 2 39948096 7780267
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 6) 1 31673452 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 5) 2 39948096 7780267 = false := by
  change scan (hit5) (8274644 :: downCost.drop 6) 2 39948096 7780267 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 6) 2 39948096 7780267
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 4) 3 47728363 0 = false := by
  change scan (hit5) (7780267 :: downCost.drop 5) 3 47728363 0 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 5) 3 47728363 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 12) 2 40206849 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 12) 1 29092304 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 11) 2 40206849 7521514 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 2 40206849 7521514 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 2 40206849 7521514
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 11) 1 29391823 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 10) 2 40206849 7521514 = false := by
  change scan (hit5) (10815026 :: downCost.drop 11) 2 40206849 7521514 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 11) 2 40206849 7521514
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 10) 1 29883276 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 9) 2 40206849 7521514 = false := by
  change scan (hit5) (10323573 :: downCost.drop 10) 2 40206849 7521514 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 10) 2 40206849 7521514
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 9) 1 30428612 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 8) 2 40206849 7521514 = false := by
  change scan (hit5) (9778237 :: downCost.drop 9) 2 40206849 7521514 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 9) 2 40206849 7521514
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 8) 1 30623018 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 7) 2 40206849 7521514 = false := by
  change scan (hit5) (9583831 :: downCost.drop 8) 2 40206849 7521514 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 8) 2 40206849 7521514
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 7) 1 31696269 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 6) 2 40206849 7521514 = false := by
  change scan (hit5) (8510580 :: downCost.drop 7) 2 40206849 7521514 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 7) 2 40206849 7521514
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 6) 1 31932205 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 5) 2 40206849 7521514 = false := by
  change scan (hit5) (8274644 :: downCost.drop 6) 2 40206849 7521514 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 6) 2 40206849 7521514
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 5) 1 32426582 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 4) 2 40206849 7521514 = false := by
  change scan (hit5) (7780267 :: downCost.drop 5) 2 40206849 7521514 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 5) 2 40206849 7521514
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 3) 3 47728363 0 = false := by
  change scan (hit5) (7521514 :: downCost.drop 4) 3 47728363 0 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 4) 3 47728363 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 12) 2 41931350 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 12) 1 30816805 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 11) 2 41931350 5797013 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 2 41931350 5797013 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 2 41931350 5797013
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 11) 1 31116324 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 10) 2 41931350 5797013 = false := by
  change scan (hit5) (10815026 :: downCost.drop 11) 2 41931350 5797013 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 11) 2 41931350 5797013
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 10) 1 31607777 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 9) 2 41931350 5797013 = false := by
  change scan (hit5) (10323573 :: downCost.drop 10) 2 41931350 5797013 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 10) 2 41931350 5797013
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 9) 1 32153113 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 8) 2 41931350 5797013 = false := by
  change scan (hit5) (9778237 :: downCost.drop 9) 2 41931350 5797013 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 9) 2 41931350 5797013
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 8) 1 32347519 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 7) 2 41931350 5797013 = false := by
  change scan (hit5) (9583831 :: downCost.drop 8) 2 41931350 5797013 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 8) 2 41931350 5797013
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 7) 1 33420770 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 6) 2 41931350 5797013 = false := by
  change scan (hit5) (8510580 :: downCost.drop 7) 2 41931350 5797013 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 7) 2 41931350 5797013
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 6) 1 33656706 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 5) 2 41931350 5797013 = false := by
  change scan (hit5) (8274644 :: downCost.drop 6) 2 41931350 5797013 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 6) 2 41931350 5797013
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 5) 1 34151083 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 4) 2 41931350 5797013 = false := by
  change scan (hit5) (7780267 :: downCost.drop 5) 2 41931350 5797013 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 5) 2 41931350 5797013
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 4) 1 34409836 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 3) 2 41931350 5797013 = false := by
  change scan (hit5) (7521514 :: downCost.drop 4) 2 41931350 5797013 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 4) 2 41931350 5797013
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 2) 3 47728363 0 = false := by
  change scan (hit5) (5797013 :: downCost.drop 3) 3 47728363 0 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 3) 3 47728363 0
    (by decide) (by decide) down5Chunk128 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 12) 2 43976575 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 12) 1 32862030 14866333 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 11) 2 43976575 3751788 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 2 43976575 3751788 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 2 43976575 3751788
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 11) 1 33161549 14566814 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 10) 2 43976575 3751788 = false := by
  change scan (hit5) (10815026 :: downCost.drop 11) 2 43976575 3751788 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 11) 2 43976575 3751788
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 10) 1 33653002 14075361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 9) 2 43976575 3751788 = false := by
  change scan (hit5) (10323573 :: downCost.drop 10) 2 43976575 3751788 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 10) 2 43976575 3751788
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 9) 1 34198338 13530025 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 8) 2 43976575 3751788 = false := by
  change scan (hit5) (9778237 :: downCost.drop 9) 2 43976575 3751788 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 9) 2 43976575 3751788
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 8) 1 34392744 13335619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 7) 2 43976575 3751788 = false := by
  change scan (hit5) (9583831 :: downCost.drop 8) 2 43976575 3751788 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 8) 2 43976575 3751788
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 7) 1 35465995 12262368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 6) 2 43976575 3751788 = false := by
  change scan (hit5) (8510580 :: downCost.drop 7) 2 43976575 3751788 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 7) 2 43976575 3751788
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 6) 1 35701931 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 5) 2 43976575 3751788 = false := by
  change scan (hit5) (8274644 :: downCost.drop 6) 2 43976575 3751788 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 6) 2 43976575 3751788
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 5) 1 36196308 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 4) 2 43976575 3751788 = false := by
  change scan (hit5) (7780267 :: downCost.drop 5) 2 43976575 3751788 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 5) 2 43976575 3751788
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 4) 1 36455061 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 3) 2 43976575 3751788 = false := by
  change scan (hit5) (7521514 :: downCost.drop 4) 2 43976575 3751788 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 4) 2 43976575 3751788
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 3) 1 38179562 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 2) 2 43976575 3751788 = false := by
  change scan (hit5) (5797013 :: downCost.drop 3) 2 43976575 3751788 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 3) 2 43976575 3751788
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 1) 3 47728363 0 = false := by
  change scan (hit5) (3751788 :: downCost.drop 2) 3 47728363 0 = false
  exact scan_reassemble (hit5) 3751788 (downCost.drop 2) 3 47728363 0
    (by decide) (by decide) down5Chunk148 down5Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 12) 2 44736010 2992353 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 12) 1 33621465 14106898 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 11) 2 44736010 2992353 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 2 44736010 2992353 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 2 44736010 2992353
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 11) 1 33920984 13807379 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 10) 2 44736010 2992353 = false := by
  change scan (hit5) (10815026 :: downCost.drop 11) 2 44736010 2992353 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 11) 2 44736010 2992353
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 10) 1 34412437 13315926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 9) 2 44736010 2992353 = false := by
  change scan (hit5) (10323573 :: downCost.drop 10) 2 44736010 2992353 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 10) 2 44736010 2992353
    (by decide) (by decide) down5Chunk175 down5Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 9) 1 34957773 12770590 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 8) 2 44736010 2992353 = false := by
  change scan (hit5) (9778237 :: downCost.drop 9) 2 44736010 2992353 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 9) 2 44736010 2992353
    (by decide) (by decide) down5Chunk177 down5Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 8) 1 35152179 12576184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 7) 2 44736010 2992353 = false := by
  change scan (hit5) (9583831 :: downCost.drop 8) 2 44736010 2992353 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 8) 2 44736010 2992353
    (by decide) (by decide) down5Chunk179 down5Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan (hit5) (downCost.drop 7) 1 36225430 11502933 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan (hit5) (downCost.drop 6) 2 44736010 2992353 = false := by
  change scan (hit5) (8510580 :: downCost.drop 7) 2 44736010 2992353 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 7) 2 44736010 2992353
    (by decide) (by decide) down5Chunk181 down5Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan (hit5) (downCost.drop 6) 1 36461366 11266997 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan (hit5) (downCost.drop 5) 2 44736010 2992353 = false := by
  change scan (hit5) (8274644 :: downCost.drop 6) 2 44736010 2992353 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 6) 2 44736010 2992353
    (by decide) (by decide) down5Chunk183 down5Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan (hit5) (downCost.drop 5) 1 36955743 10772620 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan (hit5) (downCost.drop 4) 2 44736010 2992353 = false := by
  change scan (hit5) (7780267 :: downCost.drop 5) 2 44736010 2992353 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 5) 2 44736010 2992353
    (by decide) (by decide) down5Chunk185 down5Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk188 : scan (hit5) (downCost.drop 4) 1 37214496 10513867 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk189 : scan (hit5) (downCost.drop 3) 2 44736010 2992353 = false := by
  change scan (hit5) (7521514 :: downCost.drop 4) 2 44736010 2992353 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 4) 2 44736010 2992353
    (by decide) (by decide) down5Chunk187 down5Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk190 : scan (hit5) (downCost.drop 3) 1 38938997 8789366 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk191 : scan (hit5) (downCost.drop 2) 2 44736010 2992353 = false := by
  change scan (hit5) (5797013 :: downCost.drop 3) 2 44736010 2992353 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 3) 2 44736010 2992353
    (by decide) (by decide) down5Chunk189 down5Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk192 : scan (hit5) (downCost.drop 2) 1 40984222 6744141 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk193 : scan (hit5) (downCost.drop 1) 2 44736010 2992353 = false := by
  change scan (hit5) (3751788 :: downCost.drop 2) 2 44736010 2992353 = false
  exact scan_reassemble (hit5) 3751788 (downCost.drop 2) 2 44736010 2992353
    (by decide) (by decide) down5Chunk191 down5Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 47728363 0 = false := by
  change scan (hit5) (2992353 :: downCost.drop 1) 3 47728363 0 = false
  exact scan_reassemble (hit5) 2992353 (downCost.drop 1) 3 47728363 0
    (by decide) (by decide) down5Chunk170 down5Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 144494007 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 144494007 76389317 3 5 12541154 28660954 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([2992353,3751788,5797013] : List ℕ).toFinset downCost.toFinset 3 5797013 12541154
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := SparseExchangePoints.answer
